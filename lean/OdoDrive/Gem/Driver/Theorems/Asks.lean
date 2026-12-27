-- SPDX-License-Identifier: MIT
import OdoDrive.Ethernet.Frame.Theorems
import OdoDrive.Gem.Driver.Theorems.Steps

/-!
# The GEM driver's requests keep its facts

A request is taken, and its frame is found to be received or sent.
-/

namespace OdoDrive.Gem

variable {c : Config} {s s' : State} {t t' : Trace} {time n : Nat} {loans : Loans Job}

/-- The buffers of an open request lie in its share. -/
theorem Asked.inside {key : Nat} {x : Slot} {y : Loan Job} (h : Asked c t key x y) : ∀ b ∈ driver.buffers y.request,
    (c.share x.share).start ≤ b.start ∧ b.start + b.length ≤ (c.share x.share).start + c.buffer := by
  unfold Asked at h
  split at h
  · intro b hb
    rw [h.1] at hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨b, w, h1, h2, -⟩ := h
    intro b' hb
    rw [h1] at hb
    obtain rfl := List.mem_singleton.mp hb
    exact h2

/-- What lies in two shares has nothing in common. -/
theorem shares_apart {k k' : Nat} (h : k ≠ k') {a b : Span}
    (ha : (c.share k).start ≤ a.start ∧ a.start + a.length ≤ (c.share k).start + c.buffer)
    (hb : (c.share k').start ≤ b.start ∧ b.start + b.length ≤ (c.share k').start + c.buffer) : a.Apart b := by
  simp only [Config.share] at ha hb
  unfold Span.Apart
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_left c.buffer (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega
  · have := Nat.mul_le_mul_left c.buffer (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega

/-! ## A request is taken -/

/-- **A request that is taken is a loan more.** -/
theorem Good.takes (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = running) (hn : n ≤ s.serial) {key share : Nat} {x : Slot}
    {q : Job} {b : Span} {l : List Action} (hx : x.ticket = s.serial ∧ x.share = share) (hk : share < c.shares) (free : ¬ s.Lent share)
    (new : ¬ Open c s key) (opens : ∀ k, Open c s' k ↔ k = key ∨ Open c s k) (fine : ∀ a ∈ l, Fine c t (fun i => i = c.at_ key) a)
    (phase : s'.phase = running) (now : s'.now = s.now) (serial : s'.serial = s.serial + 1 ∧ s'.since = s.since)
    (slots : s'.slots = fun k => if k = key then x else s.slots k) (marks : s'.marks = fun k => if k = share then s.serial + 1 else s.marks k)
    (small : (s'.receive < c.receives ∧ s'.receiving ≤ c.receives) ∧ s'.send < c.sends ∧ s'.sending ≤ c.sends)
    (hb : driver.buffers q = [b]) (asked : Asked c (added l ++ t) key x ⟨s.serial, q, t, time, false⟩)
    (dues : ∀ i j, i ≤ j → j < s'.sending → (s'.slots (256 + round (s'.send + i) c.sends)).due ≤ (s'.slots (256 + round (s'.send + j) c.sends)).due ∧
      (s'.slots (256 + round (s'.send + j) c.sends)).due ≤ later s'.now c.limit) :
    Goes c t time n loans (s', l, [.accepted s.serial q]) := by
  have inside := asked.inside
  rw [hx.2] at inside
  have k := keeps_actions fine
  have hr : decide (s.phase = halting) = false := by rw [hp]; decide
  have old : ∀ j, Open c s j → (s.slots j).share ≠ share ∧ (s.slots j).ticket < s.serial := by
    intro j hj
    obtain ⟨y, -, -, h⟩ := g.open_ j hj
    refine ⟨fun e => free ?_, h.young.2⟩
    unfold State.Lent
    have := h.share.2; have := h.young.1; rw [e] at *; omega
  refine ⟨s.serial + 1, loans.set key (some ⟨s.serial, q, t, time, false⟩), ?_, fun _ => by rw [serial.1]; exact Nat.le_refl _, ?_⟩
  · refine .takes (d := driver) key s.serial q (g.shut key new) hn ?_ ?_ ?_ .nil
    · intro b' h
      obtain ⟨d, hd, cov⟩ := z.covers hk
      obtain ⟨h1, h2⟩ := inside b' h
      refine ⟨d, hd, ?_⟩
      refine within_trans (.inr ⟨h1, h2⟩) cov ?_
      have := z.buffer; show c.buffer ≠ 0; omega
    · rw [hb]; exact List.pairwise_singleton _ _
    · intro j y hy b1 h1 b2 h2
      by_cases hj : Open c s j
      · obtain ⟨y', e, -, h⟩ := g.open_ j hj
        rw [hy] at e; cases e
        exact shares_apart (old j hj).1.symm (inside b1 h1) (h.asked.inside b2 h2)
      · rw [g.shut j hj] at hy; cases hy
  · have other : ∀ j, Open c s j → j ≠ key := fun j hj e => new (e ▸ hj)
    have hkey : Open c s' key := (opens key).mpr (.inl rfl)
    exact {
      now := now.trans g.now, kept := k.kept g.kept, told := k.told g.told, small := small
      young := by rw [serial.1, serial.2]; have := g.young; omega
      idle := fun _ h => absurd phase h
      stops := fun h => by rw [phase] at h; exact absurd h (by decide)
      partly := fun h => by rw [phase] at h; exact absurd h (by decide)
      pointed := fun h => by rw [phase] at h; exact absurd h (by decide)
      runs := fun _ => k.set (g.runs hp)
      open_ := fun j hj => by
        by_cases e : j = key
        · subst e
          refine ⟨_, Loans.set_self .., by rw [phase]; rfl, ?_⟩
          refine ⟨?_, k.more, ?_, ?_, ?_⟩
          · rw [slots]; simp only [ite_true]; exact hx.1
          · rw [slots, marks]; simp only [ite_true, hx.2, hx.1]; exact ⟨hk, trivial⟩
          · rw [slots, serial.1, serial.2]; simp only [ite_true, hx.1]; have := g.young; omega
          · rw [slots]; simp only [ite_true]; exact asked
        · have hj := ((opens j).mp hj).resolve_left e
          obtain ⟨y, h1, h2, h3⟩ := g.open_ j hj
          refine ⟨y, by rw [Loans.set_other _ _ e]; exact h1, by rw [h2, hr, phase]; rfl, ?_⟩
          have o := old j hj
          refine ⟨?_, h3.before.trans k.more, ?_, ?_, ?_⟩
          · rw [slots]; simp only [ite_eq_right e]; exact h3.ticket
          · rw [slots, marks]; simp only [ite_eq_right e, ite_eq_right o.1]; exact h3.share
          · rw [slots, serial.1, serial.2]; simp only [ite_eq_right e]; have := h3.young; omega
          · rw [slots]; simp only [ite_eq_right e]
            exact h3.asked.keeps k fun a => e (at_inj z hj hkey a)
      shut := fun j hj => by
        have h := (not_congr (opens j)).mp hj
        rw [Loans.set_other _ _ fun e => h (.inl e)]
        exact g.shut j fun e => h (.inr e)
      differ := fun j j' h h' e => by
        rw [slots] at e
        have h := (opens j).mp h
        have h' := (opens j').mp h'
        by_cases e1 : j = key <;> by_cases e2 : j' = key <;> simp only [e1, e2, ite_true, ite_false] at e
        · exact e1.trans e2.symm
        · have := (old j' (h'.resolve_left e2)).2; rw [hx.1] at e; omega
        · have := (old j (h.resolve_left e1)).2; rw [hx.1] at e; omega
        · exact g.differ j j' (h.resolve_left e1) (h'.resolve_left e2) e
      dues := dues }

/-! ## A request is over -/

/-- **A buffer comes back as soon as the controller has marked its descriptor.** -/
theorem Good.gives (g : Good c s t time loans) (hp : s.phase = running) {key : Nat} (hk : Open c s key) {y : Loan Job}
    (hy : loans key = some y) (free : y.Free driver c t) {moved : Option Nat}
    (fits : ∀ m, moved = some m → m ≤ ((driver.buffers y.request).map (·.length)).sum)
    (opens : ∀ k, Open c s' k ↔ k ≠ key ∧ Open c s k)
    (hs : s' = { s.mark (s.slots key).share 0 with receive := s'.receive, receiving := s'.receiving, send := s'.send, sending := s'.sending })
    (small : (s'.receive < c.receives ∧ s'.receiving ≤ c.receives) ∧ s'.send < c.sends ∧ s'.sending ≤ c.sends)
    (dues : ∀ i j, i ≤ j → j < s'.sending → (s.slots (256 + round (s'.send + i) c.sends)).due ≤ (s.slots (256 + round (s'.send + j) c.sends)).due ∧
      (s.slots (256 + round (s'.send + j) c.sends)).due ≤ later s.now c.limit) :
    Says c t time n loans (closed (s.slots key).ticket moved) n (loans.set key none) ∧ Good c s' t time (loans.set key none) := by
  have hr : decide (s.phase = halting) = false := by rw [hp]; decide
  obtain ⟨y', e, over, l⟩ := g.open_ key hk
  rw [hy] at e; cases e
  have phase : s'.phase = running := by rw [hs]; exact hp
  have now : s'.now = s.now := by rw [hs]; rfl
  have slots : s'.slots = s.slots := by rw [hs]; rfl
  have serial : s'.serial = s.serial ∧ s'.since = s.since := by rw [hs]; exact ⟨rfl, rfl⟩
  have marks : s'.marks = fun k => if k = (s.slots key).share then 0 else s.marks k := by rw [hs]; rfl
  constructor
  · rw [l.ticket]
    refine .ends (d := driver) key y moved hy (over.trans hr) (fun m hm => ⟨fits m hm, free⟩) ?_
    refine .returns (d := driver) key { y with over := true } (Loans.set_self ..) rfl free ?_
    rw [Loans.set_set]; exact .nil
  · exact {
      now := now.trans g.now, kept := g.kept, told := g.told, small := small
      young := by rw [serial.1, serial.2]; exact g.young
      idle := fun _ h => absurd phase h
      stops := fun h => by rw [phase] at h; exact absurd h (by decide)
      partly := fun h => by rw [phase] at h; exact absurd h (by decide)
      pointed := fun h => by rw [phase] at h; exact absurd h (by decide)
      runs := fun _ => g.runs hp
      open_ := fun j hj => by
        obtain ⟨ne, hj⟩ := (opens j).mp hj
        obtain ⟨w, h1, h2, h3⟩ := g.open_ j hj
        refine ⟨w, by rw [Loans.set_other _ _ ne]; exact h1, by rw [h2, hr, phase]; rfl, ?_⟩
        refine ⟨by rw [slots]; exact h3.ticket, h3.before, ?_, by rw [slots, serial.1, serial.2]; exact h3.young, by rw [slots]; exact h3.asked⟩
        rw [slots, marks]
        have : (s.slots j).share ≠ (s.slots key).share := fun e => ne (g.differ j key hj hk (by
          have a := h3.share.2; have b := l.share.2; rw [e] at a; omega))
        simp only [ite_eq_right this]; exact h3.share
      shut := fun j hj => by
        by_cases e : j = key
        · subst e; exact Loans.set_self ..
        · rw [Loans.set_other _ _ e]; exact g.shut j fun h => hj ((opens j).mpr ⟨e, h⟩)
      differ := fun j j' h h' e => by rw [slots] at e; exact g.differ j j' ((opens j).mp h).2 ((opens j').mp h').2 e
      dues := by rw [slots, now]; exact dues }

/-! ## What is looked at next -/

/-- A call that gives no news, disturbs nothing, and does only what is fine. -/
structure Easy (c : Config) (t : Trace) (s : State) (a : Answer) : Prop where
  /-- No request is changed. -/
  same : Same s a.1
  /-- It is not later. -/
  now : a.1.now = s.now
  /-- The phase is the same. -/
  phase : a.1.phase = s.phase ∧ a.1.step = s.step
  /-- No news. -/
  news : a.2.2 = []
  /-- What it does. -/
  fine : ∀ x ∈ a.2.1, Fine c t Nowhere x

theorem easy_rests (z : c.Sizes) (h : Set c t) : Easy c t s (rests s) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ?_⟩
  unfold rests
  simp only [List.forall_mem_append]
  constructor
  · split
    · exact nofun
    · simp only [List.forall_mem_cons]; exact ⟨fine_goes z h, nofun⟩
  · split
    · simp only [List.forall_mem_cons]; exact ⟨trivial, nofun⟩
    · exact nofun

theorem easy_load (a b d : Nat) : Easy c t s (s, [.load a b d], []) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, ?_⟩
  simp only [List.forall_mem_cons]; exact ⟨trivial, nofun⟩

theorem easy_receive (z : c.Sizes) (h : Set c t) : Easy c t s (nextReceive c s) := by
  unfold nextReceive; split
  · exact easy_rests z h
  · exact easy_load ..

theorem easy_send (z : c.Sizes) (h : Set c t) : Easy c t s (nextSend c s) := by
  unfold nextSend; split
  · exact easy_receive z h
  · exact easy_load ..

/-- With these actions before it, and this news. -/
theorem Easy.goes {a : Answer} (e : Easy c t s a) {n' : Nat} {loans' : Loans Job} (g : Good c s t time loans') (hp : s.phase = running)
    {before : List Action} (hb : ∀ x ∈ before, Fine c t Nowhere x) {news : List (News Job)} (hs : Says c t time n loans news n' loans')
    (hn : n ≤ s.serial → n' ≤ s.serial) : Goes c t time n loans (a.after before news) :=
  ⟨n', loans', hs, by show n ≤ a.1.serial → n' ≤ a.1.serial; rw [show a.1.serial = s.serial from e.same.serial]; exact hn,
    g.acts e.same e.now e.phase (by rw [hp]; decide) (List.forall_mem_append.mpr ⟨hb, e.fine⟩)⟩

theorem Easy.alone {a : Answer} (e : Easy c t s a) (g : Good c s t time loans) (hp : s.phase = running) : Goes c t time n loans a := by
  have := e.goes (n := n) g hp (before := []) nofun .nil id
  obtain ⟨s', l, news⟩ := a
  have h : news = [] := e.news
  subst h; exact this

theorem Good.interrupts (z : c.Sizes) (g : Good c s t time loans) (v : Nat) : Goes c t time n loans (interrupted c s v) := by
  unfold interrupted
  split
  · next h =>
    obtain ⟨hp, hs⟩ := h
    obtain ⟨h1, h2, h3⟩ := g.pointed hp
    have set : Set c t := ⟨g.told, h1.2, h3 hs⟩
    have fine : ∀ a ∈ [Action.write enable 0x8f2, .write control goes], Fine c t Nowhere a := by
      simp only [List.forall_mem_cons]; exact ⟨fine_other z (.inl (by decide)), fine_goes z set, nofun⟩
    generalize later s.now 1000000 = w
    exact g.phases (s' := { s with phase := running, asked := 0, look := w, rest := w })
      ⟨fun x => absurd (hp.symm.trans x) (by decide), fun x => absurd (hp.symm.trans x) (by decide)⟩ (show running ≠ halting by decide)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl fine
      (fun x => absurd (show running = filling from x) (by decide)) (fun x => absurd (show running = pointing from x) (by decide))
      fun _ => (keeps_actions fine).set set
  split
  · next hr =>
    split
    · exact g.fails z (by rw [hr]; decide)
    · refine (easy_send z (g.runs hr)).goes g hr ?_ .nil id
      split
      · exact nofun
      · simp only [List.forall_mem_cons]; exact ⟨fine_other z (.inl (by decide)), nofun⟩
  · exact g.quiets

/-! ## The descriptors -/

/-- The upper half of the address of a share. -/
theorem share_high (z : c.Sizes) {k : Nat} (hk : k < c.shares) :
    (c.share k).start % 64 = 0 ∧ (c.share k).start < 2 ^ 64 ∧ (if c.wide then high (c.share k).start else 0) = high (c.share k).start ∧
      ∀ x, x < c.buffer → (if c.wide then high ((c.share k).start + x) else 0) = high ((c.share k).start + x) := by
  obtain ⟨h1, h2⟩ := share_place hk
  have hb := z.buffer
  have hd := z.data.1
  have hr := z.reached.2
  have hm : c.buffer * k % 64 = 0 := by rw [Nat.mul_mod, hb.1]; simp
  refine ⟨by omega, by omega, ?_, fun x hx => ?_⟩
  · split
    · rfl
    · next w => have := (z.short (by simpa using w)).2; unfold high; omega
  · split
    · rfl
    · next w => have := (z.short (by simpa using w)).2; unfold high; omega

/-- The controller marked the descriptor of a request to receive. -/
theorem Lent.received (z : c.Sizes) (aim : Aimed c t) {key : Nat} (hk : key < 256) {y : Loan Job} (l : Lent c t s key y) {a b : Nat}
    (ha : bit a 0) : y.Free driver c (.load (c.place key) [a, b] 0 :: t) := by
  have h := l.asked
  unfold Asked at h
  rw [ite_eq_left hk] at h
  obtain ⟨h1, w, hw, hh⟩ := h
  refine free_now l.before fun d hd => ?_
  rw [h1] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨p1, p2, p3, -⟩ := share_high z l.share.1
  have e : c.at_ key = key := ite_eq_left hk
  rw [e] at hh
  refine .inl ⟨c.place key, [a, b], 0, _, _, rfl, hh.1, hh.2.1, fun x hx => .inl ⟨rfl, 0, ha, ?_, fun size hs => ?_⟩⟩
  · unfold low; rw [bit_eq]; simp only [decide_eq_true_eq]; omega
  · rw [aim.buffer z hs, hh.high z aim hx, p3]
    refine .inr ⟨?_, ?_⟩ <;> simp only [Config.share] at * <;> unfold wide low high <;> omega

/-- The controller marked the descriptor of a frame that it sent. -/
theorem Lent.sent (z : c.Sizes) (aim : Aimed c t) {i : Nat} {y : Loan Job} (l : Lent c t s (256 + i) y) {a b : Nat}
    (hb : bit b 31) : y.Free driver c (.load (c.place (c.receives + i)) [a, b] 1 :: t) := by
  have h := l.asked
  unfold Asked at h
  rw [ite_eq_right (by omega)] at h
  obtain ⟨f, w, h1, h2, h3, h4, h5, h6, hh⟩ := h
  refine free_now l.before fun d hd => ?_
  rw [h1] at hd
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨p1, p2, p3, p4⟩ := share_high z l.share.1
  have e : c.at_ (256 + i) = c.receives + i := by unfold Config.at_; rw [ite_eq_right (by omega)]; omega
  rw [e] at hh
  refine .inl ⟨c.place (c.receives + i), [a, b], 1, _, _, rfl, hh.1, hh.2.1, fun x hx => .inr ⟨rfl, hb, by rw [h6.1]; decide, ?_⟩⟩
  have := p4 (d.start - (c.share (s.slots (256 + i)).share).start) (by omega)
  rw [Nat.add_sub_cancel' h2.1] at this
  rw [hh.high z aim hx, this, wide_low_high, h6.2]
  exact .inr ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Good.loadeds (z : c.Sizes) (g : Good c s t time loans) (at_ : Nat) (ws : List Nat) (first : Nat) :
    Goes c (.load at_ ws first :: t) time n loans (loaded c s at_ ws first) := by
  have g' := g.loads at_ first ws
  have hc := z.counts
  unfold loaded
  split
  · next a b =>
    split
    · exact g'.quiets
    next hr =>
    have hr : s.phase = running := Decidable.not_not.mp hr
    have set := g'.runs hr
    have sm := g.small
    split
    · next h =>
      obtain ⟨rfl, h2, rfl⟩ := h
      dsimp only
      split
      · exact (easy_receive z set).alone g' hr
      split
      · exact g'.fails z (by rw [hr]; decide)
      next hb _ =>
      have hk : Open c s (256 + s.send) := .inr ⟨by omega, by unfold Waits; omega⟩
      obtain ⟨y, hy, -, l⟩ := g.open_ _ hk
      have w := g.dues 0
      obtain ⟨h1, h2'⟩ := g'.gives (n := n) (s' := { s.mark (s.slots (256 + s.send)).share 0 with
          send := round (s.send + 1) c.sends, sending := s.sending - 1 }) hr hk hy (l.sent z (g.runs hr).2.2 (Decidable.not_not.mp hb))
        (moved := some (s.slots (256 + s.send)).length) (fun m hm => by
          cases hm
          have h := l.asked
          unfold Asked at h
          rw [ite_eq_right (by omega)] at h
          obtain ⟨f, w, h1, h2, h3, h4, -⟩ := h
          rw [h1, h4]; show f.length ≤ [f.length].sum; simp)
        (fun k => by
          simp only [Open, Waits, round, State.mark]
          split <;> omega)
        rfl ⟨sm.1, by simp only [round]; split <;> omega, by simp only; omega⟩ (fun i j hij hj => by
          have hj : j < s.sending - 1 := hj
          have e : ∀ i, i < s.sending - 1 → round (round (s.send + 1) c.sends + i) c.sends = round (s.send + (i + 1)) c.sends := by
            intro i hi; unfold round; split <;> split <;> split <;> omega
          simp only [e i (by omega), e j hj]
          exact g.dues (i + 1) (j + 1) (by omega) (by omega))
      exact (easy_send z set).goes h2' hr (before := []) (fun _ h => by cases h) h1 id
    split
    · next h =>
      obtain ⟨rfl, h2, rfl⟩ := h
      dsimp only
      split
      · exact (easy_rests z set).alone g' hr
      next ha =>
      have hk : Open c s s.receive := .inl ⟨by omega, by unfold Waits; omega⟩
      obtain ⟨y, hy, -, l⟩ := g.open_ _ hk
      obtain ⟨h1, h2'⟩ := g'.gives (n := n) (s' := { s.mark (s.slots s.receive).share 0 with
          receive := round (s.receive + 1) c.receives, receiving := s.receiving - 1 }) hr hk hy
        (l.received z (g.runs hr).2.2 (by omega) (Decidable.not_not.mp ha))
        (moved := Ethernet.accept c.buffer (claim b)) (fun m hm => by
          have h := l.asked
          unfold Asked at h
          rw [ite_eq_left (by omega)] at h
          rw [h.1]
          have := ((Ethernet.accept_keeps.right _ _ _).mp hm).2.2.2
          show m ≤ [(c.share _).length].sum
          simpa [Config.share] using this)
        (fun k => by
          simp only [Open, Waits, round, State.mark]
          split <;> omega)
        rfl ⟨⟨by simp only [round]; split <;> omega, by simp only; omega⟩, sm.2⟩ (fun i j hij hj => g.dues i j hij hj)
      refine (easy_receive z set).goes h2' hr ?_ h1 id
      simp only [List.forall_mem_cons]; exact ⟨trivial, nofun⟩
    · exact g'.quiets
  · exact g'.quiets

/-! ## A request comes -/

theorem low_split (a k : Nat) (h : a % 64 = 0) (hk : k < 4) : low a + k < 2 ^ 32 ∧ (low a + k) / 4 * 4 = low a := by
  unfold low; omega

theorem share_of {x k : Nat} (h : c.data ≤ x) (hk : k = c.shareOf x) :
    c.data + c.buffer * k ≤ x := by
  have := Nat.mul_div_le (x - c.data) c.buffer
  subst hk; unfold Config.shareOf; omega

theorem Good.submits (z : c.Sizes) (g : Good c s t time loans) (hn : n ≤ s.serial) (q : Job) :
    Goes c t time n loans (submit c s q) := by
  have refused : Goes c t time n loans (s, [], [.refused q]) := ⟨n, loans, .refuses (d := driver) q .nil, id, g⟩
  have hc := z.counts
  have sm := g.small
  have hb' := z.buffer
  unfold submit
  dsimp only
  split
  · exact refused
  next h0 =>
  have hr : s.phase = running := Decidable.not_not.mp fun h => h0 (.inl h)
  have set := g.runs hr
  split
  · next b =>
    split
    · next h =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      generalize hk : c.shareOf b.start = k at *
      generalize hi : round (s.receive + s.receiving) c.receives = i
      have hi' : i < c.receives ∧ ¬ Waits s.receive s.receiving c.receives i := by
        subst hi; unfold Waits round; split <;> omega
      have hb : b = c.share k := by
        cases b; simp only [Config.share] at *; rw [h3, h4]
      obtain ⟨p1, p2, p3, -⟩ := share_high z h2
      have at_ : c.at_ i = i := ite_eq_left (by omega)
      have w2 : (if i + 1 = c.receives then 2 else 0) = 0 ∨ (if i + 1 = c.receives then 2 else 0) = 2 := by split <;> simp
      have ls : low b.start % 64 = 0 := by rw [hb]; unfold low; omega
      refine g.takes z hr hn (key := i) (share := k) (x := ⟨s.serial, k, 0, 0⟩) (b := b) ⟨rfl, rfl⟩ h2 h5 ?_ ?_ ?_ hr rfl ⟨rfl, rfl⟩ rfl rfl
        ⟨⟨sm.1.1, h6⟩, sm.2⟩ rfl ?_ ?_
      · unfold Open; intro h; rcases h with h | h
        · exact hi'.2 h.2
        · omega
      · intro j; subst hi
        simp only [Open, Waits, round, State.lend, State.put, State.mark]
        split <;> omega
      · simp only [List.forall_mem_cons]
        refine ⟨trivial, ⟨i, _, _, _, by unfold Config.entries; omega, rfl, rfl, by unfold Config.last; rw [ite_eq_left (.inl hi'.1)], ?_, at_.symm⟩,
          fine_goes z set, nofun⟩
        unfold Okay; rw [ite_eq_left hi'.1]
        refine ⟨fun e => ?_, fun _ => ⟨k, h2, ?_⟩⟩
        · rw [ite_eq_left e, bit_eq]; simp only [decide_eq_true_eq]; omega
        · rw [hb, p3]
          have : (low (c.share k).start + if i + 1 = c.receives then 2 else 0) / 4 * 4 = low (c.share k).start := by
            rw [hb] at ls; omega
          rw [this, wide_low_high]
      · unfold Asked; rw [ite_eq_left (by omega)]
        refine ⟨by rw [hb], _, w2, ?_⟩
        rw [at_, hb]
        exact holds_same (last := 0)
      · intro j j' hj hj'
        have e : ∀ x : Nat, ¬ 256 + x = i := by omega
        simp only [State.lend, State.put, State.mark, e, ite_false]
        exact g.dues j j' hj hj'
    · exact refused
  · next b =>
    split
    · next h =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      have so := share_of h1 rfl
      generalize hk : c.shareOf b.start = k at *
      generalize hi : round (s.send + s.sending) c.sends = i
      have hi' : i < c.sends ∧ ¬ Waits s.send s.sending c.sends i := by
        subst hi; unfold Waits round; split <;> omega
      have inside : (c.share k).start ≤ b.start ∧ b.start + b.length ≤ (c.share k).start + c.buffer := by
        simp only [Config.share]; omega
      obtain ⟨p1, p2, -, p4⟩ := share_high z h2
      have hw := p4 (b.start - (c.share k).start) (by omega)
      rw [Nat.add_sub_cancel' inside.1] at hw
      have at_ : c.at_ (256 + i) = c.receives + i := by unfold Config.at_; rw [ite_eq_right (by omega)]; omega
      have w2 : (if i + 1 = c.sends then 2 ^ 30 else 0) = 0 ∨ (if i + 1 = c.sends then 2 ^ 30 else 0) = 2 ^ 30 := by split <;> simp
      have bitsok : bit (0x8000 + b.length + if i + 1 = c.sends then 2 ^ 30 else 0) 31 = false ∧
          bits (0x8000 + b.length + if i + 1 = c.sends then 2 ^ 30 else 0) 0 14 = b.length := by
        rw [bit_eq]; unfold bits; simp only [decide_eq_false_iff_not]; omega
      refine g.takes z hr hn (key := 256 + i) (share := k) (x := ⟨s.serial, k, b.length, later s.now c.limit⟩) (b := b) ⟨rfl, rfl⟩ h2 h6
        ?_ ?_ ?_ hr rfl ⟨rfl, rfl⟩ rfl rfl ⟨sm.1, sm.2.1, h7⟩ rfl ?_ ?_
      · unfold Open; intro h; rcases h with h | h
        · omega
        · rw [Nat.add_sub_cancel_left] at h; exact hi'.2 h.2
      · intro j; subst hi
        simp only [Open, Waits, round, State.lend, State.put, State.mark]
        split <;> omega
      · simp only [List.forall_mem_cons]
        refine ⟨trivial, ⟨c.receives + i, _, _, _, by unfold Config.entries; omega, rfl, rfl,
          by unfold Config.last; rw [ite_eq_right (by omega)], ?_, at_.symm⟩, fine_goes z set, nofun⟩
        unfold Okay; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        refine ⟨fun e => ?_, fun _ => ⟨k, h2, ?_⟩⟩
        · rw [ite_eq_left (by omega), bit_eq]; simp only [decide_eq_true_eq]; omega
        · rw [hw, wide_low_high, bitsok.2]; exact .inr inside
      · unfold Asked; rw [ite_eq_right (by omega)]
        refine ⟨b, _, rfl, inside, ⟨h4, h5⟩, rfl, ?_, bitsok, ?_⟩
        · show later s.now c.limit ≤ time + c.limit
          rw [g.now]; exact later_le _ _
        · rw [at_]; exact holds_same (last := 1)
      · intro j j' hj hj'
        have hj' : j' < s.sending + 1 := hj'
        have e : ∀ j, j < s.sending → ¬ 256 + round (s.send + j) c.sends = 256 + i := by
          intro j hj e; subst hi; revert e; unfold round; split <;> split <;> omega
        simp only [State.lend, State.put, State.mark]
        by_cases l' : j' = s.sending
        · subst l'
          rw [hi]; simp only [ite_true]
          by_cases l : j = s.sending
          · subst l; rw [hi]; simp only [ite_true]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          · simp only [e j (by omega), ite_false]
            exact ⟨(g.dues j j (Nat.le_refl _) (by omega)).2, Nat.le_refl _⟩
        · simp only [e j (by omega), e j' (by omega), ite_false]
          exact g.dues j j' hj (by omega)
    · exact refused

/-! ## Time, and the other registers -/

theorem Good.ticks (z : c.Sizes) (g : Good c s t time loans) (now : Nat) : Goes c t (max now time) n loans (tick c s now) := by
  have g := g.clock now
  have calm : ∀ {s' : State}, Same s s' → s'.now = max now s.now → s'.phase = s.phase ∧ s'.step = s.step → Good c s' t (max now time) loans :=
    fun e hn hs => g.calm ⟨e.receive, e.receiving, e.send, e.sending, e.slots, e.marks, e.serial, e.since⟩ hn hs
  unfold tick
  dsimp only
  generalize later (max now s.now) 1000 = w
  split
  · next h => exact g.fails z (fun x => absurd (h.symm.trans x) (by decide))
  split
  · next h =>
    split
    · exact g.fails z (fun x => absurd (h.symm.trans x) (by decide))
    · exact goes_same _ rfl (calm ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl⟩)
  · exact goes_same _ rfl (calm ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl⟩)

theorem Good.hears (z : c.Sizes) (g : Good c s t time loans) (r v : Nat) : Goes c (.read r v :: t) time n loans (heard c s r v) := by
  have g' := g.reads r v
  unfold heard
  split
  · exact g'.readies z v
  split
  · exact g'.interrupts z v
  split
  · exact g'.tolds z v
  split
  · next hr =>
    subst hr
    split
    · next hp =>
      split
      · next hv =>
        subst hv
        refine goes_same _ rfl (g'.moves (s' := { s with step := 1 }) (P := Nowhere) .rfl (fun _ _ => id) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ g'.now (Nat.le_refl _)
          .rfl (fun h => absurd hp h) (fun _ => ⟨(g'.stops hp).told, fun _ => ?_⟩) ?_ ?_ ?_)
        · rw [List.takeWhile_cons]; simp
        all_goals intro h; exfalso; have h : s.phase = _ := h; rw [hp] at h; exact absurd h (by decide)
      · exact (g'.calm (s' := { s with rest := later s.now 1000 }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl⟩).quiets
    · exact g'.quiets
  split
  · next h => subst h; exact g.halts z v
  · exact g'.quiets

end OdoDrive.Gem

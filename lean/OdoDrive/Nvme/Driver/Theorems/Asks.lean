-- SPDX-License-Identifier: MIT
import OdoDrive.Nvme.Driver.Theorems.Steps

/-!
# The NVMe driver's steps keep its facts: requests and answers
-/

namespace OdoDrive.Nvme

variable {c : Config} {s s' : State} {t t' : Trace} {time : Nat} {loans : Loans Job}

/-! ## A request is taken -/

/-- The list that a command of a request names lies among the lists of pages. -/
theorem list_place (z : c.Sizes) {a : Nat} (pr : Prepared c t (.command 1 a)) {w : Nat → Nat} (hw : Command t a w) (hk : kind w = 1 ∨ kind w = 2)
    (hl : Lists w (c.chip.size w)) : c.table ≤ two w / 4096 * 4096 := by
  rcases pr with ⟨h, -⟩ | ⟨-, -, i, rfl, hi, job, f, st⟩
  · cases h
  have p := places c
  have b := z.base
  obtain ⟨h1, h2, -, h4⟩ := words_say f (st.command hw)
  have go : ∀ b, Lies c b ∧ Tells c w b → c.table ≤ two w / 4096 * 4096 := fun b ⟨l, tl⟩ => by
    unfold Lists at hl
    rw [tl.one, tl.size] at hl
    obtain ⟨p, e, -⟩ := second_lists z l hl
    rw [tl.two, e]; omega
  cases job with
  | flush => exact absurd (show kind w = 0 from h2) (by omega)
  | read first count b => exact go b (h4 b (.head _))
  | write first count b => exact go b (h4 b (.head _))

/-- A command is written where the controller does not look: its place is free. -/
theorem Most.free_place (z : c.Sizes) (g : Most c s t time loans) (hf : ¬ Open c s s.tail) {ws : List Nat}
    (hw : ws.length = 16) : (hardware c.chip).Careful (.store (c.queue + 64 * s.tail) ws 0) t := by
  intro p s' f u
  have pr := (rules z).follows f.follows g.kept
  have pl := Nvme.places c
  have d := z.depth
  have tl := g.small.tail
  unfold Span.Apart
  simp only [hw]
  cases p with
  | queue => exact absurd u id
  | answers base size =>
    cases u
    rcases pr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only <;> omega
  | page a =>
    cases u
    rcases pr with rfl | rfl <;> simp only <;> omega
  | command k a =>
    have pr' := pr
    rcases pr' with ⟨rfl, i, rfl, hi, -⟩ | ⟨rfl, -⟩
    · rcases u with rfl | ⟨h, -⟩
      · simp only; omega
      · exact absurd rfl h
    · rcases u with rfl | ⟨-, w, hw, hk, hl, rfl⟩
      · obtain ⟨key, ho, rfl⟩ := g.places.one a f
        have : key ≠ s.tail := fun e => hf (e ▸ ho)
        simp only; omega
      · have := list_place z pr hw hk hl
        simp only; omega

theorem after_lt (hd : 0 < c.depth) {i : Nat} (h : i < c.depth) : c.after i < c.depth := by unfold Config.after; split <;> omega

/-- Ringing hands over the next command alone. -/
theorem handed_one {i : Nat} (ht : s.tail < c.depth) (hd : 1 < c.depth) : Handed c.depth s.tail (c.after s.tail) i ↔ i = s.tail := by
  have := after_lt (by omega) ht
  unfold Handed; rw [ite_eq_left ⟨ht, this⟩]
  unfold Config.after at *
  split
  · split <;> omega
  · split <;> omega

/-- **A request gets the next place.** -/
theorem Good.takes (z : c.Sizes) (g : Good c s t time loans) {q : Job} {b : Span} {reads : Nat} {care : List Action}
    (hp : s.phase = running) (hm : s.serial < many) (hf : ¬ s.Taken s.tail) (fit : Fit c q)
    (hb : q.buffers = [b] ∨ q.buffers = [] ∧ b.length = 0) (hc : added care = [])
    (ap : ∀ key, Open c s key → ∀ b' ∈ q.buffers, ¬ Meets (s.slots key).start (s.slots key).length b'.start b'.length) :
    Goes c s t time loans (take c s q b reads care) := by
  intro n hn
  have m := g.most
  have sm := m.small
  have d := z.depth
  have tl := sm.tail
  have ph : ∀ x, x ≠ running → s.phase ≠ x := fun x hx e => hx (e.symm.trans hp)
  have db := doorbells c
  have ge := (db.1 1).1
  have t1 := m.talk.tables
  rw [ite_eq_right (ph _ (by decide))] at t1
  have shut : ¬ Open c s s.tail := fun h => hf h.2
  have wl := words_length (c := c) s.tail q
  -- The store.
  have a1 : Allows c (.store (c.queue + 64 * s.tail) (c.words s.tail q) 0) t := .inr (.inr (.inr ⟨s.tail, q, tl, fit, rfl, rfl⟩))
  have o1 : Over c (· = s.tail) t (.store (c.queue + 64 * s.tail) (c.words s.tail q) 0 :: t) :=
    over_event z a1 fun key ws l hk e => by simp only [Event.store.injEq] at e; omega
  have so : Sent (.store (c.queue + 64 * s.tail) (c.words s.tail q) 0 :: t) (c.queue + 64 * s.tail) (at_ (c.words s.tail q)) := sent_same wl
  -- The doorbell.
  have bell : ∀ v, Bell (.store (c.queue + 64 * s.tail) (c.words s.tail q) 0 :: t) (c.chip.tail 1) v → v = s.tail := fun v hv => by
    have := m.regs.bell1 v (bell_store.mp hv); rw [ite_eq_left hp] at this; exact this
  have a2 : Allows c (.write (c.chip.tail 1) (c.after s.tail)) (.store (c.queue + 64 * s.tail) (c.words s.tail q) 0 :: t) := by
    refine ⟨aim_other ?_, fun e => absurd e.symm (control_tail 1), fun e => absurd e.symm db.2.1, fun _ => ⟨o1.tabled _ t1, fun old i hb hh => ?_⟩⟩
    · unfold adminSizes adminQueueLow adminQueueHigh adminDoneLow adminDoneHigh; omega
    · rw [bell old hb] at hh; rw [(handed_one tl (by omega)).mp hh]; exact ⟨tl, q, fit, so⟩
  have o := o1.trans (over_event z a2 nofun)
  have kp := o.kept m.kept
  have before : ∀ {k a}, (hardware c.chip).At (.write (c.chip.tail 1) (c.after s.tail) :: .store (c.queue + 64 * s.tail) (c.words s.tail q) 0 :: t)
      (.command k a) → (hardware c.chip).At t (.command k a) ∨ k = 1 ∧ a = c.queue + 64 * s.tail := fun {k a} h => by
    rcases at_command z kp _ h k a rfl with ⟨h, -⟩ | ⟨new, old, i, e, hb, h⟩
    · exact .inl (at_before z (o1.kept m.kept) (fun _ _ => nofun) h).1
    · simp only [Event.write.injEq] at e
      rcases h with ⟨rfl, -⟩ | ⟨rfl, hh, rfl⟩
      · exact absurd e.1.symm db.2.1
      · rw [bell old hb, ← e.2] at hh; rw [(handed_one tl (by omega)).mp hh]; exact .inr ⟨rfl, rfl⟩
  have free := m.free_place z shut wl
  unfold take
  generalize hdue : later s.now c.limit = due
  have dle : due ≤ time + c.limit := by rw [← hdue, ← m.now]; exact Nat.min_le_left _ _
  -- Which requests are open now.
  have op : ∀ key, Open c { s.put s.tail ⟨s.serial + 1, b.start, b.length, due, reads⟩ with
      tail := c.after s.tail, serial := s.serial + 1, due := min s.due due } key ↔ Open c s key ∨ key = s.tail := by
    intro key
    unfold Open State.Taken State.put
    simp only
    by_cases e : key = s.tail
    · subst e; simp only [ite_true, or_true, iff_true]; exact ⟨tl, by have := sm.young; omega⟩
    · simp only [e, ite_false, or_false]
  have tr : added (care ++ [.store (c.queue + 64 * s.tail) (c.words s.tail q) 0, .write (c.chip.tail 1) (c.after s.tail)]) ++ t =
      .write (c.chip.tail 1) (c.after s.tail) :: .store (c.queue + 64 * s.tail) (c.words s.tail q) 0 :: t := by
    rw [added_append, hc, List.append_nil]; rfl
  have none := m.shut s.tail shut
  refine ⟨s.serial + 1, loans.set s.tail (some ⟨s.serial, q, t, time, false⟩), ?_, Nat.le_refl _, ?_, ?_⟩
  · refine .takes (d := driver) s.tail s.serial q none hn ?_ ?_ ?_ .nil
    · intro b' hb'
      obtain ⟨-, -, -, x, hx, x1, x2⟩ := z.data
      refine ⟨x, hx, .inr ?_⟩
      have lies : Lies c b' := by
        cases q with
        | flush => cases hb'
        | read first count b => cases List.mem_singleton.mp hb'; exact Fit.lies fit
        | write first count b => cases List.mem_singleton.mp hb'; exact Fit.lies (first := first) (count := count) fit
      obtain ⟨-, -, l3, -, l5⟩ := lies
      omega
    · rcases hb with h | ⟨h, -⟩ <;> show (Job.buffers q).Pairwise _ <;> rw [h] <;> simp
    · intro j x hj b' hb' b'' hb''
      have oj : Open c s j := Classical.byContradiction fun h => by rw [m.shut j h] at hj; cases hj
      obtain ⟨y, h1, -, lent⟩ := m.open_ j oj
      rw [hj] at h1; cases h1
      have := ap j oj b' hb'
      rcases lent.buffer with h | ⟨h, -⟩
      · have hb'' : b'' ∈ x.request.buffers := hb''
        rw [h] at hb''; cases List.mem_singleton.mp hb''
        unfold Meets at this; unfold Span.Apart; simp only
        split at this <;> omega
      · have hb'' : b'' ∈ x.request.buffers := hb''
        rw [h] at hb''; cases hb''
  · simp only
    rw [tr]
    refine ⟨?_, ?_⟩
    · exact {
        now := m.now, kept := kp
        small := {
          head := sm.head, turn := sm.turn, tail := after_lt (by omega) tl, young := ⟨by have := sm.young.1; show s.since ≤ s.serial + 1; omega, hm⟩
          marks := fun key => by
            have := sm.marks key
            show (if key = s.tail then _ else s.slots key).mark ≤ s.serial + 1
            split
            · exact Nat.le_refl _
            · omega
          most := sm.most
          idle := fun _ h => absurd hp h
          dues := fun _ key h => by
            show min s.due due ≤ (if key = s.tail then _ else s.slots key).due
            split
            · exact Nat.min_le_right _ _
            · next e =>
              have := sm.dues hp key (((op key).mp h).resolve_right e)
              exact Nat.le_trans (Nat.min_le_left _ _) this }
        regs := by
          refine ⟨fun _ _ h => absurd hp h, fun h => absurd hp h, fun v hv => ?_⟩
          rw [bell_write, ite_eq_right (by simp [stops, (control_tail 1).symm]), ite_eq_left rfl] at hv
          show v = if s.phase = running then c.after s.tail else 0
          rw [ite_eq_left hp]; exact hv
        places := by
          refine ⟨⟨.inr ⟨1, .inl rfl⟩, free, m.places.careful⟩, fun a h => ?_, fun a h => ?_, fun h => ?_⟩
          · rcases before h with h | ⟨-, h⟩
            · obtain ⟨key, h1, h2⟩ := m.places.one a h
              exact ⟨key, (op key).mpr (.inl h1), h2⟩
            · exact ⟨s.tail, (op _).mpr (.inr rfl), h⟩
          · rcases before h with h | ⟨h, -⟩
            · exact m.places.zero a h
            · cases h
          · rcases h with h | h | h <;> exact absurd (show s.phase = _ from h) (ph _ (by decide))
        talk := by
          refine ⟨?_, fun h => absurd h (ph _ (by decide)), fun h => ?_, fun h => absurd h (ph _ (by decide)), fun _ => ?_,
            fun h => absurd h (ph _ (by decide)), fun h => absurd h (ph _ (by decide)), fun _ => ?_⟩
          · show if s.phase = filling then _ else _
            rw [ite_eq_right (ph _ (by decide))]; exact o.tabled _ t1
          · rcases h with h | h <;> exact absurd (show s.phase = _ from h) (ph _ (by decide))
          · exact .stays _ (.stays _ (m.talk.answers (.inr hp)))
          · obtain ⟨page, words, format, h1, h2, h3⟩ := m.talk.formatted (.inr hp)
            exact ⟨page, words, format, .stays _ (.stays _ h1), .tail _ (.tail _ h2), .tail _ (.tail _ h3.1), h3.2⟩
        open_ := fun key h => by
          have h := (op key).mp h
          by_cases e : key = s.tail
          · subst e
            refine ⟨_, Loans.set_self .., ?_, ?_⟩
            · show false = decide (s.phase = halting)
              rw [hp]; decide
            · refine ⟨?_, o.more, fit, ?_, ?_, so⟩ <;> simp only [State.put, ite_true]
              · exact dle
              · exact hb
          · have h := h.resolve_right e
            obtain ⟨y, h1, h2, h3⟩ := m.open_ key h
            exact ⟨y, by rw [Loans.set_other _ _ e]; exact h1, h2, h3.over o h.1 e (by simp only [State.put, ite_eq_right e])⟩
        shut := fun key h => by
          have h := mt (op key).mpr h
          rw [Loans.set_other _ _ fun e => h (.inr e)]
          exact m.shut key fun x => h (.inl x) }
    · intro i hi
      obtain ⟨-, -, h3⟩ := g.seens i hi
      refine ⟨fun h => absurd h (ph _ (by decide)), fun h => ?_, fun _ => ?_⟩
      · rcases h with h | h <;> exact absurd (show s.phase = _ from h) (ph _ (by decide))
      · obtain ⟨v, h4, h5⟩ := h3 hp
        refine ⟨v, ?_, h5⟩
        show Seen (.store (c.queue + 64 * s.tail) (c.words s.tail q) 0 :: t) _ _
        refine seen_more h4 fun a ws l e => ?_
        rcases e with e | e <;> cases e
        have pl := Nvme.places c
        right; rw [wl]; unfold Config.sign; omega
  · intro _ _ _; exact m.talk.formatted (.inr hp)

theorem shift_pos (n k : Nat) (h : 1 ≤ n) : 1 ≤ n * 2 ^ k := Nat.mul_pos h (Nat.two_pow_pos _)

/-- **Whatever the caller asks for.** -/
theorem Good.submits (z : c.Sizes) (g : Good c s t time loans) (q : Job) : Goes c s t time loans (submit c s q) := by
  have sm := g.most.small
  have refused : Goes c s t time loans (s, [], [.refused q]) := fun n hn =>
    ⟨n, loans, .refuses _ .nil, hn, g, by intro k q h; simp at h⟩
  unfold submit
  simp only
  split
  · exact refused
  · next h =>
    have hp : s.phase = running := Decidable.byContradiction fun x => h (.inl x)
    have hm : s.serial < many := Nat.lt_of_not_le fun x => h (.inr (.inl x))
    have hf : ¬ s.Taken s.tail := fun x => h (.inr (.inr (.inl x)))
    have fit : ∀ {first count b}, c.Takes s first count b → Fit c (.read first count b) := fun ⟨h1, h2, h3, _⟩ =>
      ⟨⟨h1.1, h1.2.1, h1.2.2.1, Nat.le_trans h1.2.2.2 sm.most⟩, h3.1, h3.2.1, by omega⟩
    have hole : ∀ {b}, c.Free s b → ∀ key, Open c s key → ∀ b' ∈ [b], ¬ Meets (s.slots key).start (s.slots key).length b'.start b'.length := by
      intro b h key ho b' hb'
      cases List.mem_singleton.mp hb'; exact h key ho.1 ho.2
    cases q with
    | read first count b =>
      simp only
      split
      · next ht => exact g.takes z hp hm hf (fit ht) (.inl rfl) rfl (hole ht.2.2.2)
      · exact refused
    | write first count b =>
      simp only
      split
      · next ht => exact g.takes z hp hm hf (fit ht) (.inl rfl) rfl (hole ht.2.2.2)
      · exact refused
    | flush => exact g.takes z hp hm hf trivial (.inr ⟨rfl, rfl⟩) rfl nofun

/-! ## An answer is read -/

/-- The controller has said that it is done with this command. -/
theorem Good.answered_ (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = running) {w0 w1 a b : Nat} (hb : bits b 16 1 = s.turn)
    (ha : bits a 16 16 = 1) (ho : Open c s (bits b 0 16)) :
    Answered c.chip (.load (c.done + 16 * s.head) [w0, w1, a, b] 3) t 1 (c.queue + 64 * bits b 0 16) := by
  have m := g.most
  have d := z.depth
  obtain ⟨old, h1, h2⟩ := (g.seens s.head m.small.head).2.2 hp
  have tn := m.small.turn
  obtain ⟨y, -, -, lent⟩ := m.open_ _ ho
  have ks := ho.1
  obtain ⟨-, -, cid, -⟩ := words_say lent.fit (w := at_ (c.words (bits b 0 16) y.request)) fun _ _ => rfl
  refine ⟨c.done, c.depth, s.head, _, old, a, b, rfl, follows_paths (m.talk.answers (.inr hp)), m.small.head, rfl, rfl, h1, ?_, ha,
    ⟨_, lent.sent 0 (by decide), by rw [cid]; omega⟩, ?_⟩
  · have e : bit b 16 = decide (s.turn = 1) := by
      rw [bit_eq, ← hb]; unfold bits; rfl
    rw [e]
    simp only [Nat.lt_irrefl, false_iff] at h2
    intro x
    rw [← x] at h2
    simp only [decide_eq_true_eq] at h2
    exact iff_not_self h2
  · intro a' v f hw e
    have pr := (rules z).follows (follows_hardware f) m.kept
    rcases pr with ⟨h, -⟩ | ⟨-, -, i, rfl, hi, job, fit, st⟩
    · cases h
    have : v = at_ (c.words i job) 0 := wrote_word (st 0 (by decide)) hw
    obtain ⟨-, -, cid', -⟩ := words_say fit (w := at_ (c.words i job)) fun _ _ => rfl
    rw [this, cid'] at e
    omega

/-- **The request that an answer names is over.** -/
theorem Good.closes (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = running) {w0 w1 a b : Nat} (hb : bits b 16 1 = s.turn)
    (ha : bits a 16 16 = 1) (hk : bits b 0 16 < c.depth) (ht : s.Taken (bits b 0 16)) :
    Goes c s (.load (c.done + 16 * s.head) [w0, w1, a, b] 3 :: t) time loans (completed c s a b) := by
  intro n hn
  have m := g.most
  have sm := m.small
  have d := z.depth
  have hd := sm.head
  have tn := sm.turn
  have ph : ∀ x, x ≠ running → s.phase ≠ x := fun x hx e => hx (e.symm.trans hp)
  have ho : Open c s (bits b 0 16) := ⟨hk, ht⟩
  have an := g.answered_ z hp (w0 := w0) (w1 := w1) hb ha ho
  have m' := m.told z (.inr ⟨c.done + 16 * s.head, [w0, w1, a, b], 3, rfl⟩)
  unfold completed
  simp only
  rw [ite_eq_right (fun h => h hb), ite_eq_left ⟨ha, hk, ht⟩]
  generalize hkey : bits b 0 16 = key at *
  obtain ⟨y, y1, y2, lent⟩ := m.open_ key ho
  have t1 := m.talk.tables
  rw [ite_eq_right (ph _ (by decide))] at t1
  -- What is open now.
  have op : ∀ (h t' : Nat) k, Open c { s.put key { s.slots key with mark := 0 } with head := h, turn := t', owed := 1 } k ↔ Open c s k ∧ k ≠ key := by
    intro h t' k
    unfold Open State.Taken State.put
    simp only
    by_cases e : k = key
    · subst e; simp
    · simp [e]
  refine ⟨n, loans.set key none, ?_, hn, ?_, ?_⟩
  · have e : (s.slots key).mark - 1 = y.ticket := by rw [lent.ticket]; rfl
    show Says c _ time n loans [.finished ((s.slots key).mark - 1) _, .returned ((s.slots key).mark - 1)] n _
    rw [e]
    refine says_closed (d := driver) y1 (by rw [y2, hp]; decide) (free_now lent.before fun b' hb' => ?_) fun k hk => ?_
    · obtain ⟨-, asks, -, tells⟩ := words_say lent.fit (w := at_ (c.words key y.request)) fun _ _ => rfl
      have hb' : b' ∈ y.request.buffers := hb'
      refine .inr ⟨1, _, _, an, by decide, lent.sent, ?_, fun x hx => ?_⟩
      · cases hq : y.request with
        | flush => rw [hq] at hb'; cases hb'
        | read => rw [hq] at asks; exact .inr asks.1
        | write => rw [hq] at asks; exact .inl asks.1
      · obtain ⟨l, tl⟩ := tells b' hb'
        exact data_whole z l tl (fun i hi => t1 i (by omega)) hx
    · split at hk
      · cases hk
        show _ ≤ ((Job.buffers y.request).map _).sum
        rcases lent.buffer with h | ⟨h, h'⟩ <;> rw [h] <;> simp [*]
      · cases hk
  · have tr : ∀ r : Prop, [Decidable r] → ∀ sp nx, added ((if r then [Action.refresh sp] else []) ++ [.load nx 4 3]) = [] := by
      intro r _ sp nx; split <;> rfl
    show Good c _ (added ((if _ then _ else _) ++ [.load _ 4 3]) ++ _) time _
    rw [tr, List.nil_append]
    refine ⟨?_, ?_⟩
    · exact {
        now := m.now, kept := m'.kept
        small := {
          head := after_lt (by omega) hd
          turn := by show (if s.head + 1 = c.depth then 1 - s.turn else s.turn) ≤ 1; split <;> omega
          tail := sm.tail, young := sm.young
          marks := fun k => by
            show (if k = key then _ else s.slots k).mark ≤ s.serial
            split
            · exact Nat.zero_le _
            · exact sm.marks k
          most := sm.most
          idle := fun _ h => absurd hp h
          dues := fun _ k h => by
            obtain ⟨h1, h2⟩ := (op _ _ k).mp h
            show s.due ≤ (if k = key then _ else s.slots k).due
            rw [ite_eq_right h2]; exact sm.dues hp k h1 }
        regs := ⟨m'.regs.halted, m'.regs.bell0, m'.regs.bell1⟩
        places := by
          refine ⟨m'.places.careful, fun x h => ?_, m'.places.zero, m'.places.away⟩
          obtain ⟨h1, h2⟩ := at_before z m'.kept (fun _ _ => nofun) h
          obtain ⟨k, h3, rfl⟩ := m.places.one x h1
          exact ⟨k, (op _ _ k).mpr ⟨h3, fun e => h2 (.inr (e ▸ an))⟩, rfl⟩
        talk := ⟨m'.talk.tables, m'.talk.clears, m'.talk.admin, m'.talk.page, m'.talk.answers, m'.talk.steps, m'.talk.reading, m'.talk.formatted⟩
        open_ := fun k h => by
          obtain ⟨h1, h2⟩ := (op _ _ k).mp h
          obtain ⟨y, h3, h4, h5⟩ := m'.open_ k h1
          exact ⟨y, by rw [Loans.set_other _ _ h2]; exact h3, h4, h5.over (P := Nowhere) .rfl h1.1 id
            (by simp only [State.put, ite_eq_right h2])⟩
        shut := fun k h => by
          by_cases e : k = key
          · subst e; exact Loans.set_self ..
          · rw [Loans.set_other _ _ e]
            exact m.shut k fun x => h ((op _ _ k).mpr ⟨x, e⟩) }
    · intro i hi
      refine ⟨fun h => absurd h (ph _ (by decide)), fun h => ?_, fun _ => ?_⟩
      · rcases h with h | h <;> exact absurd (show s.phase = _ from h) (ph _ (by decide))
      · show ∃ v, Seen _ (c.sign i) v ∧ (bit v 16 = true ↔ (i < c.after s.head ↔ (if s.head + 1 = c.depth then 1 - s.turn else s.turn) = 1))
        by_cases e : i = s.head
        · subst e
          refine ⟨b, ?_, ?_⟩
          · unfold Seen Config.sign
            rw [ite_eq_left (by simp only [List.length_cons, List.length_nil]; omega),
              show (c.done + 16 * s.head + 12 - (c.done + 16 * s.head)) / 4 = 3 by omega]; rfl
          · have eb : bit b 16 = true ↔ s.turn = 1 := by
              rw [bit_eq, ← hb]; unfold bits; simp
            rw [eb]; unfold Config.after
            split <;> omega
        · obtain ⟨v, h4, h5⟩ := (g.seens i hi).2.2 hp
          refine ⟨v, seen_more h4 fun a' ws l e' => ?_, ?_⟩
          · rcases e' with e' | e' <;> cases e'
            unfold Config.sign; simp only [List.length_cons, List.length_nil]; omega
          · rw [h5]; unfold Config.after
            split <;> omega
  · intro k q h; simp [closed] at h

/-- An old answer was read again. -/
theorem Good.olds (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = running) {w0 w1 a b : Nat} (hb : bits b 16 1 ≠ s.turn) :
    Good c s (.load (c.done + 16 * s.head) [w0, w1, a, b] 3 :: t) time loans := by
  have tn := g.most.small.turn
  refine ⟨g.most.told z (.inr ⟨_, _, _, rfl⟩), fun i hi => ?_⟩
  have ph : ∀ x, x ≠ running → s.phase ≠ x := fun x hx e => hx (e.symm.trans hp)
  refine ⟨fun h => absurd h (ph _ (by decide)), fun h => ?_, fun _ => ?_⟩
  · rcases h with h | h <;> exact absurd h (ph _ (by decide))
  · by_cases e : i = s.head
    · subst e
      refine ⟨b, ?_, ?_⟩
      · unfold Seen Config.sign
        rw [ite_eq_left (by simp only [List.length_cons, List.length_nil]; omega),
          show (c.done + 16 * s.head + 12 - (c.done + 16 * s.head)) / 4 = 3 by omega]; rfl
      · have : bits b 16 1 < 2 := by unfold bits; omega
        have eb : bit b 16 = true ↔ bits b 16 1 = 1 := by rw [bit_eq]; unfold bits; simp
        rw [eb]; omega
    · obtain ⟨v, h4, h5⟩ := (g.seens i hi).2.2 hp
      refine ⟨v, seen_more h4 fun a' ws l e' => ?_, h5⟩
      rcases e' with e' | e' <;> cases e'
      unfold Config.sign; simp only [List.length_cons, List.length_nil]; omega

/-- The controller learns how far its answers were read. -/
theorem Good.rings (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = running) (v owed : Nat) :
    Goes c s t time loans ({ s with owed }, [.write (c.chip.head 1) v], []) := by
  have m := g.most
  have ph : ∀ x, x ≠ running → s.phase ≠ x := fun x hx e => hx (e.symm.trans hp)
  have a1 : Allows c (.write (c.chip.head 1) v) t := head_allowed (.inr rfl)
  have o : Over c Nowhere t (.write (c.chip.head 1) v :: t) := over_event z a1 nofun
  obtain ⟨w1, w2⟩ := where_write z m a1 (.inr ⟨1, .inr rfl⟩) (head_tail 1)
  have hc : c.chip.head 1 ≠ control := by have := ((doorbells c).1 1).2; unfold control; omega
  have t1 := m.talk.tables
  rw [ite_eq_right (ph _ (by decide))] at t1
  refine goes_acts (s' := { s with owed }) ⟨?_, ?_⟩ rfl
  · show Most c _ (.write (c.chip.head 1) v :: t) time loans
    have sm := m.small
    refine m.moves (s' := { s with owed }) o (fun _ _ => id) ⟨rfl, rfl, rfl⟩ m.now .rfl ⟨sm.head, sm.turn, sm.tail, sm.young, sm.marks, sm.most, sm.idle, sm.dues⟩ ?_ ?_ ?_
    · refine ⟨fun _ _ h => absurd hp h, fun h => absurd hp h, fun x hx => ?_⟩
      rw [bell_write, ite_eq_right (by simp [stops, hc]), ite_eq_right (head_tail 1 1)] at hx
      exact m.regs.bell1 x hx
    · exact ⟨w1, fun a h => m.places.one a (w2 _ _ h), fun a h => m.places.zero a (w2 _ _ h), fun h => by
        rcases h with h | h | h <;> exact absurd h (ph _ (by decide))⟩
    · refine ⟨?_, fun h => absurd h (ph _ (by decide)), fun h => ?_, fun h => absurd h (ph _ (by decide)), fun _ => ?_,
        fun h => absurd h (ph _ (by decide)), fun h => absurd h (ph _ (by decide)), fun _ => ?_⟩
      · show if s.phase = filling then _ else _
        rw [ite_eq_right (ph _ (by decide))]; exact o.tabled _ t1
      · rcases h with h | h <;> exact absurd h (ph _ (by decide))
      · exact .stays _ (m.talk.answers (.inr hp))
      · obtain ⟨page, words, format, h1, h2, h3⟩ := m.talk.formatted (.inr hp)
        exact ⟨page, words, format, .stays _ h1, .tail _ h2, .tail _ h3.1, h3.2⟩
  · intro i hi
    exact g.seens i hi

/-! ## Every call -/

variable {n : Nat}

/-- A state that differs in what no fact is about. -/
theorem Good.rested (g : Good c s t time loans) (rest : Nat) : Good c { s with rest } t time loans :=
  g.calm ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl g.most.small.most rfl

/-- **An answer to an admin command.** -/
theorem Good.answers (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = asking)
    (hs : s.step ≠ 1 ∧ s.step ≠ 3 ∧ s.step ≠ 4) (a b : Nat) : Goes c s t time loans (answered c s a b) := by
  have st := g.most.talk.steps hp
  have nn := number_is s.step
  unfold answered
  simp only
  split
  · exact g.quiets
  split
  · exact g.most.fails z (by rw [hp]; decide)
  split
  · next h =>
    -- The next look is at what the command brought.
    have m := g.most
    have ph : s.phase ≠ halting ∧ s.phase ≠ running := by rw [hp]; decide
    have sm := m.small
    have num : number (s.step + 1) = number s.step := by rcases h with h | h <;> rw [h] <;> rfl
    refine goes_same (s' := { s with step := s.step + 1 }) ⟨m.starts ph ph.1 .rfl ⟨rfl, rfl, rfl⟩ rfl ⟨sm.head, sm.turn, sm.tail⟩ sm.most
      ⟨m.regs.halted, fun h v hv => ?_, m.regs.bell1⟩ m.places.careful (m.no_one ph) (fun a h => ?_) m.places.away ?_, ?_⟩ rfl rfl
    · show v = if s.phase = asking then number (s.step + 1) + 1 else 0
      rw [num]; exact m.regs.bell0 h v hv
    · obtain ⟨i, h1, h2, h3, h4⟩ := m.places.zero a h
      exact ⟨i, h1, h2, h3, fun h => by show i ≤ number (s.step + 1); rw [num]; exact h4 h⟩
    · have t := m.talk
      have t1 := t.tables
      rw [ite_eq_right (by rw [hp]; decide)] at t1
      refine ⟨?_, fun h => absurd (hp.symm.trans h) (by decide), t.admin, fun _ h => t.page hp ?_, fun h => ?_, fun _ => ?_, fun _ h => ?_, fun h => ?_⟩
      · show if s.phase = filling then _ else _
        rw [ite_eq_right (by rw [hp]; decide)]; exact t1
      · have h : 2 ≤ s.step + 1 := h; omega
      · rcases h with ⟨-, h⟩ | h
        · have h : 6 ≤ s.step + 1 := h; omega
        · exact absurd h ph.2
      · show s.step + 1 < 8; omega
      · have h : s.step + 1 = 4 := h; omega
      · rcases h with ⟨-, h⟩ | h
        · have h : 5 ≤ s.step + 1 := h; omega
        · exact absurd h ph.2
    · exact fun i hi => ⟨fun h => absurd (hp.symm.trans h) (by decide), fun _ => (g.seens i hi).2.1 (.inr hp), fun h => absurd h ph.2⟩
  split
  · next h =>
    generalize later s.now 1000000 = rest
    exact g.runs z hp h rest never
  · next h1 h2 =>
    have : number (s.step + 1) = number s.step + 1 := by have := number_is (s.step + 1); omega
    exact g.sends z (by omega) (.inr ⟨hp, rfl⟩) ⟨this, by omega, by omega⟩ (fun _ => g.most.talk.formatted (.inl ⟨hp, by omega⟩)) s.found

theorem mostOf_le (w : Nat) : mostOf w ≤ 2 ^ 20 := by
  unfold mostOf
  split
  · exact Nat.le_refl _
  · next h =>
    have : 2 ^ bits w 8 8 ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **What the driver looked at in the talk.** `t` is the trace before. -/
theorem Good.talks (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = asking) (ws : List Nat) :
    Goes c s (.load (c.look s).1 ws (c.look s).2.2 :: t) time loans (talked c s ws) := by
  have ph : s.phase ≠ halting ∧ s.phase ≠ filling := by rw [hp]; decide
  have pl := Nvme.places c
  have d := z.depth
  have st := g.most.talk.steps hp
  have m' := g.most.told z (.inr ⟨(c.look s).1, ws, (c.look s).2.2, rfl⟩)
  have failed := m'.fails z ph
  -- An answer of the right shape does not touch the answers.
  have go : (c.look s).1 + 4 * ws.length ≤ c.done ∨ c.done + 16 * c.depth ≤ (c.look s).1 →
      Good c s (.load (c.look s).1 ws (c.look s).2.2 :: t) time loans := fun h => ⟨m', g.seens.loads h⟩
  have lk : c.look s = if s.step = 1 then (c.about + 76, 1, 0) else if s.step = 3 then (c.space, 8, 0)
      else if s.step = 4 then (c.space + 128 + 4 * (s.found % 16), 1, 0) else (c.adminDone + 16 * number s.step, 4, 3) := rfl
  unfold talked
  split
  · next h =>
    split
    · next w =>
      have g' := go (.inr (by rw [lk, ite_eq_left h]; simp only; omega))
      have g'' : Good c { s with most := mostOf w } _ time loans :=
        g'.calm ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (mostOf_le w) rfl
      exact Goes.from rfl (g''.sends z (n := 1) (step := 2) (by decide) (.inr ⟨hp, by show 1 = number s.step + 1; rw [h]; rfl⟩) (by decide)
        (fun h => absurd h (by decide)) s.found)
    · exact failed
  split
  · next h1 h =>
    split
    · next a b x1 x2 x3 x4 w x5 =>
      have e : c.look s = (c.space, 8, 0) := by rw [lk, ite_eq_right h1, ite_eq_left h]
      have g' := go (.inr (by rw [e]; simp only; omega))
      split
      · exact g'.refuses z hp 0
      · -- The number of the format is known, and the look is at that format.
        have m := g'.most
        have ph : s.phase ≠ halting ∧ s.phase ≠ running := by rw [hp]; decide
        have sm := m.small
        refine goes_same (s' := { s with step := 4, blocks := _, found := _ }) ⟨m.starts ph ph.1 .rfl ⟨rfl, rfl, rfl⟩ rfl
          ⟨sm.head, sm.turn, sm.tail⟩ sm.most ⟨m.regs.halted, fun h' v hv => ?_, m.regs.bell1⟩ m.places.careful (m.no_one ph) (fun a h' => ?_)
          m.places.away ?_, ?_⟩ rfl rfl
        · have := m.regs.bell0 h' v hv
          rw [h] at this; exact this
        · obtain ⟨i, h1, h2, h3, h4⟩ := m.places.zero a h'
          exact ⟨i, h1, h2, h3, fun h' => by have := h4 h'; rw [h] at this; exact this⟩
        · have t := m.talk
          have t1 := t.tables
          rw [ite_eq_right (by rw [hp]; decide)] at t1
          refine ⟨?_, fun h => absurd (hp.symm.trans h) (by decide), t.admin, fun _ _ => t.page hp (by omega), fun h => ?_, fun _ => ?_,
            fun _ _ => ⟨_, by rw [e]; exact .head _, rfl⟩, fun h => ?_⟩
          · show if s.phase = filling then _ else _
            rw [ite_eq_right (by rw [hp]; decide)]; exact t1
          · rcases h with ⟨-, h⟩ | h
            · exact absurd (show 6 ≤ 4 from h) (by decide)
            · exact absurd h ph.2
          · show 4 < 8; decide
          · rcases h with ⟨-, h⟩ | h
            · exact absurd (show 5 ≤ 4 from h) (by decide)
            · exact absurd h ph.2
        · exact fun i hi => ⟨fun h => absurd (hp.symm.trans h) (by decide), fun _ => (g'.seens i hi).2.1 (.inr hp), fun h => absurd h ph.2⟩
    · exact failed
  split
  · next h1 h3 h =>
    have e : c.look s = (c.space + 128 + 4 * (s.found % 16), 1, 0) := by rw [lk, ite_eq_right h1, ite_eq_right h3, ite_eq_left h]
    split
    · next w =>
      have g' := go (.inr (by rw [e]; simp only; omega))
      split
      · next hw =>
        -- The found format matters no more in the next step.
        have fm : Formatted c (.load (c.look s).1 [w] (c.look s).2.2 :: t) := by
          obtain ⟨words, h5, h6⟩ := g.most.talk.reading hp h
          refine ⟨c.space, words, w, .stays _ (g.most.talk.page hp (by omega)), .tail _ h5, ?_, hw⟩
          have : bits (words.getD 6 0) 16 4 % 16 = bits (words.getD 6 0) 16 4 := by unfold bits; omega
          rw [e, ← h6, this]; exact .head _
        exact g'.sends z (n := 2) (step := 5) (by decide) (.inr ⟨hp, by rw [h]; rfl⟩) (by decide) (fun _ => fm) _
      · exact g'.refuses z hp _
    · exact failed
  · next h1 h3 h4 =>
    split
    · next w0 w1 a b =>
      have e : c.look s = (c.adminDone + 16 * number s.step, 4, 3) := by rw [lk, ite_eq_right h1, ite_eq_right h3, ite_eq_right h4]
      have nn := number_is s.step
      have g' := go (.inl (by rw [e]; simp only [List.length_cons, List.length_nil]; omega))
      exact g'.answers z hp ⟨h1, h3, h4⟩ a b
    · exact failed

/-- **Some words of memory were read.** -/
theorem Good.loadeds (z : c.Sizes) (g : Good c s t time loans) (x : Nat) (ws : List Nat) (f : Nat) :
    Goes c s (.load x ws f :: t) time loans (loaded c s x ws f) := by
  have m' := g.most.told z (.inr ⟨x, ws, f, rfl⟩)
  unfold loaded
  split
  · next hp =>
    have ph : s.phase ≠ halting ∧ s.phase ≠ filling := by rw [hp]; decide
    split
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      split
      · next w0 w1 a b =>
        by_cases hb : bits b 16 1 = s.turn
        · by_cases ha : bits a 16 16 = 1 ∧ bits b 0 16 < c.depth ∧ s.Taken (bits b 0 16)
          · exact g.closes z hp hb ha.1 ha.2.1 ha.2.2
          · unfold completed
            simp only
            rw [ite_eq_right (fun h => h hb), ite_eq_right ha]
            exact m'.fails z ph
        · have g' := g.olds z hp (w0 := w0) (w1 := w1) (a := a) hb
          unfold completed
          simp only
          rw [ite_eq_left hb]
          split
          · exact g'.rings z hp _ 0
          · exact g'.quiets
      · exact m'.fails z ph
    · exact m'.fails z ph
  split
  · next hp =>
    split
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact g.talks z hp ws
    · exact m'.fails z (by rw [hp]; decide)
  split
  · next hp => exact m'.fails z (by rcases hp with h | h <;> rw [h] <;> decide)
  · next h1 h2 h3 => exact Good.quiets ⟨m', seens_none (fun h => h3 (.inl h)) (fun h => h3 (.inr h)) h2 h1⟩

/-- **A register was read.** -/
theorem Good.hears (z : c.Sizes) (g : Good c s t time loans) (r v : Nat) : Goes c s (.read r v :: t) time loans (heard c s r v) := by
  have g' := g.reads z r v
  unfold heard
  split
  · exact g'.quiets
  next h =>
  obtain rfl : r = status := Decidable.byContradiction h
  split
  · next hp =>
    split
    · exact g'.quiets
    · next hv =>
      generalize (if s.step = 0 then s.now else later s.now 100000) = rest
      exact g.ceases z hp hv rest
  split
  · next hp =>
    split
    · exact g'.most.fails z (by rw [hp]; decide)
    split
    · exact g'.sends z (by decide) (.inl ⟨hp, rfl⟩) (by decide) (fun h => absurd h (by decide)) s.found
    · exact g'.quiets
  split
  · next hp =>
    split
    · exact g'.most.fails z (by rw [hp]; decide)
    · exact goes_same g' rfl rfl
  · exact g'.quiets

/-! ## Time -/

theorem first_le (s : State) : ∀ n key, key < n → s.Taken key → s.first n ≤ (s.slots key).due
  | n + 1, key, h, ht => by
    unfold State.first
    by_cases e : key = n
    · subst e; rw [ite_eq_left ht]; exact Nat.min_le_right _ _
    · have := first_le s n key (by omega) ht
      split
      · exact Nat.le_trans (Nat.min_le_left _ _) this
      · exact this

/-- The clock goes on. -/
theorem Good.clock (g : Good c s t time loans) (now : Nat) : Good c { s with now := max now s.now } t (max now time) loans :=
  ⟨g.most.calm (s' := { s with now := max now s.now }) ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp only [g.most.now]) g.most.small.most g.most.small.dues,
    g.seens.calm ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Good.watches (g : Good c s t time loans) : Goes c s t time loans (watch c s) := by
  unfold watch
  generalize later s.now 1000000 = rest
  split
  · exact goes_same (g.rested rest) rfl rfl
  · exact goes_same g rfl rfl

theorem Good.passes (z : c.Sizes) (g : Good c s t time loans) : Goes c s t time loans (passed c s) := by
  unfold passed
  split
  · next hp =>
    split
    · simp only
      split
      · exact g.most.fails z (by rw [hp]; decide)
      · refine Goes.from (s' := { s with due := s.first c.depth }) rfl (Good.watches ⟨?_, ?_⟩)
        · exact g.most.calm (s' := { s with due := s.first c.depth }) ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ g.most.now g.most.small.most
            fun _ key h => first_le s _ key h.1 h.2
        · exact g.seens.calm ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact g.watches
  split
  · next hp =>
    split
    · exact g.most.fails z (by rw [hp]; decide)
    · generalize later s.now 1000 = rest
      exact goes_same (g.rested rest) rfl rfl
  split
  · next hp =>
    split
    · exact g.most.fails z (by rw [hp]; decide)
    · generalize later s.now 1000 = rest
      exact goes_same (g.rested rest) rfl rfl
  split
  · generalize later s.now 10000 = rest
    exact goes_same (g.rested rest) rfl rfl
  split
  · next hp =>
    split
    · next hs => exact g.fills z hp hs _
    · next hs =>
      have t1 := g.most.talk.tables
      rw [ite_eq_left hp] at t1
      exact g.most.halts z (by rw [hp]; decide) (fun i hi => t1.2 i (by omega)) 0
  split
  · next hp =>
    split
    · exact g.rests hp _
    · exact g.quiets
  split
  · next hp =>
    split
    · next hs => exact g.clears z hp hs _
    · next hs => exact g.enables z hp hs
  · exact g.quiets

/-- **It is later.** -/
theorem Good.ticks (z : c.Sizes) (g : Good c s t time loans) (now : Nat) : Goes c s t (max now time) loans (tick c s now) :=
  Goes.from (s' := { s with now := max now s.now }) rfl ((g.clock now).passes z)

end OdoDrive.Nvme

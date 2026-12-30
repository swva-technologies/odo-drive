-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Theorems.Draws

/-!
# The steps of the driver of an SMMU keep its facts: requests

What was built from registers and tables is tied to loans here. A loan of memory begins when a slot is taken, and is over when the SMMU has forgotten the
device (`Good.parts`), or has stopped (`Good.ceases`).
-/

namespace OdoDrive.Smmu

variable {c : Config} {s s' : State} {t t' : Trace} {e : Event} {time : Nat} {loans : Loans Job}

theorem mem_keys (c : Config) (s : State) (key : Nat) : key ∈ c.keys s s.since ↔ Open c s key := by simp [Config.keys, Open, State.Taken]

theorem nodup_keys (c : Config) (s : State) (since : Nat) : (c.keys s since).Nodup := List.nodup_range.filter _

theorem Owned.opens_ {key : Nat} (o : Owned c s key) : Open c s key := ⟨Nat.lt_succ_of_lt o.1, o.2⟩

/-- **The same requests are open,** and nothing is being cut off. -/
theorem Good.moves_ (g : Good c s t time loans) (b : Base c s' t') (m : t <:+ t') (hn : s'.now = s.now) (hb : s'.bell = 0 ∨ s'.bell = 4)
    (hs : ∀ k, Like (s.slots k) (s'.slots k) ∧ (s'.slots k).mark = (s.slots k).mark) (h1 : s'.since = s.since) (h2 : s'.serial = s.serial)
    (hp : s.phase ≠ cutting) (hp' : s'.phase ≠ cutting) (over : halting ≤ s.phase ↔ halting ≤ s'.phase)
    (ends : halting ≤ s.phase ∧ s.phase ≤ emptying → halting ≤ s'.phase ∧ s'.phase ≤ emptying) : Good c s' t' time loans := by
  have tk : ∀ k, s'.Taken k ↔ s.Taken k := fun k => by unfold State.Taken; rw [h1, (hs k).2]
  have op : ∀ k, Open c s' k ↔ Open c s k := fun k => by unfold Open; rw [tk]
  refine ⟨hn.trans g.now, b, hb, by rw [h1, h2]; exact g.young, fun k => by rw [(hs k).2, h2]; exact g.marks k, fun x => ?_, fun x => absurd x hp',
    fun k o => ?_, fun k o => g.shut k fun x => o ((op k).mpr x)⟩
  · rcases g.last ((tk _).mp x) with h | h
    · exact absurd h.1 hp
    · exact .inr (ends h)
  · obtain ⟨y, y1, y2, y3⟩ := g.open_ k ((op k).mp o)
    refine ⟨y, y1, by rw [y2]; exact decide_eq_decide.mpr over, by rw [(hs k).2]; exact y3.ticket, y3.before.trans m, ?_⟩
    have r := y3.request
    obtain ⟨m', l', q⟩ := (hs k).1
    rw [q]
    split at r
    · next h => rw [ite_eq_left h]; exact r
    · next h => rw [ite_eq_right h]; exact ⟨r.1, fun x => absurd x hp'⟩

/-- The same while the SMMU does not have to stop. -/
theorem Good.moves (g : Good c s t time loans) (b : Base c s' t') (m : t <:+ t') (hn : s'.now = s.now) (hb : s'.bell = 0 ∨ s'.bell = 4)
    (hs : ∀ k, Like (s.slots k) (s'.slots k) ∧ (s'.slots k).mark = (s.slots k).mark) (h1 : s'.since = s.since) (h2 : s'.serial = s.serial)
    (hp : s.phase < halting ∧ s.phase ≠ cutting) (hp' : s'.phase < halting ∧ s'.phase ≠ cutting) : Good c s' t' time loans :=
  g.moves_ b m hn hb hs h1 h2 hp.2 hp'.2 ⟨fun x => absurd x (Nat.not_le.mpr hp.1), fun x => absurd x (Nat.not_le.mpr hp'.1)⟩
    fun x => absurd x.1 (Nat.not_le.mpr hp.1)

theorem like_same (s : State) (k : Nat) : Like (s.slots k) (s.slots k) ∧ (s.slots k).mark = (s.slots k).mark := ⟨.rfl_ _, rfl⟩

/-- Nothing about the tables has changed. -/
theorem Mapped.same (m : Mapped c s t) (h : Same c s s') : Mapped c s' t := by
  refine ⟨fun k l => ?_, fun k l => ?_, fun k l => ?_, fun n h1 h2 => m.blank n h1 fun k l e => ?_⟩
  · have l := (h k).1.mp l; obtain ⟨_, _, q⟩ := (h k).2 l; rw [q]; exact m.entry k l
  · have l := (h k).1.mp l; obtain ⟨_, _, q⟩ := (h k).2 l; rw [q]; exact m.first k l
  · have l := (h k).1.mp l; obtain ⟨_, _, q⟩ := (h k).2 l; rw [q]; exact m.tables k l
  · have r := h2 k ((h k).1.mpr l); obtain ⟨_, _, q⟩ := (h k).2 l; rw [q] at r; exact r e

theorem Same.entries (h : Same c s s') (hl : ∀ k, Linked c s k → (s'.slots k).link = 2 → (s.slots k).link = 2)
    (w : ∀ key, Linked c s key → (s.slots key).link = 2 → t.Wrote (c.entry (s.slots key).stream) valid) :
    ∀ key, Linked c s' key → (s'.slots key).link = 2 → t.Wrote (c.entry (s'.slots key).stream) valid := fun k l h2 => by
  have l := (h k).1.mp l
  have := w k l (hl k l h2)
  obtain ⟨_, _, q⟩ := (h k).2 l; rw [q]; exact this

/-- A state without an event. -/
theorem Base.turns (b : Base c s t) (h : ∀ key, Linked c s key → Linked c s' key ∧ Like (s.slots key) (s'.slots key)) (g : Stage c s' t) (sl : Slots c s') :
    Base c s' t := ⟨b.kept, b.careful, fun p f => (b.where_ p f).mono h, g, sl⟩

theorem Same.both (h : Same c s s') (key : Nat) (l : Linked c s key) : Linked c s' key ∧ Like (s.slots key) (s'.slots key) := ⟨(h key).1.mpr l, (h key).2 l⟩

/-! ## Starting -/

/-- The table of streams is filled further, and then the queue. -/
theorem Good.fills (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = filling) (now rest due : Nat) (hn : now = time) :
    (s.step < 2 ^ c.depth → Goes c s t time loans ({ s with step := s.step + 1, now, rest, due }, [.store (c.entry s.step) zeros 0], [])) ∧
    (s.step = 2 ^ c.depth → Goes c s t time loans ({ s with step := s.step + 1, now, rest, due }, [.store c.orders flush 0], [])) := by
  have f := g.base.stage.fill hp
  have pl := z.places z.devices.1
  have ba := z.base
  have al := z.aligned
  have op := orders_page z
  have no : s.phase < halting ∧ s.phase ≠ cutting := by rw [hp]; decide
  constructor
  · intro hs
    refine goes_acts (g.moves (g.base.fills z hp (a := c.entry s.step) ⟨?_, rfl, by decide, ?_, ?_⟩ now rest due
      ⟨by omega, zeroed_more f.2.1, fun h => by omega⟩) (List.suffix_cons _ _) (hn.trans g.now.symm) g.bell (like_same s) rfl rfl no no) rfl
    all_goals unfold Config.entry; omega
  · intro hs
    refine goes_acts (g.moves (g.base.fills z hp (a := c.orders) ⟨by omega, rfl, by decide, by omega, by omega⟩ now rest due
      ⟨by omega, fun i h1 h2 k hk => ?_, fun _ => orders_written t⟩) (List.suffix_cons _ _) (hn.trans g.now.symm) g.bell (like_same s) rfl rfl no no) rfl
    refine (misses_wrote ?_).mpr (f.2.1 i (by omega) h2 k hk)
    intro a ws l he
    cases he; unfold Config.entry; omega

theorem Good.begins (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = filling) (hs : ¬ s.step < 2 ^ c.depth) (hs' : s.step ≠ 2 ^ c.depth) :
    Goes c s t time loans (begin_ c s) := by
  have no : s.phase < halting ∧ s.phase ≠ cutting := by rw [hp]; decide
  exact goes_acts (g.moves (g.base.begins z hp hs hs' s.now (later s.now 10) (later s.now c.limit)) (List.suffix_append _ _) rfl (.inl rfl) (like_same s) rfl rfl no
    (show starting < halting ∧ starting ≠ cutting by decide)) rfl

theorem other_bell (hb : s.bell = 0 ∨ s.bell = 4) : 4 - s.bell = 0 ∨ 4 - s.bell = 4 := by omega

/-- The first flush. -/
theorem Good.clears (z : c.Sizes) (g : Good c s t time loans) (se : Settled t) (hp : s.phase = starting) : Goes c s t time loans (flushed c s clearing [] []) := by
  have no : s.phase < halting ∧ s.phase ≠ cutting := by rw [hp]; decide
  exact goes_acts (g.moves (g.base.rings z g.bell (g.base.stage.idle (.inl hp)) se s.now (later s.now 10) (later s.now c.limit) (.inl ⟨hp, rfl⟩) nofun nofun nofun)
    (List.suffix_cons _ _) rfl (other_bell g.bell) (like_same s) rfl rfl no (show clearing < halting ∧ clearing ≠ cutting by decide)) rfl

theorem Good.enables (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = clearing) (rest due : Nat) :
    Goes c s (.read ordersDone s.bell :: t) time loans ({ s with phase := enabling, rest, due }, [.write control (c.queue + 1)], []) := by
  have no : s.phase < halting ∧ s.phase ≠ cutting := by rw [hp]; decide
  exact goes_acts (g.moves (g.base.enables z hp s.now rest due) ((List.suffix_cons _ _).trans (List.suffix_cons _ _)) rfl g.bell (like_same s) rfl rfl no
    (show enabling < halting ∧ enabling ≠ cutting by decide)) rfl

/-- Requests can be made. -/
theorem Good.runs (g : Good c s t time loans) (se : Settled t) (hp : s.phase = enabling) (rest due : Nat) :
    Goes c s t time loans ({ s with phase := running, rest, due }, [], []) := by
  have no : s.phase < halting ∧ s.phase ≠ cutting := by rw [hp]; decide
  have st := g.base.stage
  obtain ⟨l1, l2, l3⟩ := st.live (by unfold Live; rw [hp]; decide)
  have same : Same c s { s with phase := running, rest, due } := .of_eq rfl rfl
  exact goes_acts (g.moves (g.base.turns same.both (stage_running (st.aimed (by rw [hp]; decide)) ⟨st.past, se⟩ st.sure (st.idle (.inr (.inl hp))) l1 (l2.same same) l3 rfl)
    ⟨g.base.slots.placed, g.base.slots.clear⟩) (List.suffix_refl _) rfl g.bell (like_same s) rfl rfl no (show running < halting ∧ running ≠ cutting by decide)) rfl

/-! ## Memory for a device -/

theorem free_is (s : State) : ∀ (n found : Nat), s.free n found = found ∨ s.free n found < n ∧ ¬ s.Taken (s.free n found)
  | 0, _ => .inl rfl
  | n + 1, found => by
    show s.free n _ = _ ∨ s.free n _ < _ ∧ ¬ s.Taken (s.free n _)
    split
    · next h => exact (free_is s n found).imp id fun ⟨a, b⟩ => ⟨by omega, b⟩
    · next h =>
      rcases free_is s n n with e | ⟨a, b⟩
      · rw [e]; exact .inr ⟨by omega, h⟩
      · exact .inr ⟨by omega, b⟩

theorem find_is (s : State) (stream : Nat) : ∀ (n found : Nat), s.find stream n found = found ∨
    s.find stream n found < n ∧ s.Taken (s.find stream n found) ∧ (s.slots (s.find stream n found)).stream = stream
  | 0, _ => .inl rfl
  | n + 1, found => by
    show s.find stream n _ = _ ∨ s.find stream n _ < _ ∧ s.Taken (s.find stream n _) ∧ (s.slots (s.find stream n _)).stream = _
    split
    · next h =>
      rcases find_is s stream n n with e | ⟨a, b⟩
      · rw [e]; exact .inr ⟨by omega, h⟩
      · exact .inr ⟨by omega, b⟩
    · next h => exact (find_is s stream n found).imp id fun ⟨a, b⟩ => ⟨by omega, b⟩

theorem not_meets {a la b lb : Nat} (h : ¬ Meets a la b lb) : Span.Apart ⟨a, la⟩ ⟨b, lb⟩ := by
  unfold Meets at h; unfold Span.Apart; simp only
  split at h <;> omega

theorem apart_symm {a b : Span} (h : a.Apart b) : b.Apart a := by unfold Span.Apart at *; omega

/-- **Memory is lent to a device.** -/
theorem Good.lends (z : c.Sizes) (g : Good c s t time loans) (stream : Nat) (rings data : Span) : Goes c s t time loans (lend c s stream rings data) := by
  unfold lend
  dsimp only
  split
  case isFalse => exact fun n hn => ⟨n, loans, .refuses _ .nil, hn, g⟩
  next h =>
  obtain ⟨hp, hm, hs, ⟨r1, r2, r3, r4, r5, r6⟩, ⟨d1, d2, d3, d4, d5, d6⟩, hrd, hk, hc⟩ := h
  have fr : ¬ s.Taken (s.free c.devices c.devices) := by
    rcases free_is s c.devices c.devices with e | e
    · omega
    · exact e.2
  generalize s.free c.devices c.devices = key at *
  have zd := z.data
  have top := zd.2.1
  intro n hn
  have no : ¬ Open c s key := fun o => fr o.2
  have no' : ¬ Owned c s key := fun o => fr o.2
  have rd := not_meets hrd
  have cl : ∀ k, Owned c s k → (s.slots k).stream ≠ stream ∧ Span.Apart ⟨(s.slots k).start, (s.slots k).length⟩ rings ∧
      Span.Apart ⟨(s.slots k).data, (s.slots k).size⟩ rings ∧ Span.Apart ⟨(s.slots k).start, (s.slots k).length⟩ data ∧
      Span.Apart ⟨(s.slots k).data, (s.slots k).size⟩ data := fun k o => by
    have := hc k o.1 o.2
    unfold Slot.Clashes at this
    simp only [not_or] at this
    exact ⟨this.1, not_meets this.2.1, not_meets this.2.2.1, not_meets this.2.2.2.1, not_meets this.2.2.2.2⟩
  have only : ∀ k, Open c s k → Owned c s k := fun k o => by
    refine ⟨?_, o.2⟩
    have := o.1
    by_cases x : k = c.devices
    · subst x
      rcases g.last o.2 with x | x
      · rw [hp] at x; exact absurd x.1 (by decide)
      · rw [hp] at x; exact absurd x (by decide)
    · omega
  have within : ∀ b : Span, c.data.start ≤ b.start → b.length ≤ c.data.length → b.start - c.data.start ≤ c.data.length - b.length →
      ∃ b' ∈ c.memory.grant.buffers, b.Within b' := fun b h1 h2 h3 => ⟨c.data, by rw [zd.1]; exact .head _, .inr ⟨h1, by omega⟩⟩
  have bk : (decide (halting ≤ s.phase)) = false := by rw [hp]; decide
  let x : Slot := ⟨s.serial + 1, stream, 0, rings.start, rings.length, data.start, data.length⟩
  let s1 : State := { s.put key x with phase := drawing, step := 0, rest := s.now, due := never, key, serial := s.serial + 1 }
  have sf : s1.slots key = x := by simp [s1, State.put]
  have ot : ∀ {k}, k ≠ key → s1.slots k = s.slots k := fun h => by simp [s1, State.put, h]
  have y0 := g.young.1
  have tkk : s1.Taken key := by show s.since < (s1.slots key).mark; rw [sf]; show s.since < s.serial + 1; omega
  have tk : ∀ {k}, k ≠ key → (s1.Taken k ↔ s.Taken k) := fun h => by unfold State.Taken; rw [ot h]; exact .rfl
  have lk : ∀ k, Linked c s1 k ↔ Linked c s k := fun k => by
    by_cases e : k = key
    · subst e; exact ⟨fun l => absurd (show (s1.slots k).link = 0 by rw [sf]) l.2, fun l => absurd l.1 no'⟩
    · unfold Linked; rw [tk e, ot e]
  have same : Same c s s1 := fun k => ⟨lk k, fun l => by
    have e : k ≠ key := fun e => no' (e ▸ l.1)
    rw [ot e]; exact .rfl_ _⟩
  have st := g.base.stage
  obtain ⟨live, ao, i⟩ := st.busy (.inl hp)
  obtain ⟨l1, l2, l3⟩ := st.live live
  have placed : x.Placed c := ⟨⟨⟨r1, r2, r3, by show rings.start + rings.length ≤ _; omega⟩, d1, d2, d3, by show data.start + data.length ≤ _; omega⟩, hs,
    ⟨⟨r4, by show rings.start + rings.length ≤ _; omega⟩, d4, by show data.start + data.length ≤ _; omega⟩, by
      show rings.start + rings.length ≤ data.start ∨ data.start + data.length ≤ rings.start
      unfold Span.Apart at rd; simp only at rd; omega⟩
  have sl : Slots c s1 := by
    constructor
    · intro k o
      by_cases e : k = key
      · subst e; rw [sf]; exact placed
      · rw [ot e]; exact g.base.slots.placed k ⟨o.1, (tk e).mp o.2⟩
    · intro i j hi hj ne
      by_cases ei : i = key
      · subst ei
        have ej := Ne.symm ne
        obtain ⟨c1, c2, c3, c4, c5⟩ := cl j ⟨hj.1, (tk ej).mp hj.2⟩
        rw [sf, ot ej]
        exact ⟨Ne.symm c1, (apart_symm c2), (apart_symm c3), (apart_symm c4), (apart_symm c5)⟩
      · by_cases ej : j = key
        · subst ej
          obtain ⟨c1, c2, c3, c4, c5⟩ := cl i ⟨hi.1, (tk ei).mp hi.2⟩
          rw [sf, ot ei]
          exact ⟨c1, c2, c4, c3, c5⟩
        · rw [ot ei, ot ej]; exact g.base.slots.clear i j ⟨hi.1, (tk ei).mp hi.2⟩ ⟨hj.1, (tk ej).mp hj.2⟩ ne
  refine ⟨s.serial + 1, loans.set key (some ⟨s.serial, .lend stream rings data, t, time, false⟩), ?_, Nat.le_refl _, ?_⟩
  · refine .takes key s.serial _ (g.shut key no) hn ?_ ?_ ?_ .nil
    · intro b hb
      simp only [Job.buffers, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact within _ r4 r5 r6
      · exact within _ d4 d5 d6
    · exact List.pairwise_pair.mpr rd
    · intro j y hy b hb b' hb'
      have o : Open c s j := Classical.byContradiction fun x => by rw [g.shut j x] at hy; cases hy
      obtain ⟨y', y1, -, y3⟩ := g.open_ j o
      rw [hy] at y1; cases y1
      have ow := only j o
      have rq := y3.request
      rw [ite_eq_left ow.1] at rq
      rw [show (driver.buffers y.request) = Job.buffers y.request from rfl, rq] at hb'
      obtain ⟨-, c2, c3, c4, c5⟩ := cl j ow
      simp only [Job.buffers, List.mem_cons, List.not_mem_nil, or_false] at hb hb'
      rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact (apart_symm c2)
      · exact (apart_symm c3)
      · exact (apart_symm c4)
      · exact (apart_symm c5)
  · have b1 : Base c s1 t := g.base.turns same.both (stage_drawing ao (st.still (by rw [hp]; decide)) st.sure i l1 (l2.same same) (same.entries (fun k l h => by
        have e : k ≠ key := fun e => no' (e ▸ l.1)
        rwa [ot e] at h) l3) rfl ⟨⟨hk, tkk⟩, by show (s1.slots key).link = 0; rw [sf], Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) sl
    have ne : key ≠ c.devices := by omega
    exact {
      now := g.now, base := b1, bell := g.bell, young := ⟨Nat.le_succ_of_le g.young.1, hm⟩
      marks := fun k => by
        show (s1.slots k).mark ≤ s.serial + 1
        by_cases e : k = key
        · subst e; rw [sf]; exact Nat.le_refl _
        · rw [ot e]; exact Nat.le_succ_of_le (g.marks k)
      last := fun h => by
        have := only c.devices ⟨Nat.lt_succ_self _, (tk (Ne.symm ne)).mp h⟩
        exact absurd this.1 (Nat.lt_irrefl _)
      part := nofun
      open_ := fun k o => by
        by_cases e : k = key
        · subst e
          refine ⟨_, Loans.set_self .., rfl, ?_, List.suffix_refl _, ?_⟩
          · show (s1.slots k).mark = _; rw [sf]
          · rw [ite_eq_left hk]
            show Job.lend stream rings data = Job.lend (s1.slots k).stream ⟨(s1.slots k).start, (s1.slots k).length⟩ ⟨(s1.slots k).data, (s1.slots k).size⟩
            rw [sf]
        · obtain ⟨y, y1, y2, y3, y4, y5⟩ := g.open_ k ⟨o.1, (tk e).mp o.2⟩
          have ow := only k ⟨o.1, (tk e).mp o.2⟩
          refine ⟨y, by rw [Loans.set_other _ _ e]; exact y1, y2.trans bk, by show (s1.slots k).mark = _; rw [ot e]; exact y3, y4, ?_⟩
          rw [ite_eq_left ow.1] at y5 ⊢
          show _ = Job.lend (s1.slots k).stream ⟨(s1.slots k).start, (s1.slots k).length⟩ ⟨(s1.slots k).data, (s1.slots k).size⟩
          rw [ot e]; exact y5
      shut := fun k o => by
        by_cases e : k = key
        · subst e; exact absurd ⟨Nat.lt_succ_of_lt hk, tkk⟩ o
        · rw [Loans.set_other _ _ e]; exact g.shut k fun x => o ⟨x.1, (tk e).mpr x.2⟩ }

/-- Its tables are drawn. -/
theorem Good.draws (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = drawing) (hs : s.step < c.pieces) (rest due : Nat) :
    Goes c s t time loans ({ s with step := s.step + 1, rest, due }, [c.piece s.key (s.slots s.key) s.step], []) := by
  have no : s.phase < halting ∧ s.phase ≠ cutting := by rw [hp]; decide
  exact goes_acts (g.moves (g.base.draws z hp hs s.now rest due) (List.suffix_append _ _) rfl g.bell (like_same s) rfl rfl no no) rfl

/-- Then its entry. -/
theorem Good.settles (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = drawing) (hs : ¬ s.step < c.pieces) :
    Goes c s t time loans (flushed c s settling [.store (c.entry (s.slots s.key).stream) (c.words s.key void) 0] []) := by
  have no : s.phase < halting ∧ s.phase ≠ cutting := by rw [hp]; decide
  exact goes_acts (g.moves (g.base.settles z g.bell hp hs s.now (later s.now 10) (later s.now c.limit)) ((List.suffix_cons _ _).trans (List.suffix_cons _ _)) rfl
    (other_bell g.bell) (like_same s) rfl rfl no (show settling < halting ∧ settling ≠ cutting by decide)) rfl

theorem Good.opens (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = settling) :
    Goes c s (.read ordersDone s.bell :: t) time loans (flushed c (s.relink s.key 1) opening [.store (c.entry (s.slots s.key).stream) [valid] 0] []) := by
  have no : s.phase < halting ∧ s.phase ≠ cutting := by rw [hp]; decide
  exact goes_acts (g.moves (g.base.opens z g.bell hp s.now (later s.now 10) (later s.now c.limit))
    (((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)) rfl (other_bell g.bell) (relinked_slots s s.key 1) rfl rfl no
    (show opening < halting ∧ opening ≠ cutting by decide)) rfl

/-- The device has its memory. -/
theorem Good.opened (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = opening) (rest due : Nat) :
    Goes c s (.read ordersDone s.bell :: t) time loans ({ s.relink s.key 2 with phase := running, rest, due }, [], []) := by
  have no : s.phase < halting ∧ s.phase ≠ cutting := by rw [hp]; decide
  have i := (g.base.stage.ordered (.inr (.inr (.inl hp)))).idle
  have b := g.base.told z (e := .read ordersDone s.bell) trivial
  have st := b.stage
  obtain ⟨l1, l2, l3⟩ := st.live (by unfold Live; rw [hp]; decide)
  obtain ⟨d1, d2, d3⟩ := st.open_ hp
  let s1 : State := { s.relink s.key 2 with phase := running, rest, due }
  have sf : s1.slots s.key = { s.slots s.key with link := 2 } := relinked_self ..
  have ot : ∀ {k}, k ≠ s.key → s1.slots k = s.slots k := fun h => relinked_other h
  have lself : Linked c s s.key := ⟨d1, by rw [d2]; decide⟩
  have same : Same c s s1 := fun k => by
    refine ⟨?_, fun _ => (relinked_slots s s.key 2 k).1⟩
    by_cases x : k = s.key
    · subst x; exact ⟨fun _ => lself, fun _ => ⟨relinked_owned.mpr d1, by rw [sf]; exact Nat.succ_ne_zero 1⟩⟩
    · exact ⟨fun l => ⟨relinked_owned.mp l.1, by have := l.2; rwa [ot x] at this⟩, fun l => ⟨relinked_owned.mpr l.1, by rw [ot x]; exact l.2⟩⟩
  refine goes_acts (g.moves (b.turns (s' := s1) same.both (stage_running (st.aimed (by rw [hp]; decide)) (st.still (by rw [hp]; decide)) st.sure i l1 (l2.same same) ?_ rfl)
    (b.slots.like fun k o => ⟨relinked_owned.mp o, (relinked_slots s s.key 2 k).1⟩)) (List.suffix_cons _ _) rfl g.bell (relinked_slots s s.key 2) rfl rfl no
    (show running < halting ∧ running ≠ cutting by decide)) rfl
  intro k l h2
  by_cases x : k = s.key
  · subst x; rw [sf]; exact d3
  · rw [ot x] at h2 ⊢; exact l3 k ((same k).1.mp l) h2

/-! ## A device is cut off -/

theorem at_paths {chip : Chip} {p : (paths chip).Place} (h : (paths chip).At t p) : (hardware chip).At t p := by
  induction h with
  | begins b => exact .begins b
  | moves _ m => exact m.elim
  | stays e _ l ih => exact .stays e ih l

/-- **A device is to be cut off.** -/
theorem Good.cuts (z : c.Sizes) (g : Good c s t time loans) (stream : Nat) : Goes c s t time loans (cut c s stream) := by
  unfold cut
  dsimp only
  split
  case isFalse => exact fun n hn => ⟨n, loans, .refuses _ .nil, hn, g⟩
  next h =>
  obtain ⟨hp, hm, -, hk, hl⟩ := h
  have fi : s.Taken (s.find stream c.devices c.devices) ∧ (s.slots (s.find stream c.devices c.devices)).stream = stream := by
    rcases find_is s stream c.devices c.devices with e | e
    · omega
    · exact e.2
  generalize s.find stream c.devices c.devices = key at *
  obtain ⟨tk, rfl⟩ := fi
  intro n hn
  have bk : (decide (halting ≤ s.phase)) = false := by rw [hp]; decide
  have nD : ¬ s.Taken c.devices := fun h => by
    rcases g.last h with x | x
    · rw [hp] at x; exact absurd x.1 (by decide)
    · rw [hp] at x; exact absurd x (by decide)
  let s0 : State := { s.put c.devices { Slot.empty with mark := s.serial + 1, stream := (s.slots key).stream } with serial := s.serial + 1 }
  have sD : s0.slots c.devices = { Slot.empty with mark := s.serial + 1, stream := (s.slots key).stream } := by simp [s0, State.put]
  have o0 : ∀ {k}, k ≠ c.devices → s0.slots k = s.slots k := fun h => by simp [s0, State.put, h]
  have y0 := g.young.1
  have tD : s0.Taken c.devices := by show s.since < (s0.slots c.devices).mark; rw [sD]; show s.since < s.serial + 1; omega
  have t0 : ∀ {k}, k ≠ c.devices → (s0.Taken k ↔ s.Taken k) := fun h => by unfold State.Taken; rw [o0 h]; exact .rfl
  have ow : ∀ k, Owned c s0 k ↔ Owned c s k := fun k => ⟨fun h => ⟨h.1, (t0 (Nat.ne_of_lt h.1)).mp h.2⟩, fun h => ⟨h.1, (t0 (Nat.ne_of_lt h.1)).mpr h.2⟩⟩
  have same : Same c s s0 := fun k => by
    refine ⟨⟨fun l => ⟨(ow k).mp l.1, by have := l.2; rwa [o0 (Nat.ne_of_lt l.1.1)] at this⟩,
      fun l => ⟨(ow k).mpr l.1, by rw [o0 (Nat.ne_of_lt l.1.1)]; exact l.2⟩⟩, fun l => by rw [o0 (Nat.ne_of_lt l.1.1)]; exact .rfl_ _⟩
  have st := g.base.stage
  obtain ⟨live, ao, i⟩ := st.busy (.inl hp)
  obtain ⟨l1, l2, l3⟩ := st.live live
  have b0 : Base c s0 t := g.base.turns same.both (stage_running ao (st.still (by rw [hp]; decide)) st.sure i l1 (l2.same same) (same.entries (fun k l h => by rwa [o0 (Nat.ne_of_lt l.1.1)] at h) l3) hp)
    (g.base.slots.like fun k o => ⟨(ow k).mp o, by rw [o0 (Nat.ne_of_lt o.1)]; exact .rfl_ _⟩)
  have kD : key ≠ c.devices := Nat.ne_of_lt hk
  have b1 := b0.cuts z (key := key) g.bell hp ((ow key).mpr ⟨hk, tk⟩) s.now (later s.now 10) (later s.now c.limit) (by rw [o0 kD, hl]; decide)
  rw [o0 kD] at b1
  refine ⟨s.serial + 1, loans.set c.devices (some ⟨s.serial, .cut (s.slots key).stream, t, time, false⟩), ?_, Nat.le_refl _, ?_⟩
  · exact .takes c.devices s.serial _ (g.shut _ fun o => nD o.2) hn nofun .nil (fun _ _ _ b hb => absurd hb List.not_mem_nil) .nil
  · let s1 : State := { s0.relink key 1 with phase := cutting, bell := 4 - s.bell, rest := later s.now 10, due := later s.now c.limit, key }
    have b1 : Base c s1 (.write ordersEnd (4 - s.bell) :: .store (c.entry (s.slots key).stream) [void] 0 :: t) := b1
    have r := relinked_slots s0 key 1
    have t1 : ∀ k, s1.Taken k ↔ s0.Taken k := fun k => by show s.since < ((s0.relink key 1).slots k).mark ↔ _; rw [(r k).2]; exact .rfl
    show Good c s1 (.write ordersEnd (4 - s.bell) :: .store (c.entry (s.slots key).stream) [void] 0 :: t) _ _
    exact {
      now := g.now, base := b1, bell := other_bell g.bell, young := ⟨Nat.le_succ_of_le g.young.1, hm⟩
      marks := fun k => by
        show ((s0.relink key 1).slots k).mark ≤ s.serial + 1
        rw [(r k).2]
        by_cases e : k = c.devices
        · subst e; rw [sD]; exact Nat.le_refl _
        · rw [o0 e]; exact Nat.le_succ_of_le (g.marks k)
      last := fun _ => .inl ⟨rfl, by
        show ((s0.relink key 1).slots c.devices).stream = ((s0.relink key 1).slots key).stream
        rw [relinked_other (Ne.symm kD), relinked_self, sD, o0 kD]⟩
      part := fun _ => (t1 _).mpr tD
      open_ := fun k o => by
        by_cases e : k = c.devices
        · subst e
          refine ⟨_, Loans.set_self .., rfl, ?_, (List.suffix_cons _ _).trans (List.suffix_cons _ _), ?_⟩
          · show ((s0.relink key 1).slots c.devices).mark = _; rw [(r _).2, sD]
          · rw [ite_eq_right (Nat.lt_irrefl _)]
            refine ⟨?_, fun _ => ?_⟩
            · show _ = Job.cut ((s0.relink key 1).slots c.devices).stream
              rw [relinked_other (Ne.symm kD), sD]
            · show later s.now c.limit ≤ time + c.limit
              rw [← g.now]; exact Nat.min_le_left _ _
        · obtain ⟨y, y1, y2, y3, y4, y5⟩ := g.open_ k ⟨o.1, (t0 e).mp ((t1 k).mp o.2)⟩
          have kl : k < c.devices := by have := o.1; omega
          refine ⟨y, by rw [Loans.set_other _ _ e]; exact y1, y2.trans bk, ?_, y4.trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _)), ?_⟩
          · show ((s0.relink key 1).slots k).mark = _; rw [(r k).2, o0 e]; exact y3
          · rw [ite_eq_left kl] at y5 ⊢
            show _ = Job.lend ((s0.relink key 1).slots k).stream ⟨((s0.relink key 1).slots k).start, ((s0.relink key 1).slots k).length⟩
              ⟨((s0.relink key 1).slots k).data, ((s0.relink key 1).slots k).size⟩
            obtain ⟨m', l', q⟩ := (r k).1
            rw [q, o0 e]; exact y5
      shut := fun k o => by
        by_cases e : k = c.devices
        · subst e; exact absurd ⟨Nat.lt_succ_self _, (t1 _).mpr tD⟩ o
        · rw [Loans.set_other _ _ e]; exact g.shut k fun x => o ⟨x.1, (t1 k).mpr ((t0 e).mpr x.2)⟩ }

/-- Where the SMMU still is shares nothing with a range of a device that is gone. -/
theorem gone_apart (z : c.Sizes) (b : Base c s t) {u : Span} (hu : c.data.start ≤ u.start ∧ u.start + u.length ≤ c.data.start + c.data.length)
    (ho : ∀ k, Linked c s k → Span.Apart ⟨(s.slots k).start, (s.slots k).length⟩ u ∧ Span.Apart ⟨(s.slots k).data, (s.slots k).size⟩ u) :
    ∀ p, (paths c.chip).At t p → (Named p).Apart u ∧ ¬ (Named p).Past c.chip.reach := by
  intro p f
  have o := b.where_ p (at_paths f)
  have fi := o.fine z fun k l => b.slots.placed k l.1
  refine ⟨?_, fi.not_past z⟩
  rcases fi.named z with n | ⟨-, stream, first, base, size, write, rfl⟩
  · have r := z.room
    have d := z.data.2.2
    unfold Span.Apart at *
    have e : c.memory.grant.rings.start = c.table := rfl
    omega
  · obtain ⟨k, l, -, -, cv⟩ := o
    obtain ⟨h1, h2⟩ := ho k l
    unfold Slot.Covers at cv
    unfold Span.Apart at *
    simp only [Named] at *
    omega

/-- **A device was cut off,** and its memory comes back: the SMMU has forgotten it. -/
theorem Good.parts (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = cutting) (rest due : Nat) :
    Goes c s (.read ordersDone s.bell :: t) time loans
      ({ (s.put s.key { s.slots s.key with mark := 0 }).put c.devices { s.slots c.devices with mark := 0 } with phase := running, rest, due }, [],
        [.finished ((s.slots s.key).mark - 1) (some 0), .returned ((s.slots s.key).mark - 1), .finished ((s.slots c.devices).mark - 1) (some 0),
          .returned ((s.slots c.devices).mark - 1)]) := by
  intro n hn
  have g0 := g.base.stage
  have fl : Flushes (.read ordersDone s.bell) t := (g0.ordered (by omega)).flushes
  have i := (g0.ordered (by omega)).idle
  have b := g.base.told z (e := .read ordersDone s.bell) trivial
  have st := b.stage
  obtain ⟨l1, l2, l3⟩ := st.live (by unfold Live; rw [hp]; decide)
  obtain ⟨d1, d2, d3⟩ := st.cut hp
  have kD : s.key ≠ c.devices := Nat.ne_of_lt d1.1
  have bk : (decide (halting ≤ s.phase)) = false := by rw [hp]; decide
  let s1 : State := { (s.put s.key { s.slots s.key with mark := 0 }).put c.devices { s.slots c.devices with mark := 0 } with phase := running, rest, due }
  have sD : s1.slots c.devices = { s.slots c.devices with mark := 0 } := by simp [s1, State.put]
  have sK : s1.slots s.key = { s.slots s.key with mark := 0 } := by simp [s1, State.put, kD]
  have ot : ∀ {k}, k ≠ s.key → k ≠ c.devices → s1.slots k = s.slots k := fun h h' => by simp [s1, State.put, h, h']
  have nD : ¬ s1.Taken c.devices := by show ¬ s.since < (s1.slots c.devices).mark; rw [sD]; exact Nat.not_lt_zero _
  have nK : ¬ s1.Taken s.key := by show ¬ s.since < (s1.slots s.key).mark; rw [sK]; exact Nat.not_lt_zero _
  have tk : ∀ {k}, k ≠ s.key → k ≠ c.devices → (s1.Taken k ↔ s.Taken k) := fun h h' => by unfold State.Taken; rw [ot h h']; exact .rfl
  have lself : Linked c s s.key := ⟨d1, by rw [d2]; decide⟩
  have lk : ∀ k, Linked c s1 k → k ≠ s.key ∧ Linked c s k := fun k l => by
    have e : k ≠ s.key := fun e => nK (e ▸ l.1.2)
    have e' := Nat.ne_of_lt l.1.1
    exact ⟨e, ⟨l.1.1, (tk e e').mp l.1.2⟩, by have := l.2; rwa [ot e e'] at this⟩
  have kl : ∀ k, k ≠ s.key → Linked c s k → Linked c s1 k := fun k e l =>
    have e' := Nat.ne_of_lt l.1.1
    ⟨⟨l.1.1, (tk e e').mpr l.1.2⟩, by rw [ot e e']; exact l.2⟩
  have sl : Slots c s1 := b.slots.like fun k o => by
    have e : k ≠ s.key := fun e => nK (e ▸ o.2)
    have e' := Nat.ne_of_lt o.1
    exact ⟨⟨o.1, (tk e e').mp o.2⟩, by rw [ot e e']; exact .rfl_ _⟩
  have m1 : Mapped c s1 (.read ordersDone s.bell :: t) := by
    refine ⟨fun k l => ?_, fun k l => ?_, fun k l => ?_, fun n h1 h2 => ?_⟩
    · obtain ⟨e, l'⟩ := lk k l; rw [ot e (Nat.ne_of_lt l.1.1)]; exact l2.entry k l'
    · obtain ⟨e, l'⟩ := lk k l; rw [ot e (Nat.ne_of_lt l.1.1)]; exact l2.first k l'
    · obtain ⟨e, l'⟩ := lk k l; rw [ot e (Nat.ne_of_lt l.1.1)]; exact l2.tables k l'
    · by_cases x : (s.slots s.key).stream = n
      · subst x
        intro v hv
        rw [flushed_only fl d3 v hv]; decide
      · refine l2.blank n h1 fun k l e => ?_
        by_cases ek : k = s.key
        · subst ek; exact x e
        · have := h2 k (kl k ek l); rw [ot ek (Nat.ne_of_lt l.1.1)] at this; exact this e
  have sr := stage_running (s := s1) (t := .read ordersDone s.bell :: t) (st.aimed (by rw [hp]; decide)) (st.still (by rw [hp]; decide)) st.sure i l1 m1 (fun k l h => by
    obtain ⟨e, l'⟩ := lk k l; rw [ot e (Nat.ne_of_lt l.1.1)] at h ⊢; exact l3 k l' h) rfl
  have b1 : Base c s1 (.read ordersDone s.bell :: t) := by
    refine g.base.step z sr sl nofun nofun fun p _ h nl => ?_
    cases p with
    | orders => exact h
    | streams => exact h
    | entry stream address name =>
      obtain ⟨key, l, rfl, -⟩ := h
      exact absurd ((Flushes.forgets (chip := c.chip) fl).2.1 _ (stream_small z (b.slots.placed key l.1).stream)) nl
    | table => exact absurd ((Flushes.forgets (chip := c.chip) fl).2.2 _ _ _) nl
    | page => exact absurd ((Flushes.forgets (chip := c.chip) fl).2.2 _ _ _) nl
  have px := b.slots.placed _ d1
  obtain ⟨y, y1, y2, y3, y4, y5⟩ := g.open_ s.key d1.opens_
  rw [ite_eq_left d1.1] at y5
  have tD := g.part hp
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := g.open_ c.devices ⟨Nat.lt_succ_self _, tD⟩
  rw [ite_eq_right (Nat.lt_irrefl _)] at w5
  have fr : y.Free driver c (.read ordersDone s.bell :: t) := free_now y4 fun u hu => by
    have hu : u ∈ Job.buffers y.request := hu
    rw [y5] at hu
    simp only [Job.buffers, List.mem_cons, List.not_mem_nil, or_false] at hu
    refine ⟨⟨4, flushOrder, fl.confirms⟩, ?_⟩
    rcases hu with rfl | rfl
    · refine gone_apart z b1 px.inside.1 fun k l => ?_
      obtain ⟨e, l'⟩ := lk k l
      have cl := b.slots.clear k s.key l'.1 d1 e
      rw [ot e (Nat.ne_of_lt l.1.1)]; exact ⟨cl.2.1, cl.2.2.2.1⟩
    · refine gone_apart z b1 px.inside.2 fun k l => ?_
      obtain ⟨e, l'⟩ := lk k l
      have cl := b.slots.clear k s.key l'.1 d1 e
      rw [ot e (Nat.ne_of_lt l.1.1)]; exact ⟨cl.2.2.1, cl.2.2.2.2⟩
  have fr' : w.Free driver c (.read ordersDone s.bell :: t) := fun u hu => by
    have hu : u ∈ Job.buffers w.request := hu
    rw [w5.1] at hu; cases hu
  have e1 : (s.slots s.key).mark - 1 = y.ticket := by rw [y3]; rfl
  have e2 : (s.slots c.devices).mark - 1 = w.ticket := by rw [w3]; rfl
  refine ⟨n, (loans.set s.key none).set c.devices none, ?_, hn, ?_⟩
  · rw [e1, e2]
    exact (says_closed (d := driver) (c := c) y1 (y2.trans bk) fr fun _ h => by cases h; exact Nat.zero_le _).append
      (says_closed (d := driver) (by rw [Loans.set_other _ _ (Ne.symm kD)]; exact w1) (w2.trans bk) fr' fun _ h => by cases h; exact Nat.zero_le _)
  · show Good c s1 (.read ordersDone s.bell :: t) time _
    exact {
      now := g.now, base := b1, bell := g.bell, young := g.young
      marks := fun k => by
        by_cases e : k = c.devices
        · subst e; rw [sD]; exact Nat.zero_le _
        · by_cases e' : k = s.key
          · subst e'; rw [sK]; exact Nat.zero_le _
          · rw [ot e' e]; exact g.marks k
      last := fun h => absurd h nD
      part := nofun
      open_ := fun k o => by
        have e : k ≠ s.key := fun e => nK (e ▸ o.2)
        have e' : k ≠ c.devices := fun e => nD (e ▸ o.2)
        obtain ⟨y, y1, y2, y3, y4, y5⟩ := g.open_ k ⟨o.1, (tk e e').mp o.2⟩
        have hk : k < c.devices := by have := o.1; omega
        refine ⟨y, by rw [Loans.set_other _ _ e', Loans.set_other _ _ e]; exact y1, y2.trans bk, by rw [ot e e']; exact y3, y4.trans (List.suffix_cons _ _), ?_⟩
        rw [ite_eq_left hk] at y5 ⊢
        rw [ot e e']; exact y5
      shut := fun k o => by
        by_cases e' : k = c.devices
        · subst e'; exact Loans.set_self ..
        · rw [Loans.set_other _ _ e']
          by_cases e : k = s.key
          · subst e; exact Loans.set_self ..
          · rw [Loans.set_other _ _ e]; exact g.shut k fun x => o ⟨x.1, (tk e e').mpr x.2⟩ }

/-! ## Stopping -/

/-- **The SMMU is told to stop.** Walks may still be on their way, through the tables that it had. -/
theorem Base.halts (z : c.Sizes) (b : Base c s t) (h1 : ¬ Changing s.phase) (h0 : s.phase ≠ filling) (rest due : Nat) :
    Base c { s with phase := halting, rest, due } (.write control 0 :: t) := by
  have g := b.stage
  obtain ⟨a, o⟩ := g.aimed h0
  have a' : Aimed c (.write control 0 :: t) := a.stays fun r v he => by cases he; exact .inl rfl
  have same : Same c s { s with phase := halting, rest, due } := .of_eq rfl rfl
  have off : Fixed (.write control 0 :: t) control 0 := set_write _ _
  have m : Quiet c.chip t ∨ Mapped c s t := by
    unfold Changing at h1
    by_cases h2 : s.phase = starting ∨ s.phase = clearing
    · exact .inl (g.quiet (by omega))
    by_cases h3 : halting ≤ s.phase
    · have := g.phases
      exact g.ending ⟨h3, by simp only [emptying, resting] at *; omega⟩
    · exact .inr (g.live (by unfold Live; simp only [filling, starting, clearing, halting] at *; omega)).2.1
  refine b.step z ?_ ⟨b.slots.placed, b.slots.clear⟩ (fun r v he => by cases he; decide) nofun fun p _ h _ => same.ours h
  exact {
    phases := by show 9 ≤ 12; decide
    past := g.next z ((g.steady h1).changes _) (control_right _), settled := fun h => absurd (.inr (.inr (.inl rfl))) h
    off := fun _ => off, away := nofun, fill := nofun, aimed := fun _ => ⟨a', o.stays nofun⟩, sure := g.sure.stays a'
    quiet := by rintro (h | h | h | h) <;> cases h
    again := by rintro (h | h) <;> cases h
    ending := fun _ => m.imp (·.stays off rfl) (·.quiet same nofun b.slots)
    left := nofun
    queue := by rintro (h | h) <;> cases h
    none := by rintro (h | h | h | h | h) <;> cases h
    idle := by rintro (h | h | h | h | h) <;> cases h
    ordered := by rintro (h | h | h | h | h) <;> cases h
    live := fun h => absurd h.2 (show ¬ 9 ≤ 8 by decide)
    draw := nofun, settle := nofun, open_ := nofun, cut := nofun }

/-- **Everything ends, and the SMMU has to stop.** -/
theorem Good.fails (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase < halting) (h1 : ¬ Changing s.phase) (h0 : s.phase ≠ filling) : Goes c s t time loans (fail c s) := by
  intro n hn
  have hf : decide (halting ≤ s.phase) = false := by simpa using hp
  have over := says_over (d := driver) (c := c) (t := t) (time := time) (n := n) (fun k => (s.slots k).mark - 1) (c.keys s s.since) loans
    (nodup_keys c s _) fun k hk => by
      obtain ⟨y, h1, h2, h3⟩ := g.open_ k ((mem_keys c s k).mp hk)
      exact ⟨y, h1, h2.trans hf, by rw [h3.ticket]; rfl⟩
  refine ⟨n, Loans.ended (c.keys s s.since) loans, ?_, hn, ?_⟩
  · show Says c t time n loans ((tickets c s s.since).map _) _ _
    unfold tickets; rw [List.map_map]; exact over
  · exact {
      now := g.now
      base := g.base.halts z h1 h0 _ _
      bell := g.bell, young := g.young, marks := g.marks, last := fun _ => .inr (by show 9 ≤ 9 ∧ 9 ≤ 11; decide), part := nofun
      open_ := fun key h => by
        have h : Open c s key := h
        obtain ⟨y, h1, h2, h3⟩ := g.open_ key h
        refine ⟨{ y with over := true }, ?_, rfl, h3.ticket, h3.before.trans (List.suffix_cons _ _), ?_⟩
        · simp only [Loans.ended, (mem_keys c s key).mpr h, ite_true, h1, Option.map_some]
        · have r := h3.request
          split at r
          · next h => rw [ite_eq_left h]; exact r
          · next h => rw [ite_eq_right h]; exact ⟨r.1, nofun⟩
      shut := fun key h => by
        have h : ¬ Open c s key := h
        simp only [Loans.ended, mt (mem_keys c s key).mp h, ite_false]; exact g.shut key h }

/-- It is told so again, when it did not even forget what it knew. The requests are over already. -/
theorem Good.stops_ (z : c.Sizes) (g : Good c s t time loans) (hp : halting ≤ s.phase) (h1 : ¬ Changing s.phase) : Goes c s t time loans (stop s halting []) :=
  have no : s.phase ≠ cutting := fun h => by rw [h] at hp; exact absurd hp (by decide)
  goes_acts (g.moves_ (g.base.halts z h1 (fun h => by rw [h] at hp; exact absurd hp (by decide)) (later s.now 1000) never) (List.suffix_cons _ _) rfl g.bell
    (like_same s) rfl rfl no (show halting ≠ cutting by decide) ⟨fun _ => Nat.le_refl 9, fun _ => hp⟩ fun _ => (by decide : 9 ≤ 9 ∧ 9 ≤ 11)) rfl

/-- A write to one of the two registers that count orders, while the SMMU is off. -/
theorem Base.recounts (z : c.Sizes) (b : Base c s t) (hp : s.phase = halting) (se : Settled t) {r v : Nat} (hr : r = ordersEnd ∨ r = ordersDone) :
    Base c s (.write r v :: t) := by
  have g := b.stage
  have no : ∀ x, x ≠ halting → s.phase ≠ x := fun x hx h => hx (h.symm.trans hp)
  have nc : r ≠ control := by rcases hr with rfl | rfl <;> decide
  obtain ⟨a, o⟩ := g.aimed (no _ (by decide))
  have a' : Aimed c (.write r v :: t) := a.stays fun r v he => by cases he; exact .inr hr
  have off := (g.off (.inr (.inl hp))).stays (e := .write r v) fun x h => by cases h; exact nc rfl
  refine b.step z ?_ b.slots (fun r v he => by cases he; rcases hr with rfl | rfl <;> decide) nofun fun p _ h _ => h
  exact {
    phases := g.phases
    past := g.next z (patient_stays g.patient fun x h => by cases h; exact nc rfl)
      (off_right se (fun x hx => ((g.off (.inr (.inl hp))) x).mp hx) (by rcases hr with rfl | rfl <;> decide) (by rcases hr with rfl | rfl <;> decide) v)
    settled := fun h => absurd (by rw [hp]; decide) h, off := fun _ => off, away := fun h => absurd h (no _ (by decide)), fill := fun h => absurd h (no _ (by decide))
    aimed := fun _ => ⟨a', o.stays nofun⟩, sure := g.sure.stays a'
    quiet := fun h => by rcases h with h | h | h | h <;> exact absurd h (no _ (by decide))
    again := fun h => by rcases h with h | h <;> exact absurd h (no _ (by decide))
    ending := fun h => (g.ending h).imp (·.stays off rfl) (·.quiet (.of_eq rfl rfl) nofun b.slots)
    left := fun h => absurd h (no _ (by decide))
    queue := fun h => by rcases h with h | h <;> exact absurd h (no _ (by decide))
    none := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    idle := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    ordered := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    live := fun h => by unfold Live at h; rw [hp] at h; exact absurd h.2 (by decide)
    draw := fun h => absurd h (no _ (by decide)), settle := fun h => absurd h (no _ (by decide))
    open_ := fun h => absurd h (no _ (by decide)), cut := fun h => absurd h (no _ (by decide)) }

/-- **The SMMU has stopped, and takes orders again.** It translates nothing. -/
theorem Good.resumes (z : c.Sizes) (g : Good c s t time loans) (se : Settled t) (hp : s.phase = halting) : Goes c s t time loans (resume c s) := by
  have b1 := g.base.recounts z hp se (r := ordersEnd) (v := 0) (.inl rfl)
  have b := b1.recounts z hp (se.stays fun _ h => by cases h) (r := ordersDone) (v := 0) (.inr rfl)
  have st := b.stage
  have id : Idle (.write ordersDone 0 :: .write ordersEnd 0 :: t) 0 := ⟨[], _, 0, .inl rfl, (set_write _ _).is, nofun⟩
  obtain ⟨a, o⟩ := st.aimed (by rw [hp]; decide)
  have a' : Aimed c (.write control c.queue :: .write ordersDone 0 :: .write ordersEnd 0 :: t) := a.stays fun r v he => by cases he; exact .inl rfl
  have f : Fixed (.write control c.queue :: .write ordersDone 0 :: .write ordersEnd 0 :: t) control c.queue := set_write _ _
  let s1 : State := { s with phase := resuming, bell := 0, rest := later s.now 10, due := later s.now c.limit }
  have same : Same c s s1 := .of_eq rfl rfl
  have b2 : Base c s1 (.write control c.queue :: .write ordersDone 0 :: .write ordersEnd 0 :: t) := by
    refine b.step z ?_ ⟨b.slots.placed, b.slots.clear⟩ (fun r v he => by cases he; decide) nofun fun p _ h _ => same.ours h
    exact {
      phases := by show 10 ≤ 12; decide
      past := st.next z (Steady.changes ⟨st.patient, (se.stays fun _ h => by cases h).stays fun _ h => by cases h⟩ _) (control_right _), settled := fun h => absurd (.inr (.inr (.inr (.inl rfl)))) h
      off := by rintro (h | h | h) <;> cases h
      away := nofun, fill := nofun, aimed := fun _ => ⟨a', o.stays nofun⟩, sure := st.sure.stays a'
      quiet := by rintro (h | h | h | h) <;> cases h
      again := fun _ => f
      ending := fun _ => (st.ending (by rw [hp]; decide)).imp (·.stays f (queue_off c)) (·.quiet same nofun b.slots)
      left := nofun
      queue := by rintro (h | h) <;> cases h
      none := by rintro (h | h | h | h | h) <;> cases h
      idle := fun _ => id.stays fun r v he => by cases he; decide
      ordered := by rintro (h | h | h | h | h) <;> cases h
      live := fun h => absurd h.2 (show ¬ 10 ≤ 8 by decide)
      draw := nofun, settle := nofun, open_ := nofun, cut := nofun }
  exact goes_acts (g.moves_ b2 (((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)) rfl (.inl rfl) (like_same s) rfl rfl
    (by rw [hp]; decide) (show resuming ≠ cutting by decide) ⟨fun _ => (by decide : 9 ≤ 10), fun _ => by rw [hp]; decide⟩ fun _ => (by decide : 9 ≤ 10 ∧ 10 ≤ 11)) rfl

/-- The flush that ends what is still on its way. -/
theorem Good.flushes (z : c.Sizes) (g : Good c s t time loans) (se : Settled t) (hp : s.phase = resuming) : Goes c s t time loans (flushed c s emptying [] []) :=
  goes_acts (g.moves_ (g.base.rings z g.bell (g.base.stage.idle (by omega)) se s.now (later s.now 10) (later s.now c.limit) (.inr (.inr ⟨hp, rfl⟩)) nofun nofun nofun)
    (List.suffix_cons _ _) rfl (other_bell g.bell) (like_same s) rfl rfl (by rw [hp]; decide) (show emptying ≠ cutting by decide)
    ⟨fun _ => (by decide : 9 ≤ 11), fun _ => by rw [hp]; decide⟩ fun _ => (by decide : 9 ≤ 11 ∧ 11 ≤ 11)) rfl

/-- **When the SMMU has forgotten everything, all memory comes back.** It translates nothing any more, and nothing is on its way. -/
theorem Good.empties (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = emptying) (rest due : Nat) :
    Goes c s (.read ordersDone s.bell :: t) time loans
      ({ s with phase := resting, rest, due, since := s.serial }, [.write control 0], (tickets c s s.since).map .returned) := by
  intro n hn
  have g0 := g.base.stage
  have fl : Flushes (.read ordersDone s.bell) t := (g0.ordered (by omega)).flushes
  have b := g.base.told z (e := .read ordersDone s.bell) trivial
  have st := b.stage
  have f := st.again (.inr hp)
  have hs : ∀ stream address name, (walks c.chip).At t (.entry stream address name) → stream < 2 ^ 32 := fun stream address name x => by
    obtain ⟨key, l, rfl, -⟩ := g.base.where_ _ (at_walks.mpr x)
    exact stream_small z (g.base.slots.placed key l.1).stream
  have qt := flushed_quiet fl f (queue_off c) hs
  obtain ⟨a, o⟩ := st.aimed (by rw [hp]; decide)
  have fo := Flushes.forgets (chip := c.chip) fl
  -- Only the queue is left.
  have only : ∀ p, (hardware c.chip).At (.read ordersDone s.bell :: t) p → p = .orders c.orders := fun p x =>
    quiet_left z (st.plain z) a qt (fun p x l => by
      cases p with
      | orders base => exact congrArg Place.orders (g.base.where_ _ (at_walks.mpr x))
      | streams => exact absurd fo.1 l
      | entry stream address name => exact absurd (fo.2.1 _ (hs _ _ _ x)) l
      | table => exact absurd (fo.2.2 _ _ _) l
      | page => exact absurd (fo.2.2 _ _ _) l) p (at_walks.mp x)
  have back := says_back (d := driver) (c := c) (t := .read ordersDone s.bell :: t) (time := time) (n := n) (fun k => (s.slots k).mark - 1)
    (c.keys s s.since) loans (nodup_keys c s _) fun k hk => by
      have hk := (mem_keys c s k).mp hk
      obtain ⟨y, h1, h2, h3⟩ := g.open_ k hk
      refine ⟨y, h1, by rw [h2, hp]; rfl, by rw [h3.ticket]; rfl, fun u hu => ?_⟩
      have hu : u ∈ Job.buffers y.request := hu
      have r := h3.request
      split at r
      · next hd =>
        have px := g.base.slots.placed k ⟨hd, hk.2⟩
        have ap : ∀ u : Span, c.data.start ≤ u.start ∧ u.start + u.length ≤ c.data.start + c.data.length → (Span.mk c.orders 64).Apart u := fun u hu => by
          have r := z.room
          have d := z.data.2.2
          have pl := z.places z.devices.1
          have e : c.memory.grant.rings.start = c.table := rfl
          unfold Span.Apart at *
          simp only
          omega
        refine free_now (d := driver) h3.before (fun u hu => ⟨⟨4, flushOrder, fl.confirms⟩, fun p x => ?_⟩) u hu
        have hu : u ∈ Job.buffers y.request := hu
        rw [only p (at_paths x)]
        refine ⟨?_, Fine.not_past z (p := .orders c.orders) rfl⟩
        rw [r] at hu
        simp only [Job.buffers, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ap _ px.inside.1
        · exact ap _ px.inside.2
      · next hd => rw [r.1] at hu; cases hu
  let s1 : State := { s with phase := resting, rest, due, since := s.serial }
  have none : ∀ key, ¬ s1.Taken key := fun key h => Nat.not_le.mpr (show s.serial < (s.slots key).mark from h) (g.marks key)
  have off : Fixed (.write control 0 :: .read ordersDone s.bell :: t) control 0 := set_write _ _
  have q' := qt.stays off rfl
  have a' : Aimed c (.write control 0 :: .read ordersDone s.bell :: t) := a.stays fun r v he => by cases he; exact .inl rfl
  have pt := st.next z ((st.steady (by rw [hp]; decide)).changes 0) (control_right 0)
  have ns : ¬ Strange c.chip (.write control 0 :: .read ordersDone s.bell :: t) :=
    pt.plain (calm_now z off (.inl rfl) fun _ => ⟨a', o.stays nofun⟩)
  refine ⟨n, Loans.cleared (c.keys s s.since) loans, ?_, hn, ?_⟩
  · show Says c _ time n loans ((tickets c s s.since).map _) _ _
    unfold tickets; rw [List.map_map]; exact back
  · exact {
      now := g.now
      base := by
        refine b.step z (stage_resting ⟨a', o.stays nofun⟩ pt off q' ?_ (fun key h => none key h.2) rfl)
          ⟨fun key o => absurd o.2 (none key), fun i j o => absurd o.2 (none i)⟩ (fun r v he => by cases he; decide) nofun fun p x _ _ => by
            rw [only p x]; exact rfl
        exact fun p x => quiet_left z ns a' q' (fun p x _ => only p (at_walks.mpr x)) p (at_walks.mp x)
      bell := g.bell, young := ⟨Nat.le_refl _, g.young.2⟩, marks := g.marks, last := fun h => absurd h (none _), part := nofun
      open_ := fun key h => absurd h.2 (none key)
      shut := fun key _ => by
        by_cases hk : Open c s key
        · simp only [Loans.cleared, (mem_keys c s key).mpr hk, ite_true]
        · simp only [Loans.cleared, mt (mem_keys c s key).mp hk, ite_false]; exact g.shut key hk }

/-- **When the SMMU is off again,** it can start anew. -/
theorem Good.ceases (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = resting) {v : Nat} (hv : bits v 0 5 = 0) (rest : Nat) :
    Goes c s (.read controlDone v :: t) time loans ({ s with phase := filling, step := 0, rest }, [], []) := by
  have b := g.base
  have st0 := b.stage
  have o := st0.off (.inr (.inr hp))
  have off : Off (.read controlDone v) t := ⟨v, rfl, hv, o.is, fun w => (o w).mp⟩
  have o' := o.stays (e := .read controlDone v) nofun
  have pt := patient_stays st0.patient (e := .read controlDone v) nofun
  have qt := (st0.quiet (.inr (.inr (.inr hp)))).stays o' rfl
  have cm := st0.next z pt (silent_right nofun)
  have se := settled_says o hv
  have aw : (hardware c.chip).Away (.read controlDone v :: t) := fun p x =>
    off_away (cm.plain (off_now z o' se)) o' se qt (fun p x => by rw [st0.left hp p (at_walks.mpr x)]; exact off) p (at_walks.mp x)
  let s1 : State := { s with phase := filling, step := 0, rest }
  have st : Stage c s1 (.read controlDone v :: t) := {
    phases := Nat.zero_le _, past := cm, settled := fun _ => se, off := fun _ => o', away := fun _ => aw
    fill := fun _ => ⟨Nat.zero_le _, fun i h => absurd h (Nat.not_lt_zero _), fun h => absurd h.symm (Nat.succ_ne_zero _)⟩
    aimed := fun h => absurd rfl h, sure := qt.sure, quiet := fun _ => qt
    again := by rintro (h | h) <;> cases h
    ending := fun h => absurd h.1 (show ¬ 9 ≤ 0 by decide), left := nofun
    queue := by rintro (h | h) <;> cases h
    none := fun _ => st0.none (by omega)
    idle := by rintro (h | h | h | h | h) <;> cases h
    ordered := by rintro (h | h | h | h | h) <;> cases h
    live := fun h => absurd h.1 (show ¬ 3 ≤ 0 by decide)
    draw := nofun, settle := nofun, open_ := nofun, cut := nofun }
  have b1 : Base c s1 (.read controlDone v :: t) :=
    b.step z st ⟨b.slots.placed, b.slots.clear⟩ nofun nofun fun p x _ l => absurd (by rw [st0.left hp p x]; exact off) l
  have nt : ∀ k, ¬ Open c s k := fun k o => by
    by_cases e : k < c.devices
    · exact st0.none (by omega) k ⟨e, o.2⟩
    · obtain rfl : k = c.devices := by have := o.1; omega
      rcases g.last o.2 with h | h
      · rw [hp] at h; exact absurd h.1 (by decide)
      · rw [hp] at h; exact absurd h.2 (by decide)
  exact goes_acts {
    now := g.now, base := b1, bell := g.bell, young := g.young, marks := g.marks
    last := fun h => absurd ⟨Nat.lt_succ_self _, h⟩ (nt c.devices), part := nofun
    open_ := fun k o => absurd o (nt k), shut := fun k _ => g.shut k (nt k) } rfl

/-! ## Every call -/

/-- An answer that asks something and changes only when to look again. -/
theorem Good.asks (g : Good c s t time loans) (rest due : Nat) (r : Nat) (hd : due = s.due) :
    Goes c s t time loans ({ s with rest, due }, [.read r], []) := by
  obtain rfl := g.now
  exact goes_acts (l := [.read r]) (g.calm s.now rest due fun _ => Nat.le_of_eq hd) rfl

theorem Good.hears (z : c.Sizes) (g : Good c s t time loans) (r v : Nat) : Goes c s (.read r v :: t) time loans (heard c s r v) := by
  have gt := g.told z (e := .read r v) trivial
  have q := gt.quiets
  unfold heard
  split
  · next hr =>
    subst hr
    split
    · next hv =>
      subst hv
      unfold forgot
      dsimp only
      split
      · next hp => exact g.enables z hp _ _
      split
      · next hp => exact g.opens z hp
      split
      · next hp => exact g.opened z hp _ _
      split
      · next hp => exact g.parts z hp _ _
      split
      · next hp => exact g.empties z hp _ _
      · exact q
    · exact q
  split
  · next hr =>
    subst hr
    split
    · next hp =>
      split
      · exact gt.clears z (settled_says (g.base.stage.queue (.inl hp)).1 ‹_›) hp
      · exact q
    split
    · next hp =>
      split
      · exact gt.runs (settled_says (g.base.stage.live (by unfold Live; rw [hp]; decide)).1 ‹_›) hp _ _
      · exact q
    split
    · next hp =>
      split
      · exact gt.resumes z (settled_says (g.base.stage.off (.inr (.inl hp))) ‹_›) hp
      · exact q
    split
    · next hp =>
      split
      · exact gt.flushes z (settled_says (g.base.stage.again (.inl hp)) ‹_›) hp
      · exact q
    split
    · next hp =>
      split
      · next hv => exact g.ceases z hp hv _
      · exact q
    · exact q
  · exact q

theorem Good.ticks (z : c.Sizes) (g : Good c s t time loans) (now : Nat) : Goes c s t (max now time) loans (tick c s now) := by
  have g1 := g.calm (max now s.now) s.rest s.due fun _ => Nat.le_refl _
  rw [g.now] at g1
  refine Goes.from (s' := { s with now := max now s.now }) rfl ?_
  unfold tick
  rw [g.now]
  generalize ht : max now time = time' at *
  have g1 : Good c { s with now := time' } t time' loans := g1
  generalize ({ s with now := time' } : State) = s1 at *
  unfold passed
  split
  · exact g1.quiets
  split
  · next hp =>
    split
    · next hs => exact (g1.fills z hp s1.now _ _ g1.now).1 hs
    split
    · next hs => exact (g1.fills z hp s1.now _ _ g1.now).2 hs
    · next hs hs' => exact g1.begins z hp hs hs'
  split
  · next hp =>
    dsimp only
    split
    · next hs => exact g1.draws z hp hs _ _
    · next hs => exact g1.settles z hp hs
  split
  · next hh =>
    split
    · exact goes_acts (l := [.read controlDone]) (g1.now ▸ g1.calm s1.now _ never fun h => absurd hh (by rw [h]; decide)) rfl
    · exact g1.asks _ _ _ rfl
  split
  · next h0 _ hh _ =>
    split
    · next hl => exact g1.fails z hl hh h0
    · next hl => exact g1.stops_ z (Nat.le_of_not_lt hl) hh
  · exact g1.asks _ _ _ rfl

theorem Good.submits (z : c.Sizes) (g : Good c s t time loans) (q : Job) : Goes c s t time loans (submit c s q) := by
  cases q with
  | lend stream rings data => exact g.lends z stream rings data
  | cut stream => exact g.cuts z stream

end OdoDrive.Smmu

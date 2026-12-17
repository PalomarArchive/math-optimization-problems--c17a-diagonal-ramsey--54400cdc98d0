module

public import C17a.Verifier

@[expose] public section

namespace C17a

/-- Precomputed row `(x, L1, L2, al, th)` at scale `SC = 2^50`. -/
abbrev RowT := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Linear Ramsey bound `(a, b)` at scale `SC = 2^50`. -/
abbrev LineT := ℕ × ℕ

/-- Pair-bound verifier state `(w, A, C)` at scale `SC = 2^50`. -/
abbrev StateT := ℕ × ℕ × ℕ

/-- Per-row metadata `(jIdx, s, r0, w0, C0, wEnd, AEnd, CEnd)`. -/
abbrev MetaT := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- One verified slice chunk `(rowIdx, startJ, count, stIn, stOut)`. -/
abbrev ChunkT := ℕ × ℕ × ℕ × StateT × StateT

/-- One split-interval segment `(y0, y1, kHi, kLo)` for `ramsey_of_split`. -/
abbrev SegT := ℕ × ℕ × ℕ × ℕ

/-- Split certificate `(oIdx, cap, segs)` proving one inner line `I_k`. -/
abbrev SplitT := ℕ × ℕ × List SegT

def dfltRow : RowT := (0, 0, 0, 0, 0)
def dfltLine : LineT := (0, 0)
def dfltChunk : ChunkT := (0, 0, 0, (0, 0, 0), (0, 0, 0))

private lemma getD_of_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

def getRow (rows : List RowT) (i : ℕ) : RowT := rows.getD i dfltRow
def getLine (lines : List LineT) (i : ℕ) : LineT := lines.getD i dfltLine

/-- Augmented pool containing all lines in `Js` and their color-swaps. -/
def makePool (Js : List LineT) : List LineT :=
  Js ++ Js.map (fun L => (L.2, L.1))

lemma mem_pool_ramsey {Js : List LineT} {γ : ℝ}
    (hJs : ∀ L ∈ Js, IsRamseyExpBound (toR L.1) (toR L.2) γ) :
    ∀ L ∈ makePool Js, IsRamseyExpBound (toR L.1) (toR L.2) γ := by
  intro L hL
  unfold makePool at hL
  rcases List.mem_append.mp hL with h1 | h2
  · exact hJs L h1
  · obtain ⟨M, hM, rfl⟩ := List.mem_map.mp h2
    exact (hJs M hM).swap

lemma RowValid.mono {γ1 γ2 : ℝ} {row : RowT} (h : RowValid γ1 row) (hle : γ1 ≤ γ2) :
    RowValid γ2 row :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.mono le_rfl le_rfl hle⟩

/-- Check a single chunk `(rowIdx, startJ, count, stIn, stOut)` against `rows`. -/
def checkChunk (rows : List RowT) (c : ChunkT) : Bool :=
  let row := getRow rows c.1
  runSlice (SC - row.1) row.2.1 ((rows.drop c.2.1).take c.2.2.1) c.2.2.2.1 == c.2.2.2.2

/-- Indexed chunk checker for `allRange`. Out-of-range indices return `true`. -/
def checkChunkAt (rows : List RowT) (chunks : List ChunkT) (k : ℕ) : Bool :=
  match Nat.ble chunks.length k with
  | true => true
  | false => checkChunk rows (chunks.getD k dfltChunk)

/-- Combine two adjacent `allRange` subtrees without invoking the kernel reducer. -/
lemma allRange_join {f : ℕ → Bool} {d i : ℕ}
    (h0 : allRange f d (2 * i) = true) (h1 : allRange f d (2 * i + 1) = true) :
    allRange f (d + 1) i = true := by
  simp only [allRange, Bool.and_eq_true]; exact ⟨h0, h1⟩

lemma allRange_chunks_sound {rows : List RowT} {chunks : List ChunkT} {d : ℕ}
    (hlen : chunks.length ≤ 2 ^ d)
    (hok : allRange (checkChunkAt rows chunks) d 0 = true) :
    ∀ c ∈ chunks, checkChunk rows c = true := by
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  have h := allRange_sound (checkChunkAt rows chunks) d 0 hok k (lt_of_lt_of_le hk hlen)
  have hble : Nat.ble chunks.length k = false := by
    cases hb : Nat.ble chunks.length k
    · rfl
    · exact absurd (Nat.ble_eq.mp hb) (not_le.mpr hk)
  simp only [Nat.zero_mul, Nat.zero_add, checkChunkAt, hble, getD_of_lt hk] at h
  exact h

/-- Consume leading chunks belonging to row `i`, verifying index bounds `< i` and state chaining. -/
def consumeRow (i : ℕ) : StateT → List ChunkT → StateT × List ChunkT
  | st, [] => (st, [])
  | st, c :: rest =>
    if c.1 == i && decide (c.2.1 + c.2.2.1 ≤ i) && (c.2.2.2.1 == st) then
      consumeRow i c.2.2.2.2 rest
    else (st, c :: rest)

lemma mem_drop_take_valid {rows : List RowT} {γ : ℝ} {i startJ count : ℕ}
    (hi : i ≤ rows.length) (hbnd : startJ + count ≤ i)
    (hprev : ∀ j < i, RowValid γ (getRow rows j)) :
    ∀ row ∈ (rows.drop startJ).take count, RowValid γ row := by
  intro row hrow
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrow
  simp only [List.length_take, List.length_drop] at hk
  have hk_c : k < count := lt_of_lt_of_le hk (Nat.min_le_left _ _)
  have hk_d : k < rows.length - startJ := lt_of_lt_of_le hk (Nat.min_le_right _ _)
  have hsk : startJ + k < i := by omega
  have hsk_len : startJ + k < rows.length := by omega
  rw [List.getElem_take, List.getElem_drop]
  have hv := hprev (startJ + k) hsk
  unfold getRow at hv
  rwa [getD_of_lt hsk_len] at hv

lemma consumeRow_sound {rows : List RowT} {i b : ℕ} {w0 γ : ℝ}
    (row : RowT) (hrow_eq : row = getRow rows i)
    (hi : i ≤ rows.length) (hx0 : 0 < row.1) (hx1 : row.1 < SC)
    (hγ : 0 ≤ γ) (hlp : Real.log (1 / toR (SC - row.1)) ≤ toR row.2.1)
    (hprev : ∀ j < i, RowValid γ (getRow rows j)) :
    ∀ (cs : List ChunkT) (st : StateT),
      (∀ c ∈ cs, checkChunk rows c = true) → 0 < st.1 →
      IsPairBound (toR (SC - row.1)) (toR st.1) (toR st.2.1) (toR b) (toR st.2.2) ((1 + toR st.1 - w0) * γ) →
      let res := consumeRow i st cs
      (∀ c ∈ res.2, checkChunk rows c = true) ∧ st.1 ≤ res.1.1 ∧
      IsPairBound (toR (SC - row.1)) (toR res.1.1) (toR res.1.2.1) (toR b) (toR res.1.2.2) ((1 + toR res.1.1 - w0) * γ)
  | [], st, hcs, _, hP => ⟨hcs, le_rfl, hP⟩
  | c :: rest, st, hcs, hw0, hP => by
    dsimp only [consumeRow]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨hc1, hcbnd⟩, hcst⟩ := hcond
      have hchk := hcs c List.mem_cons_self
      unfold checkChunk at hchk
      rw [hc1, ← hrow_eq, hcst, beq_iff_eq] at hchk
      have hslice := mem_drop_take_valid hi hcbnd hprev
      have hp0 : 0 < SC - row.1 := by omega
      have hp1 : SC - row.1 < SC := by omega
      have h1 := runSlice_sound hp0 hp1 hγ hlp _ st hslice hw0 hP
      rw [hchk] at h1
      obtain ⟨hle1, hP1⟩ := h1
      obtain ⟨hrest, hle2, hP2⟩ := consumeRow_sound row hrow_eq hi hx0 hx1 hγ hlp hprev rest c.2.2.2.2
        (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')) (by omega) hP1
      exact ⟨hrest, hle1.trans hle2, hP2⟩
    · exact ⟨hcs, le_rfl, hP⟩

/-- Verify metadata, row logs, initial bound, chunk chain, and final cut for consecutive rows starting at `i`. -/
def checkRowRange (rows : List RowT) (pool : List LineT) (mu : ℕ) :
    ℕ → List MetaT → List ChunkT → Bool
  | _, [], _ => true
  | i, m :: mrest, cs =>
    let row := getRow rows i
    let x := row.1
    let L1 := row.2.1
    let L2 := row.2.2.1
    let al := row.2.2.2.1
    let th := row.2.2.2.2
    let jIdx := m.1
    let s := m.2.1
    let r0 := m.2.2.1
    let w0 := m.2.2.2.1
    let C0 := m.2.2.2.2.1
    let wEnd := m.2.2.2.2.2.1
    let AEnd := m.2.2.2.2.2.2.1
    let CEnd := m.2.2.2.2.2.2.2
    let L := getLine pool jIdx
    let p := SC - x
    if decide (i < rows.length ∧ 0 < x ∧ x < SC ∧ jIdx < pool.length) &&
       (L1 == (logLH SC p).2) && (L2 == (logLH SC x).2) &&
       initCheck p L1 s r0 L.1 w0 C0 &&
       cutCheck L.2 w0 wEnd AEnd CEnd al th mu then
      let res := consumeRow i (w0, L.1, C0) cs
      if res.1 == (wEnd, AEnd, CEnd) then
        checkRowRange rows pool mu (i + 1) mrest res.2
      else false
    else false

/-- Public range-validity proposition proved independently by each certificate shard. -/
def TableRangeValid (rows : List RowT) (pool : List LineT) (mu rStart rEnd : ℕ) : Prop :=
  ∀ γ : ℝ, 0 ≤ γ →
    (∀ L ∈ pool, IsRamseyExpBound (toR L.1) (toR L.2) γ) →
    (∀ j < rStart, RowValid (toR mu * γ) (getRow rows j)) →
    ∀ j < rEnd, RowValid (toR mu * γ) (getRow rows j)

lemma tableRange_chain {rows : List RowT} {pool : List LineT} {mu a b c : ℕ}
    (h1 : TableRangeValid rows pool mu a b) (h2 : TableRangeValid rows pool mu b c) :
    TableRangeValid rows pool mu a c :=
  fun γ hγ hP ha => h2 γ hγ hP (h1 γ hγ hP ha)

lemma tableRange_nil {rows : List RowT} {pool : List LineT} {mu a : ℕ} :
    TableRangeValid rows pool mu a a :=
  fun _ _ _ ha => ha

lemma checkRowRange_sound {rows : List RowT} {pool : List LineT} {mu : ℕ}
    (hmu : mu ≤ SC) :
    ∀ (metas : List MetaT) (i : ℕ) (cs : List ChunkT),
      (∀ c ∈ cs, checkChunk rows c = true) →
      checkRowRange rows pool mu i metas cs = true →
      TableRangeValid rows pool mu i (i + metas.length)
  | [], i, _, _, _ => by simpa using tableRange_nil (rows := rows) (pool := pool) (mu := mu) (a := i)
  | m :: mrest, i, cs, hcs, hok => by
    unfold checkRowRange at hok
    obtain ⟨hcond, hok1⟩ := ite_false_eq hok
    obtain ⟨hst, hok2⟩ := ite_false_eq hok1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond hst
    obtain ⟨⟨⟨⟨⟨hi, hx0, hx1, hj⟩, hL1⟩, hL2⟩, hinit⟩, hcut⟩ := hcond
    intro γ hγ hP hprev
    have hLmem : getLine pool m.1 ∈ pool := by
      dsimp [getLine]; rw [getD_of_lt hj]; exact List.getElem_mem hj
    have hlp : Real.log (1 / toR (SC - (getRow rows i).1)) ≤ toR (getRow rows i).2.1 := by
      rw [hL1]; exact log_one_div_toR (by omega) (Nat.sub_le SC _)
    obtain ⟨hw0, _, _, hP0⟩ := initCheck_sound hlp hinit (hP _ hLmem)
    have hprev_γ : ∀ j < i, RowValid γ (getRow rows j) := fun j hj' =>
      (hprev j hj').mono (by nlinarith [toR_le_one hmu])
    have hP0' : IsPairBound (toR (SC - (getRow rows i).1)) (toR m.2.2.2.1) (toR (getLine pool m.1).1)
        (toR (getLine pool m.1).2) (toR m.2.2.2.2.1) ((1 + toR m.2.2.2.1 - toR m.2.2.2.1) * γ) := by
      simpa using hP0
    have hcons := consumeRow_sound (getRow rows i) rfl hi.le hx0 hx1 hγ hlp hprev_γ cs
      (m.2.2.2.1, (getLine pool m.1).1, m.2.2.2.2.1) hcs hw0 hP0'
    have hrow_i : RowValid (toR mu * γ) (getRow rows i) := by
      obtain ⟨_, hle, hPend⟩ := hcons
      rw [hst] at hle hPend
      dsimp only at hle hPend
      have hdens := cutCheck_sound (by omega) hγ hcut hPend
      rw [← one_sub_toR hx1.le] at hdens
      exact ⟨hx0, hx1, hL1, hL2, hdens⟩
    have hprev1 : ∀ j < i + 1, RowValid (toR mu * γ) (getRow rows j) := by
      intro j hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
      · exact hprev j hlt
      · exact hrow_i
    have htail := checkRowRange_sound hmu mrest (i + 1) _ hcons.1 hok2 γ hγ hP hprev1
    intro j hj'
    exact htail j (by simp only [List.length_cons] at hj'; omega)

/-- Single-call shard theorem combining `allRange` chunk check and `checkRowRange` link check. -/
lemma shard_sound {rows : List RowT} {pool : List LineT} {metas : List MetaT}
    {chunks : List ChunkT} {mu d rStart rEnd : ℕ}
    (hmu : mu ≤ SC) (hlen : chunks.length ≤ 2 ^ d) (hend : rStart + metas.length = rEnd)
    (hc : allRange (checkChunkAt rows chunks) d 0 = true)
    (hr : checkRowRange rows pool mu rStart metas chunks = true) :
    TableRangeValid rows pool mu rStart rEnd := by
  subst hend
  exact checkRowRange_sound hmu metas rStart chunks (allRange_chunks_sound hlen hc) hr

/-- Verify an outer line `L = (aO, bO)` from a single row of its density table via `ramsey_of_density_peel`. -/
def checkOuter (rows : List RowT) (lastIdx : ℕ) (L : LineT) : Bool :=
  if lastIdx < rows.length then
    let row := getRow rows lastIdx
    decide (0 < row.1 ∧ row.1 < SC ∧ row.2.2.1 ≤ L.1 ∧ row.2.2.2.2 ≤ L.1 ∧ row.2.2.2.1 ≤ L.2)
  else false

lemma checkOuter_sound {rows : List RowT} {lastIdx : ℕ} {L : LineT} {γ : ℝ}
    (hγ : 0 ≤ γ) (hrows : ∀ j < rows.length, RowValid γ (getRow rows j))
    (hok : checkOuter rows lastIdx L = true) :
    IsRamseyExpBound (toR L.1) (toR L.2) γ := by
  unfold checkOuter at hok
  split_ifs at hok with hi
  · simp only [decide_eq_true_eq] at hok
    obtain ⟨hx0, hx1, hlx, hth, hal⟩ := hok
    have hv := hrows lastIdx hi
    have hlog : Real.log (1 / toR (getRow rows lastIdx).1) ≤ toR L.1 := by
      have h1 : Real.log (1 / toR (getRow rows lastIdx).1) ≤ toR (getRow rows lastIdx).2.2.1 := by
        rw [hv.2.2.2.1]; exact log_one_div_toR hx0 hx1.le
      exact h1.trans (toR_mono hlx)
    have hdens := hv.2.2.2.2.mono (toR_mono hal) (toR_mono hth) le_rfl
    exact ramsey_of_density_peel (toR_pos hx0) (toR_lt_one hx1) (toR_nonneg L.2) hlog hγ hdens

/-- Verify an integer-scaled affine endpoint inequality `a1*(SC-y) + b1*(SC+y) ≤ aI*(SC-y) + bI*(SC+y)`. -/
def chkAff (a1 b1 aI bI y : ℕ) : Bool :=
  decide (a1 * (SC - y) + b1 * (SC + y) ≤ aI * (SC - y) + bI * (SC + y))

lemma chkAff_sound {a1 b1 aI bI y : ℕ} (hy : y ≤ SC) (hok : chkAff a1 b1 aI bI y = true) :
    toR a1 * (1 - toR y) + toR b1 * (1 + toR y) ≤ toR aI * (1 - toR y) + toR bI * (1 + toR y) := by
  unfold chkAff at hok; simp only [decide_eq_true_eq] at hok
  have hr : (a1 : ℝ) * ((SC - y : ℕ) : ℝ) + b1 * ((SC + y : ℕ) : ℝ) ≤
      aI * ((SC - y : ℕ) : ℝ) + bI * ((SC + y : ℕ) : ℝ) := by exact_mod_cast hok
  rw [Nat.cast_sub hy, Nat.cast_add] at hr
  have hdiv := div_le_div_of_nonneg_right hr (show (0 : ℝ) ≤ (SC : ℝ) * SC by positivity)
  unfold toR
  linarith [show ((a1 : ℝ) * (SC - y) + b1 * (SC + y)) / (SC * SC) =
      (a1 : ℝ) / SC * (1 - (y : ℝ) / SC) + (b1 : ℝ) / SC * (1 + (y : ℝ) / SC) by
        have := SC_ne; field_simp,
    show ((aI : ℝ) * (SC - y) + bI * (SC + y)) / (SC * SC) =
      (aI : ℝ) / SC * (1 - (y : ℝ) / SC) + (bI : ℝ) / SC * (1 + (y : ℝ) / SC) by
        have := SC_ne; field_simp]

/-- Check consecutive split segments covering `[curY, cap]` (non-empty list). -/
def checkSegs (rows : List RowT) (aI bI cap : ℕ) : ℕ → List SegT → Bool
  | _, [] => false
  | curY, seg :: rest =>
    let y0 := seg.1; let y1 := seg.2.1; let kHi := seg.2.2.1; let kLo := seg.2.2.2
    if decide (y0 ≤ curY ∧ curY ≤ y1 ∧ y1 ≤ SC ∧ kHi < rows.length ∧ kLo < rows.length) then
      let r1 := getRow rows kHi; let r2 := getRow rows kLo
      if decide (SC ≤ r1.1 + r2.1) &&
         chkAff r1.2.2.2.1 r1.2.2.2.2 aI bI y0 &&
         chkAff r1.2.2.2.1 r1.2.2.2.2 aI bI y1 &&
         chkAff r2.2.2.2.2 r2.2.2.2.1 aI bI y0 &&
         chkAff r2.2.2.2.2 r2.2.2.2.1 aI bI y1 then
        match rest with
        | [] => decide (cap ≤ y1)
        | _ :: _ => checkSegs rows aI bI cap y1 rest
      else false
    else false

noncomputable def segToReal (rows : List RowT) (seg : SegT) : (ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  let r1 := getRow rows seg.2.2.1; let r2 := getRow rows seg.2.2.2
  ((toR seg.1, toR seg.2.1),
   (1 - toR r1.1, toR r1.2.2.2.1, toR r1.2.2.2.2),
   (1 - toR r2.1, toR r2.2.2.2.1, toR r2.2.2.2.2))

lemma seg_ok_of_chk {rows : List RowT} {aI bI : ℕ} {γ : ℝ} {seg : SegT}
    (hrows : ∀ j < rows.length, RowValid γ (getRow rows j))
    (hy0S : seg.1 ≤ SC) (hy1S : seg.2.1 ≤ SC)
    (hk1 : seg.2.2.1 < rows.length) (hk2 : seg.2.2.2 < rows.length)
    (hp12 : SC ≤ (getRow rows seg.2.2.1).1 + (getRow rows seg.2.2.2).1)
    (ha0 : chkAff (getRow rows seg.2.2.1).2.2.2.1 (getRow rows seg.2.2.1).2.2.2.2 aI bI seg.1 = true)
    (ha1 : chkAff (getRow rows seg.2.2.1).2.2.2.1 (getRow rows seg.2.2.1).2.2.2.2 aI bI seg.2.1 = true)
    (hb0 : chkAff (getRow rows seg.2.2.2).2.2.2.2 (getRow rows seg.2.2.2).2.2.2.1 aI bI seg.1 = true)
    (hb1 : chkAff (getRow rows seg.2.2.2).2.2.2.2 (getRow rows seg.2.2.2).2.2.2.1 aI bI seg.2.1 = true) :
    let s := segToReal rows seg
    s.2.1.1 + s.2.2.1 ≤ 1 ∧
    IsDensityExpBound s.2.1.1 s.2.1.2.1 s.2.1.2.2 γ ∧
    IsDensityExpBound s.2.2.1 s.2.2.2.1 s.2.2.2.2 γ ∧
    (∀ y ∈ ({s.1.1, s.1.2} : Set ℝ),
      s.2.1.2.1 * (1 - y) + s.2.1.2.2 * (1 + y) ≤ toR aI * (1 - y) + toR bI * (1 + y) ∧
      s.2.2.2.1 * (1 + y) + s.2.2.2.2 * (1 - y) ≤ toR aI * (1 - y) + toR bI * (1 + y)) := by
  have hv1 := hrows seg.2.2.1 hk1
  have hv2 := hrows seg.2.2.2 hk2
  dsimp only [segToReal]
  refine ⟨?_, hv1.2.2.2.2, hv2.2.2.2.2, ?_⟩
  · have : (1 : ℝ) ≤ toR (getRow rows seg.2.2.1).1 + toR (getRow rows seg.2.2.2).1 := by
      rw [← toR_add]; have h := toR_mono hp12; simpa [toR, div_self SC_ne] using h
    linarith
  · intro y hy
    rcases hy with rfl | rfl
    · exact ⟨chkAff_sound hy0S ha0, by linarith [chkAff_sound hy0S hb0]⟩
    · exact ⟨chkAff_sound hy1S ha1, by linarith [chkAff_sound hy1S hb1]⟩

lemma checkSegs_sound {rows : List RowT} {aI bI cap : ℕ} {γ : ℝ}
    (hrows : ∀ j < rows.length, RowValid γ (getRow rows j)) :
    ∀ (segs : List SegT) (curY : ℕ), checkSegs rows aI bI cap curY segs = true →
      (∀ y ∈ Set.Icc (toR curY) (toR cap), ∃ s ∈ segs.map (segToReal rows), s.1.1 ≤ y ∧ y ≤ s.1.2) ∧
      (∀ s ∈ segs.map (segToReal rows),
        s.2.1.1 + s.2.2.1 ≤ 1 ∧
        IsDensityExpBound s.2.1.1 s.2.1.2.1 s.2.1.2.2 γ ∧
        IsDensityExpBound s.2.2.1 s.2.2.2.1 s.2.2.2.2 γ ∧
        (∀ y ∈ ({s.1.1, s.1.2} : Set ℝ),
          s.2.1.2.1 * (1 - y) + s.2.1.2.2 * (1 + y) ≤ toR aI * (1 - y) + toR bI * (1 + y) ∧
          s.2.2.2.1 * (1 + y) + s.2.2.2.2 * (1 - y) ≤ toR aI * (1 - y) + toR bI * (1 + y)))
  | [], _, hok => by cases hok
  | seg :: rest, curY, hok => by
    unfold checkSegs at hok; dsimp only at hok
    split_ifs at hok with hcond haff
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond haff
      obtain ⟨hy0c, hcy1, hy1S, hk1, hk2⟩ := hcond
      obtain ⟨⟨⟨⟨hp12, ha0⟩, ha1⟩, hb0⟩, hb1⟩ := haff
      have hcur_ok := seg_ok_of_chk hrows (by omega) hy1S hk1 hk2 hp12 ha0 ha1 hb0 hb1
      cases rest with
      | nil =>
        simp only [decide_eq_true_eq] at hok
        refine ⟨fun y hy => ⟨segToReal rows seg, List.mem_cons_self, (toR_mono hy0c).trans hy.1, hy.2.trans (toR_mono hok)⟩, ?_⟩
        intro s hs; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hs; rwa [hs]
      | cons s2 rs =>
        obtain ⟨hrcov, hrok⟩ := checkSegs_sound hrows (s2 :: rs) seg.2.1 hok
        constructor
        · intro y hy
          by_cases hy_le : y ≤ toR seg.2.1
          · exact ⟨segToReal rows seg, List.mem_cons_self, (toR_mono hy0c).trans hy.1, hy_le⟩
          · obtain ⟨s, hs, hs1, hs2⟩ := hrcov y ⟨(not_le.mp hy_le).le, hy.2⟩
            exact ⟨s, List.mem_cons_of_mem _ hs, hs1, hs2⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hsr
          · exact hcur_ok
          · exact hrok s hsr

/-- Check one inner line `L = (aI, bI)` via `ramsey_of_split`. -/
def checkSplit (rows : List RowT) (linesO : List LineT) (L : LineT) (sp : SplitT) : Bool :=
  let oIdx := sp.1; let cap := sp.2.1; let segs := sp.2.2
  if decide (L.2 ≤ L.1 ∧ cap ≤ SC ∧ oIdx < linesO.length) then
    let O := getLine linesO oIdx
    chkAff O.1 O.2 L.1 L.2 cap && decide (O.2 ≤ L.2) &&
    checkSegs rows L.1 L.2 cap 0 segs
  else false

lemma checkSplit_sound {rows : List RowT} {linesO : List LineT} {L : LineT} {sp : SplitT} {γ : ℝ}
    (hγ : 0 ≤ γ)
    (hrows : ∀ j < rows.length, RowValid γ (getRow rows j))
    (hO : ∀ O ∈ linesO, IsRamseyExpBound (toR O.1) (toR O.2) γ)
    (hok : checkSplit rows linesO L sp = true) :
    IsRamseyExpBound (toR L.1) (toR L.2) γ := by
  unfold checkSplit at hok; dsimp only at hok
  split_ifs at hok with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hok
    obtain ⟨hab, hcapS, hoi⟩ := hcond
    obtain ⟨⟨haff, hbO⟩, hsegs⟩ := hok
    obtain ⟨hcov, hsok⟩ := checkSegs_sound hrows sp.2.2 0 hsegs
    set O := getLine linesO sp.1
    have hOmem : O ∈ linesO := by dsimp [O, getLine]; rw [getD_of_lt hoi]; exact List.getElem_mem hoi
    refine ramsey_of_split (toR_nonneg L.2) (toR_mono hab) hγ
      (linesO.map fun M => (toR M.1, toR M.2))
      (fun M hM => by obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM; exact hO N hN)
      ?_ (sp.2.2.map (segToReal rows)) (by simpa [toR] using hcov) hsok
    intro y hy
    refine ⟨(toR O.1, toR O.2), List.mem_map_of_mem hOmem, ?_⟩
    have hc0 := chkAff_sound hcapS haff
    have hc1 : toR O.1 * (1 - 1) + toR O.2 * (1 + 1) ≤ toR L.1 * (1 - 1) + toR L.2 * (1 + 1) := by
      linarith [toR_mono hbO]
    have he0 : ((toR O.1 + toR O.2) - (toR L.1 + toR L.2)) +
        ((toR O.2 - toR O.1) - (toR L.2 - toR L.1)) * toR sp.2.1 ≤ 0 := by
      have : ((toR O.1 + toR O.2) - (toR L.1 + toR L.2)) +
          ((toR O.2 - toR O.1) - (toR L.2 - toR L.1)) * toR sp.2.1 =
          (toR O.1 * (1 - toR sp.2.1) + toR O.2 * (1 + toR sp.2.1)) -
          (toR L.1 * (1 - toR sp.2.1) + toR L.2 * (1 + toR sp.2.1)) := by ring
      linarith
    have he1 : ((toR O.1 + toR O.2) - (toR L.1 + toR L.2)) +
        ((toR O.2 - toR O.1) - (toR L.2 - toR L.1)) * 1 ≤ 0 := by linarith
    have := affine_le_of_endpoints (u := (toR O.1 + toR O.2) - (toR L.1 + toR L.2))
      (v := (toR O.2 - toR O.1) - (toR L.2 - toR L.1)) hy.1 hy.2 he0 he1
    have hy_eq : toR O.1 * (1 - y) + toR O.2 * (1 + y) - (toR L.1 * (1 - y) + toR L.2 * (1 + y)) =
        ((toR O.1 + toR O.2) - (toR L.1 + toR L.2)) +
        ((toR O.2 - toR O.1) - (toR L.2 - toR L.1)) * y := by ring
    linarith

/-- Check a list of inner lines against their split certificates. -/
def checkSplits (rows : List RowT) (linesO : List LineT) : List LineT → List SplitT → Bool
  | [], [] => true
  | L :: Lr, sp :: spr => checkSplit rows linesO L sp && checkSplits rows linesO Lr spr
  | _, _ => false

lemma checkSplits_sound {rows : List RowT} {linesO : List LineT} {γ : ℝ}
    (hγ : 0 ≤ γ)
    (hrows : ∀ j < rows.length, RowValid γ (getRow rows j))
    (hO : ∀ O ∈ linesO, IsRamseyExpBound (toR O.1) (toR O.2) γ) :
    ∀ (linesI : List LineT) (splits : List SplitT),
      checkSplits rows linesO linesI splits = true →
      ∀ L ∈ linesI, IsRamseyExpBound (toR L.1) (toR L.2) γ
  | [], [], _, _, hL => nomatch hL
  | [], _ :: _, hok, _, _ => by cases hok
  | _ :: _, [], hok, _, _ => by cases hok
  | L :: Lr, sp :: spr, hok, M, hM => by
    simp only [checkSplits, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hM with rfl | hMr
    · exact checkSplit_sound hγ hrows hO hok.1
    · exact checkSplits_sound hγ hrows hO Lr spr hok.2 M hMr

/-- Check the final diagonal bound at `x = SC / 2`: `al + th < logLo B_num B_den`. -/
def checkFinal (rows : List RowT) (diagIdx bNum bDen : ℕ) : Bool :=
  if decide (diagIdx < rows.length ∧ 0 < bDen ∧ bDen < bNum) then
    let row := getRow rows diagIdx
    decide (row.1 * 2 = SC ∧ row.2.2.2.1 + row.2.2.2.2 < (logLH bNum bDen).1)
  else false

lemma verify_diagonal_ramsey {linesO linesI : List LineT} {rowsDiag : List RowT}
    {splits : List SplitT} {mu diagIdx bNum bDen : ℕ}
    (hmu : mu < SC)
    (hO_step : ∀ γ : ℝ, 0 ≤ γ →
      (∀ L ∈ makePool (linesI ++ linesO), IsRamseyExpBound (toR L.1) (toR L.2) γ) →
      ∀ L ∈ linesO, IsRamseyExpBound (toR L.1) (toR L.2) (toR mu * γ))
    (hD_step : TableRangeValid rowsDiag (makePool (linesI ++ linesO)) mu 0 rowsDiag.length)
    (hsplits : checkSplits rowsDiag linesO linesI splits = true)
    (hfinal : checkFinal rowsDiag diagIdx bNum bDen = true) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (n : ℕ), ((bNum : ℝ) / (bDen : ℝ)) ^ k ≤ (n : ℝ) →
      ∀ (G : SimpleGraph (Fin n)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  set Js := linesI ++ linesO
  have hJs0 : ∀ L ∈ Js, IsRamseyExpBound (toR L.1) (toR L.2) 0 := by
    have hfix := fixed_point_contraction (Js := Js.map fun L => (toR L.1, toR L.2))
      (fun M hM => by obtain ⟨L, _, rfl⟩ := List.mem_map.mp hM; exact ⟨toR_nonneg L.1, toR_nonneg L.2⟩)
      (toR_nonneg mu) (toR_lt_one hmu) ?_
    · intro L hL; exact hfix (toR L.1, toR L.2) (List.mem_map_of_mem hL)
    · intro γ hγ hM
      have hJsγ : ∀ L ∈ Js, IsRamseyExpBound (toR L.1) (toR L.2) γ :=
        fun L hL => hM (toR L.1, toR L.2) (List.mem_map_of_mem hL)
      have hpool := mem_pool_ramsey hJsγ
      have hO' := hO_step γ hγ hpool
      have hD' := hD_step γ hγ hpool (fun _ hj => by omega)
      have hI' := checkSplits_sound (mul_nonneg (toR_nonneg mu) hγ) hD' hO' linesI splits hsplits
      intro M hM'
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hM'
      rcases List.mem_append.mp hL with h1 | h2
      · exact hI' L h1
      · exact hO' L h2
  have hD0 := hD_step 0 le_rfl (mem_pool_ramsey hJs0) (fun _ hj => by omega)
  simp only [mul_zero] at hD0
  unfold checkFinal at hfinal
  obtain ⟨hcond, hfinal'⟩ := ite_false_eq hfinal
  simp only [decide_eq_true_eq] at hcond hfinal'
  obtain ⟨hdi, hbd, hbn⟩ := hcond
  obtain ⟨hx2, hlt⟩ := hfinal'
  have hv := hD0 diagIdx hdi
  have hxh : 1 - toR (getRow rowsDiag diagIdx).1 = 1 / 2 := by
    have hr : ((getRow rowsDiag diagIdx).1 : ℝ) * 2 = (SC : ℝ) := by exact_mod_cast hx2
    unfold toR; have := SC_ne; field_simp; linarith
  have hdens := hv.2.2.2.2
  rw [hxh] at hdens
  have hB1 : 1 < (bNum : ℝ) / (bDen : ℝ) := (one_lt_div (by exact_mod_cast hbd)).mpr (by exact_mod_cast hbn)
  have hlog := (logLH_sound hbd hbn.le).1
  have hlt_r : toR (getRow rowsDiag diagIdx).2.2.2.1 + toR (getRow rowsDiag diagIdx).2.2.2.2 < Real.log ((bNum : ℝ) / (bDen : ℝ)) := by
    have h1 : ((getRow rowsDiag diagIdx).2.2.2.1 + (getRow rowsDiag diagIdx).2.2.2.2 : ℕ) < (logLH bNum bDen).1 := hlt
    have h2 : toR ((getRow rowsDiag diagIdx).2.2.2.1 + (getRow rowsDiag diagIdx).2.2.2.2) < toR (logLH bNum bDen).1 :=
      div_lt_div_of_pos_right (by exact_mod_cast h1) SC_pos
    rw [toR_add] at h2
    unfold toR at h2 ⊢
    linarith
  exact diagonal_ramsey_of_density_half hB1 hlt_r hdens

end C17a

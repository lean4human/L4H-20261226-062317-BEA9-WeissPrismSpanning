import Target

private inductive BTree where
  | leaf (v : ℕ)
  | node (l r : BTree)

private def btreeLookup : BTree → ℕ → ℕ → ℕ
  | BTree.leaf v, _, _ => v
  | BTree.node l _, 0, _ => btreeLookup l 0 0
  | BTree.node l r, d + 1, k =>
    if k.testBit d then btreeLookup r d k else btreeLookup l d k

private def connTree : BTree :=
  BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 1))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 4)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 0) (BTree.leaf 1))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 0) (BTree.leaf 4))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 0)) (BTree.node (BTree.leaf 1) (BTree.leaf 1))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 1) (BTree.leaf 4)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 5))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 18)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 4)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 0) (BTree.leaf 1))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 5)) (BTree.node (BTree.leaf 1) (BTree.leaf 18))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 0)) (BTree.node (BTree.leaf 1) (BTree.leaf 1))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 5) (BTree.leaf 18)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 4) (BTree.leaf 4)) (BTree.node (BTree.leaf 4) (BTree.leaf 18))) (BTree.node (BTree.node (BTree.leaf 4) (BTree.leaf 18)) (BTree.node (BTree.leaf 18) (BTree.leaf 198))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 4))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 14)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 4)) (BTree.node (BTree.leaf 1) (BTree.leaf 14))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 4)) (BTree.node (BTree.leaf 1) (BTree.leaf 48))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 4) (BTree.leaf 14))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 4) (BTree.leaf 48)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 4) (BTree.leaf 14)) (BTree.node (BTree.leaf 14) (BTree.leaf 134))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 14)) (BTree.node (BTree.leaf 14) (BTree.leaf 440)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 14)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 4)) (BTree.node (BTree.leaf 1) (BTree.leaf 14))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 18)) (BTree.node (BTree.leaf 6) (BTree.leaf 182))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 4) (BTree.leaf 14))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 6)) (BTree.node (BTree.leaf 18) (BTree.leaf 182)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 14) (BTree.leaf 48)) (BTree.node (BTree.leaf 48) (BTree.leaf 440))) (BTree.node (BTree.node (BTree.leaf 14) (BTree.leaf 182)) (BTree.node (BTree.leaf 182) (BTree.leaf 4096)))))))

private def eCountTree : BTree :=
  BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 1))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 3)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 0) (BTree.leaf 2))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 2)) (BTree.node (BTree.leaf 1) (BTree.leaf 4))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 1) (BTree.leaf 2))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 2) (BTree.leaf 4)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 2)) (BTree.node (BTree.leaf 2) (BTree.leaf 4))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 3)) (BTree.node (BTree.leaf 3) (BTree.leaf 6)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 1))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 2)) (BTree.node (BTree.leaf 2) (BTree.leaf 4)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 2)) (BTree.node (BTree.leaf 1) (BTree.leaf 3))) (BTree.node (BTree.node (BTree.leaf 2) (BTree.leaf 4)) (BTree.node (BTree.leaf 3) (BTree.leaf 6))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 1)) (BTree.node (BTree.leaf 2) (BTree.leaf 3))) (BTree.node (BTree.node (BTree.leaf 2) (BTree.leaf 3)) (BTree.node (BTree.leaf 4) (BTree.leaf 6)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 3) (BTree.leaf 4)) (BTree.node (BTree.leaf 4) (BTree.leaf 6))) (BTree.node (BTree.node (BTree.leaf 4) (BTree.leaf 6)) (BTree.node (BTree.leaf 6) (BTree.leaf 9))))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 3))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 2)) (BTree.node (BTree.leaf 2) (BTree.leaf 5)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 3)) (BTree.node (BTree.leaf 2) (BTree.leaf 5))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 4)) (BTree.node (BTree.leaf 3) (BTree.leaf 7))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 2)) (BTree.node (BTree.leaf 3) (BTree.leaf 5))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 3)) (BTree.node (BTree.leaf 4) (BTree.leaf 7)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 3) (BTree.leaf 5)) (BTree.node (BTree.leaf 5) (BTree.leaf 8))) (BTree.node (BTree.node (BTree.leaf 3) (BTree.leaf 6)) (BTree.node (BTree.leaf 6) (BTree.leaf 10)))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 1) (BTree.leaf 3))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 3)) (BTree.node (BTree.leaf 3) (BTree.leaf 6)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 2) (BTree.leaf 4)) (BTree.node (BTree.leaf 3) (BTree.leaf 6))) (BTree.node (BTree.node (BTree.leaf 3) (BTree.leaf 6)) (BTree.node (BTree.leaf 5) (BTree.leaf 9))))) (BTree.node (BTree.node (BTree.node (BTree.node (BTree.leaf 2) (BTree.leaf 3)) (BTree.node (BTree.leaf 4) (BTree.leaf 6))) (BTree.node (BTree.node (BTree.leaf 3) (BTree.leaf 5)) (BTree.node (BTree.leaf 6) (BTree.leaf 9)))) (BTree.node (BTree.node (BTree.node (BTree.leaf 5) (BTree.leaf 7)) (BTree.node (BTree.leaf 7) (BTree.leaf 10))) (BTree.node (BTree.node (BTree.leaf 6) (BTree.leaf 9)) (BTree.node (BTree.leaf 9) (BTree.leaf 13)))))))

private def connFn (k : ℕ) : ℕ := btreeLookup connTree 7 k

private def eCountFast (k : ℕ) : ℕ := btreeLookup eCountTree 7 k

private def eCountMask (m : ℕ) : ℕ :=
  (weissEdges.filter fun e => m.testBit e.1.val && m.testBit e.2.val).length

private def firstBit (m : ℕ) : ℕ :=
  (List.range 7).find? (fun i => m.testBit i) |>.getD 0

private def sumSubmasks (sMask v0 : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => connFn acc * 2 ^ eCountFast (sMask - acc)
  | k + 1, acc =>
    if k = v0 then
      sumSubmasks sMask v0 k (acc + 2 ^ k)
    else if sMask.testBit k then
      sumSubmasks sMask v0 k acc + sumSubmasks sMask v0 k (acc + 2 ^ k)
    else
      sumSubmasks sMask v0 k acc

private def checkECount : ℕ → Bool
  | 0 => eCountFast 0 == eCountMask 0
  | k + 1 => (eCountFast (k + 1) == eCountMask (k + 1)) && checkECount k

private lemma checkECount_ok : checkECount 127 = true := by decide

private lemma checkECount_spec : ∀ n m : ℕ, m ≤ n → checkECount n = true → eCountFast m = eCountMask m := by
  intro n
  induction n with
  | zero =>
    intro m hm h
    have hm0 : m = 0 := by omega
    subst hm0
    simpa [checkECount] using h
  | succ n ih =>
    intro m hm h
    simp only [checkECount, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hmn : m = n + 1
    · subst hmn; exact h.1
    · exact ih m (by omega) h.2

private lemma eCountFast_eq (m : ℕ) (hm : m < 128) : eCountFast m = eCountMask m :=
  checkECount_spec 127 m (by omega) checkECount_ok

private def checkSum : ℕ → Bool
  | 0 => true
  | k + 1 => (sumSubmasks (k + 1) (firstBit (k + 1)) 7 0 == 2 ^ eCountFast (k + 1)) && checkSum k

private lemma checkSum_ok : checkSum 127 = true := by decide

private lemma checkSum_spec : ∀ n m : ℕ, 0 < m → m ≤ n → checkSum n = true →
    sumSubmasks m (firstBit m) 7 0 = 2 ^ eCountFast m := by
  intro n
  induction n with
  | zero =>
    intro m hm1 hm2 _
    omega
  | succ n ih =>
    intro m hm1 hm2 h
    simp only [checkSum, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hmn : m = n + 1
    · subst hmn; exact h.1
    · exact ih m hm1 (by omega) h.2

private lemma sumSubmasks_eq (m : ℕ) (hm0 : 0 < m) (hm1 : m < 128) :
    sumSubmasks m (firstBit m) 7 0 = 2 ^ eCountFast m :=
  checkSum_spec 127 m hm0 (by omega) checkSum_ok

private lemma connFn_full : connFn 127 = 4096 := by rfl

private def edgeAt (k : Fin 13) : Fin 7 × Fin 7 :=
  weissEdges.get ⟨k.val, k.isLt⟩

private lemma edgeAt_ne : ∀ k : Fin 13, (edgeAt k).1 ≠ (edgeAt k).2 := by decide

private lemma edgeAt_inj_pair :
    ∀ j k : Fin 13,
      ((edgeAt j).1 = (edgeAt k).1 ∧ (edgeAt j).2 = (edgeAt k).2) ∨
      ((edgeAt j).1 = (edgeAt k).2 ∧ (edgeAt j).2 = (edgeAt k).1) → j = k := by decide

private lemma mem_weissEdges_iff (x y : Fin 7) :
    (x, y) ∈ weissEdges ↔ ∃ k : Fin 13, edgeAt k = (x, y) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h
    exact ⟨⟨k.val, k.isLt⟩, hk⟩
  · rintro ⟨k, hk⟩
    rw [← hk]
    exact List.get_mem weissEdges ⟨k.val, k.isLt⟩

private def graphOf (B : Finset (Fin 13)) : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel (fun x y => ∃ k ∈ B, edgeAt k = (x, y))

private lemma graphOf_adj (B : Finset (Fin 13)) (x y : Fin 7) :
    (graphOf B).Adj x y ↔
      ∃ k ∈ B, ((edgeAt k).1 = x ∧ (edgeAt k).2 = y) ∨
               ((edgeAt k).1 = y ∧ (edgeAt k).2 = x) := by
  simp only [graphOf, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨k, hk, h1⟩ | ⟨k, hk, h2⟩⟩
    · exact ⟨k, hk, Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩⟩
    · exact ⟨k, hk, Or.inr ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩⟩
  · rintro ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨?_, Or.inl ⟨k, hk, Prod.ext h1 h2⟩⟩
      intro hxy
      exact edgeAt_ne k (h1.trans (hxy.trans h2.symm))
    · refine ⟨?_, Or.inr ⟨k, hk, Prod.ext h1 h2⟩⟩
      intro hxy
      exact edgeAt_ne k (h1.trans (hxy.symm.trans h2.symm))

private lemma graphOf_adj_edgeAt (B : Finset (Fin 13)) (k : Fin 13) :
    (graphOf B).Adj (edgeAt k).1 (edgeAt k).2 ↔ k ∈ B := by
  rw [graphOf_adj]
  constructor
  · rintro ⟨j, hj, h⟩
    have hjk := edgeAt_inj_pair j k h
    rwa [← hjk]
  · intro hk
    exact ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩

private lemma graphOf_le (B : Finset (Fin 13)) : graphOf B ≤ weissExample := by
  intro x y hxy
  rw [graphOf_adj] at hxy
  rcases hxy with ⟨k, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rw [weissExample, SimpleGraph.fromRel_adj]
    refine ⟨fun h => edgeAt_ne k (h1.trans (h.trans h2.symm)), Or.inl ?_⟩
    rw [mem_weissEdges_iff]
    exact ⟨k, Prod.ext h1 h2⟩
  · rw [weissExample, SimpleGraph.fromRel_adj]
    refine ⟨fun h => edgeAt_ne k (h1.trans (h.symm.trans h2.symm)), Or.inr ?_⟩
    rw [mem_weissEdges_iff]
    exact ⟨k, Prod.ext h1 h2⟩

private lemma graphOf_inj : Function.Injective graphOf := by
  intro B1 B2 h
  ext k
  rw [← graphOf_adj_edgeAt B1 k, ← graphOf_adj_edgeAt B2 k, h]

private lemma graphOf_surj (H : SimpleGraph (Fin 7)) (hH : H ≤ weissExample) :
    ∃ B : Finset (Fin 13), graphOf B = H := by
  classical
  refine ⟨Finset.univ.filter (fun k : Fin 13 => H.Adj (edgeAt k).1 (edgeAt k).2), ?_⟩
  ext x y
  rw [graphOf_adj]
  constructor
  · rintro ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [Finset.mem_filter] at hk
      rw [← h1, ← h2]
      exact hk.2
    · rw [Finset.mem_filter] at hk
      rw [← h1, ← h2]
      exact hk.2.symm
  · intro hxy
    have hw := hH hxy
    rw [weissExample, SimpleGraph.fromRel_adj] at hw
    rcases hw.2 with h1 | h2
    · rw [mem_weissEdges_iff] at h1
      rcases h1 with ⟨k, hk⟩
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩,
        Or.inl ⟨congrArg Prod.fst hk, congrArg Prod.snd hk⟩⟩
      rw [congrArg Prod.fst hk, congrArg Prod.snd hk]
      exact hxy
    · rw [mem_weissEdges_iff] at h2
      rcases h2 with ⟨k, hk⟩
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩,
        Or.inr ⟨congrArg Prod.fst hk, congrArg Prod.snd hk⟩⟩
      rw [congrArg Prod.fst hk, congrArg Prod.snd hk]
      exact hxy.symm

private def maskOf (S : Finset (Fin 7)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

private lemma maskOf_lt (S : Finset (Fin 7)) : maskOf S < 128 := by
  have hs := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i : Fin 7 => 2 ^ i.val)
  have hval : (∑ i : Fin 7, 2 ^ i.val) = 127 := by decide
  change (∑ i ∈ Finset.univ \ S, 2 ^ i.val) + maskOf S = ∑ i : Fin 7, 2 ^ i.val at hs
  omega

private lemma testBit_two_pow_add (a b i : ℕ) (hb : b.testBit a = false) :
    (2 ^ a + b).testBit i = (decide (a = i) || b.testBit i) := by
  have hdivmod : b = b % 2 ^ a + 2 ^ a * (b / 2 ^ a) := (Nat.mod_add_div b (2 ^ a)).symm
  have hrem : b % 2 ^ a < 2 ^ a := Nat.mod_lt b (Nat.two_pow_pos a)
  have hqeven : (b / 2 ^ a) % 2 = 0 := by
    have htb : b.testBit a = decide ((b / 2 ^ a) % 2 = 1) := by
      simp [Nat.testBit_eq_decide_div_mod_eq]
    rw [htb] at hb
    simp only [decide_eq_false_iff_not] at hb
    omega
  set r := b % 2 ^ a
  set q := (b / 2 ^ a) / 2
  have hq : b / 2 ^ a = 2 * q := by omega
  have hb_eq : b = r + 2 ^ a * (2 * q) := by rw [← hq]; exact hdivmod
  have hsum_eq : 2 ^ a + b = r + 2 ^ a * (2 * q + 1) := by
    rw [hb_eq, Nat.mul_add, Nat.mul_one]; omega
  rcases lt_trichotomy i a with hia | rfl | hai
  · have hpow : 2 ^ a = 2 ^ i * 2 ^ (a - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hia)]
    have hev : 2 ∣ 2 ^ (a - i) := by
      have hpos : 1 ≤ a - i := by omega
      rw [← Nat.add_sub_cancel' hpos, Nat.pow_add, Nat.pow_one]
      exact dvd_mul_right 2 _
    have hne : decide (a = i) = false := by
      simp [Nat.ne_of_gt hia]
    rw [hne, Bool.false_or]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : (2 ^ a + b) / 2 ^ i = b / 2 ^ i + 2 ^ (a - i) := by
      rw [hpow, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [h1]
    rcases hev with ⟨t, ht⟩
    rw [ht, Nat.add_mul_mod_self_left]
  · simp only [decide_true, Bool.true_or, Nat.testBit_eq_decide_div_mod_eq]
    rw [hsum_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
      Nat.div_eq_of_lt hrem, Nat.zero_add]
    simp
  · have hne : decide (a = i) = false := by
      simp [Nat.ne_of_lt hai]
    rw [hne, Bool.false_or]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ a * 2 ^ (i - a) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hai)]
    have hsub : 1 ≤ i - a := by omega
    have hpow2 : 2 ^ (i - a) = 2 * 2 ^ (i - a - 1) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hsub, Nat.pow_add, Nat.pow_one]
    rw [hsum_eq, hb_eq, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos a),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos a),
      Nat.div_eq_of_lt hrem, Nat.zero_add, Nat.zero_add]
    rw [hpow2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hd1 : (2 * q + 1) / 2 = q := by omega
    have hd2 : (2 * q) / 2 = q := by omega
    rw [hd1, hd2]

private lemma maskOf_testBit (S : Finset (Fin 7)) :
    ∀ i : Fin 7, (maskOf S).testBit i.val = true ↔ i ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i
    simp [maskOf]
  | @insert a s ha ih =>
    intro i
    have hsum : maskOf (insert a s) = 2 ^ a.val + maskOf s := by
      simp [maskOf, Finset.sum_insert ha]
    have hfalse : (maskOf s).testBit a.val = false := by
      cases htb : (maskOf s).testBit a.val
      · rfl
      · exfalso; exact ha ((ih a).mp htb)
    rw [hsum, testBit_two_pow_add a.val (maskOf s) i.val hfalse]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih i, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext h.symm)
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h

private lemma maskOf_pos (S : Finset (Fin 7)) (hS : S.Nonempty) : 0 < maskOf S := by
  rcases hS with ⟨a, ha⟩
  have hs := Finset.sum_sdiff (Finset.singleton_subset_iff.mpr ha) (f := fun i : Fin 7 => 2 ^ i.val)
  simp only [Finset.sum_singleton] at hs
  have h2 : 0 < 2 ^ a.val := Nat.two_pow_pos a.val
  change (∑ i ∈ S \ {a}, 2 ^ i.val) + 2 ^ a.val = maskOf S at hs
  omega

private lemma maskOf_sdiff {S T : Finset (Fin 7)} (hTS : T ⊆ S) :
    maskOf (S \ T) = maskOf S - maskOf T := by
  have h := Finset.sum_sdiff hTS (f := fun i : Fin 7 => 2 ^ i.val)
  change maskOf (S \ T) + maskOf T = maskOf S at h
  omega

private lemma firstBit_maskOf (S : Finset (Fin 7)) (hS : S.Nonempty) :
    firstBit (maskOf S) = (S.min' hS).val := by
  set v0 := S.min' hS
  have hv0 : (maskOf S).testBit v0.val = true := (maskOf_testBit S v0).mpr (Finset.min'_mem S hS)
  have hlt : ∀ j : ℕ, j < v0.val → (maskOf S).testBit j = false := by
    intro j hj
    have hj7 : j < 7 := lt_trans hj v0.isLt
    cases htb : (maskOf S).testBit j
    · rfl
    · exfalso
      have hmem : (⟨j, hj7⟩ : Fin 7) ∈ S := (maskOf_testBit S ⟨j, hj7⟩).mp htb
      have hle := Finset.min'_le S ⟨j, hj7⟩ hmem
      exact Nat.not_lt_of_ge hle hj
  have hfind : (List.range 7).find? (fun i => (maskOf S).testBit i) = some v0.val := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨hv0, List.range v0.val, (List.range (7 - v0.val - 1)).map (fun a => a + v0.val + 1), ?_, ?_⟩
    · have h7 : 7 = v0.val + (1 + (7 - v0.val - 1)) := by omega
      conv_lhs => rw [h7]
      rw [List.range_add, List.range_add]
      simp only [List.range_one, List.map_cons, List.map_map, Function.comp_def,
        List.cons_append, List.nil_append]
      congr 2
      apply List.map_congr_left
      intro a _
      omega
    · intro j hj
      rw [List.mem_range] at hj
      simp [hlt j hj]
  simp [firstBit, hfind]

private def edgesIn (S : Finset (Fin 7)) : Finset (Fin 13) :=
  Finset.univ.filter fun k : Fin 13 => (edgeAt k).1 ∈ S ∧ (edgeAt k).2 ∈ S

private lemma edgesIn_card (S : Finset (Fin 7)) :
    (edgesIn S).card = eCountFast (maskOf S) := by
  rw [eCountFast_eq (maskOf S) (maskOf_lt S)]
  simp only [eCountMask]
  have hlen : weissEdges.length = 13 := by decide
  have h1 : (edgesIn S).card =
      ((List.finRange 13).filter fun k : Fin 13 =>
        (maskOf S).testBit (edgeAt k).1.val && (maskOf S).testBit (edgeAt k).2.val).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 13).filter _)]
    congr 1
    ext k
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, List.mem_finRange, Bool.and_eq_true, maskOf_testBit]
  rw [h1]
  have hmap : weissEdges = (List.finRange 13).map edgeAt := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [edgeAt]
  conv_rhs => rw [hmap]
  rw [List.filter_map, List.length_map]
  rfl

private def isConnOn (S : Finset (Fin 7)) (B : Finset (Fin 13)) : Prop :=
  B ⊆ edgesIn S ∧ ∀ u ∈ S, ∀ v ∈ S, (graphOf B).Reachable u v

private noncomputable def connSet (S : Finset (Fin 7)) : Finset (Finset (Fin 13)) := by
  classical
  exact (edgesIn S).powerset.filter fun B => isConnOn S B

private lemma mem_connSet {S : Finset (Fin 7)} {B : Finset (Fin 13)} :
    B ∈ connSet S ↔ B ⊆ edgesIn S ∧ isConnOn S B := by
  classical
  simp [connSet]

private lemma walk_in_subset {S : Finset (Fin 7)} {B : Finset (Fin 13)} (hB : B ⊆ edgesIn S)
    {u v : Fin 7} (hu : u ∈ S) (w : (graphOf B).Walk u v) : v ∈ S := by
  induction w with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    apply ih
    rw [graphOf_adj] at hab
    rcases hab with ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hke := (Finset.mem_filter.mp (hB hk)).2
      rw [← h2]; exact hke.2
    · have hke := (Finset.mem_filter.mp (hB hk)).2
      rw [← h1]; exact hke.1

private lemma reachable_in_inter {S T : Finset (Fin 7)} {B : Finset (Fin 13)}
    (hB : B ⊆ edgesIn S) (v0 : Fin 7)
    (hT : ∀ x, x ∈ T ↔ x ∈ S ∧ (graphOf B).Reachable v0 x)
    {u v : Fin 7} (hu : u ∈ T) (w : (graphOf B).Walk u v) :
    (graphOf (B ∩ edgesIn T)).Reachable u v := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    have haT : a ∈ T := hu
    have haReach : (graphOf B).Reachable v0 a := ((hT a).mp haT).2
    have haS : a ∈ S := ((hT a).mp haT).1
    have hbS : b ∈ S := walk_in_subset hB haS (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)
    have hbReach : (graphOf B).Reachable v0 b := haReach.trans (SimpleGraph.Adj.reachable hab)
    have hbT : b ∈ T := (hT b).mpr ⟨hbS, hbReach⟩
    have hab' : (graphOf (B ∩ edgesIn T)).Adj a b := by
      rw [graphOf_adj] at hab ⊢
      rcases hab with ⟨k, hk, h⟩
      refine ⟨k, Finset.mem_inter.mpr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩⟩, h⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨haT, hbT⟩
      · rw [h1, h2]; exact ⟨hbT, haT⟩
    exact (SimpleGraph.Adj.reachable hab').trans (ih hbT)

private lemma reachable_mono {B1 B2 : Finset (Fin 13)} (h : B1 ⊆ B2) {u v : Fin 7}
    (hr : (graphOf B1).Reachable u v) : (graphOf B2).Reachable u v := by
  have hle : graphOf B1 ≤ graphOf B2 := by
    intro x y hxy
    rw [graphOf_adj] at hxy ⊢
    rcases hxy with ⟨k, hk, hpair⟩
    exact ⟨k, h hk, hpair⟩
  exact hr.map (SimpleGraph.Hom.ofLE hle)

private lemma no_cross_walk {T : Finset (Fin 7)} {B1 B2 : Finset (Fin 13)}
    (h1 : B1 ⊆ edgesIn T) (h2 : B2 ⊆ edgesIn (Finset.univ \ T))
    {u v : Fin 7} (hu : u ∈ T) (w : (graphOf (B1 ∪ B2)).Walk u v) : v ∈ T := by
  induction w with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    apply ih
    rw [graphOf_adj] at hab
    rcases hab with ⟨k, hk, hpair⟩
    rcases Finset.mem_union.mp hk with hk1 | hk2
    · have hke := (Finset.mem_filter.mp (h1 hk1)).2
      rcases hpair with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [← hb]; exact hke.2
      · rw [← hb]; exact hke.1
    · have hke := (Finset.mem_filter.mp (h2 hk2)).2
      rcases hpair with ⟨ha, _⟩ | ⟨_, ha⟩
      · rw [ha] at hke; exact absurd hu (Finset.mem_sdiff.mp hke.1).2
      · rw [ha] at hke; exact absurd hu (Finset.mem_sdiff.mp hke.2).2

private lemma partition_identity (S : Finset (Fin 7)) (hS : S.Nonempty) :
    2 ^ (edgesIn S).card =
      ∑ T ∈ S.powerset.filter (fun T => S.min' hS ∈ T),
        (connSet T).card * 2 ^ (edgesIn (S \ T)).card := by
  classical
  set v0 := S.min' hS
  set Ts := S.powerset.filter (fun T => v0 ∈ T)
  have hL : 2 ^ (edgesIn S).card = ((edgesIn S).powerset).card := by
    rw [Finset.card_powerset]
  rw [hL]
  have hR : ∑ T ∈ Ts, (connSet T).card * 2 ^ (edgesIn (S \ T)).card =
      (Ts.sigma fun T => connSet T ×ˢ (edgesIn (S \ T)).powerset).card := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.card_product, Finset.card_powerset]
  rw [hR]
  symm
  refine Finset.card_bij
    (fun (p : Σ _ : Finset (Fin 7), Finset (Fin 13) × Finset (Fin 13)) _ => p.2.1 ∪ p.2.2)
    ?_ ?_ ?_
  · rintro ⟨T, B1, B2⟩ hp
    rw [Finset.mem_sigma] at hp
    rcases hp with ⟨hT, hB⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [Finset.mem_product] at hB
    rw [Finset.mem_powerset]
    have hB1 : B1 ⊆ edgesIn S := by
      have hsub := (mem_connSet.mp hB.1).2.1
      intro k hk
      have hke := (Finset.mem_filter.mp (hsub hk)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hT.1 hke.1, hT.1 hke.2⟩
    have hB2 : B2 ⊆ edgesIn S := by
      have hsub := Finset.mem_powerset.mp hB.2
      intro k hk
      have hke := (Finset.mem_filter.mp (hsub hk)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_sdiff.mp hke.1).1, (Finset.mem_sdiff.mp hke.2).1⟩
    exact Finset.union_subset hB1 hB2
  · rintro ⟨T1, A1, A2⟩ hp1 ⟨T2, C1, C2⟩ hp2 heq
    rw [Finset.mem_sigma] at hp1 hp2
    have hT1 := Finset.mem_filter.mp hp1.1
    have hT2 := Finset.mem_filter.mp hp2.1
    have hA1 := (mem_connSet.mp (Finset.mem_product.mp hp1.2).1).2
    have hA2 := Finset.mem_powerset.mp (Finset.mem_product.mp hp1.2).2
    have hC1 := (mem_connSet.mp (Finset.mem_product.mp hp2.2).1).2
    have hC2 := Finset.mem_powerset.mp (Finset.mem_product.mp hp2.2).2
    have hreach1 : ∀ u, u ∈ T1 ↔ (graphOf (A1 ∪ A2)).Reachable v0 u := by
      intro u
      constructor
      · intro hu
        exact reachable_mono Finset.subset_union_left (hA1.2 v0 hT1.2 u hu)
      · intro hr
        rcases hr with ⟨w⟩
        have hA2' : A2 ⊆ edgesIn (Finset.univ \ T1) := by
          intro k hk
          have hke := (Finset.mem_filter.mp (hA2 hk)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hke.1).2⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hke.2).2⟩⟩
        exact no_cross_walk hA1.1 hA2' hT1.2 w
    have hreach2 : ∀ u, u ∈ T2 ↔ (graphOf (C1 ∪ C2)).Reachable v0 u := by
      intro u
      constructor
      · intro hu
        exact reachable_mono Finset.subset_union_left (hC1.2 v0 hT2.2 u hu)
      · intro hr
        rcases hr with ⟨w⟩
        have hC2' : C2 ⊆ edgesIn (Finset.univ \ T2) := by
          intro k hk
          have hke := (Finset.mem_filter.mp (hC2 hk)).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hke.1).2⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hke.2).2⟩⟩
        exact no_cross_walk hC1.1 hC2' hT2.2 w
    have hTeq : T1 = T2 := by
      ext u
      rw [hreach1 u, hreach2 u, heq]
    subst hTeq
    have hAC1 : A1 = C1 := by
      ext k
      constructor
      · intro hk
        have hmem : k ∈ C1 ∪ C2 := heq ▸ Finset.mem_union_left A2 hk
        rcases Finset.mem_union.mp hmem with hc1 | hc2
        · exact hc1
        · exfalso
          have h1 := (Finset.mem_filter.mp (hA1.1 hk)).2.1
          have h2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hC2 hc2)).2.1).2
          exact h2 h1
      · intro hk
        have hmem : k ∈ A1 ∪ A2 := heq.symm ▸ Finset.mem_union_left C2 hk
        rcases Finset.mem_union.mp hmem with ha1 | ha2
        · exact ha1
        · exfalso
          have h1 := (Finset.mem_filter.mp (hC1.1 hk)).2.1
          have h2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hA2 ha2)).2.1).2
          exact h2 h1
    have hAC2 : A2 = C2 := by
      ext k
      constructor
      · intro hk
        have hmem : k ∈ C1 ∪ C2 := heq ▸ Finset.mem_union_right A1 hk
        rcases Finset.mem_union.mp hmem with hc1 | hc2
        · exfalso
          have h1 := (Finset.mem_filter.mp (hC1.1 hc1)).2.1
          have h2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hA2 hk)).2.1).2
          exact h2 h1
        · exact hc2
      · intro hk
        have hmem : k ∈ A1 ∪ A2 := heq.symm ▸ Finset.mem_union_right C1 hk
        rcases Finset.mem_union.mp hmem with ha1 | ha2
        · exfalso
          have h1 := (Finset.mem_filter.mp (hA1.1 ha1)).2.1
          have h2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hC2 hk)).2.1).2
          exact h2 h1
        · exact ha2
    subst hAC1; subst hAC2; rfl
  · intro B hB
    rw [Finset.mem_powerset] at hB
    set T := S.filter fun u => (graphOf B).Reachable v0 u
    have hTdef : ∀ x, x ∈ T ↔ x ∈ S ∧ (graphOf B).Reachable v0 x := by
      intro x; simp [T]
    have hv0T : v0 ∈ T := (hTdef v0).mpr ⟨Finset.min'_mem S hS, SimpleGraph.Reachable.refl v0⟩
    have hTS : T ⊆ S := Finset.filter_subset _ S
    set B1 := B ∩ edgesIn T
    set B2 := B ∩ edgesIn (S \ T)
    refine ⟨⟨T, B1, B2⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTS, hv0T⟩, ?_⟩
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      rw [mem_connSet]
      refine ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_⟩
      intro u hu v hv
      have huR : (graphOf B1).Reachable v0 u := by
        rcases ((hTdef u).mp hu).2 with ⟨w⟩
        exact reachable_in_inter hB v0 hTdef hv0T w
      have hvR : (graphOf B1).Reachable v0 v := by
        rcases ((hTdef v).mp hv).2 with ⟨w⟩
        exact reachable_in_inter hB v0 hTdef hv0T w
      exact huR.symm.trans hvR
    · ext k
      simp only [B1, B2, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      · intro hk
        have hke := (Finset.mem_filter.mp (hB hk)).2
        have hadj : (graphOf B).Adj (edgeAt k).1 (edgeAt k).2 := (graphOf_adj_edgeAt B k).mpr hk
        by_cases h1 : (edgeAt k).1 ∈ T
        · have h2 : (edgeAt k).2 ∈ T :=
            (hTdef _).mpr ⟨hke.2, ((hTdef _).mp h1).2.trans (SimpleGraph.Adj.reachable hadj)⟩
          exact Or.inl ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1, h2⟩⟩
        · have h2 : (edgeAt k).2 ∉ T := by
            intro h2T
            exact h1 ((hTdef _).mpr ⟨hke.1, ((hTdef _).mp h2T).2.trans (SimpleGraph.Adj.reachable hadj.symm)⟩)
          exact Or.inr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ k,
            Finset.mem_sdiff.mpr ⟨hke.1, h1⟩, Finset.mem_sdiff.mpr ⟨hke.2, h2⟩⟩⟩

private def prefixSet (k : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter fun i : Fin 7 => i.val < k

private lemma sumSubmasks_spec (S : Finset (Fin 7)) (v0 : Fin 7) (hv0 : v0 ∈ S) :
    ∀ k : ℕ, k ≤ 7 → ∀ A : Finset (Fin 7),
      A ⊆ S → (∀ i ∈ A, k ≤ i.val) → (v0.val < k ∨ v0 ∈ A) →
      sumSubmasks (maskOf S) v0.val k (maskOf A) =
        ∑ T ∈ (S ∩ prefixSet k).powerset.filter (fun T => v0 ∈ T ∪ A),
          connFn (maskOf (T ∪ A)) * 2 ^ eCountFast (maskOf S - maskOf (T ∪ A)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ A _ _ hv0A
    have hv0in : v0 ∈ A := by
      rcases hv0A with h | h
      · omega
      · exact h
    have hpre : prefixSet 0 = ∅ := by
      ext i; simp [prefixSet]
    simp [sumSubmasks, hpre, hv0in]
  | succ k ih =>
    intro hk A hAS hAge hv0cond
    have hk7 : k < 7 := Nat.lt_of_succ_le hk
    set x : Fin 7 := ⟨k, hk7⟩
    have hxnotA : x ∉ A := by
      intro hxA
      have hle : k + 1 ≤ k := hAge x hxA
      omega
    have hpre : prefixSet (k + 1) = insert x (prefixSet k) := by
      ext i
      simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        by_cases h : i.val = k
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (by omega)
      · rintro (rfl | hi)
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt hi
    have hxnotPre : x ∉ prefixSet k := by
      simp [prefixSet, x]
    have hA'ge : ∀ i ∈ insert x A, k ≤ i.val := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiA
      · exact le_rfl
      · exact Nat.le_of_succ_le (hAge i hiA)
    have hAgek : ∀ i ∈ A, k ≤ i.val := fun i hi => Nat.le_of_succ_le (hAge i hi)
    have hmaskIns : maskOf (insert x A) = maskOf A + 2 ^ k := by
      simp [maskOf, Finset.sum_insert hxnotA, x, Nat.add_comm]
    simp only [sumSubmasks]
    by_cases hkv : k = v0.val
    · have hxv0 : x = v0 := Fin.ext hkv
      subst hxv0
      simp only [x, ↓reduceIte]
      rw [← hmaskIns]
      rw [ih (Nat.le_of_succ_le hk) (insert x A) (Finset.insert_subset hv0 hAS) hA'ge (Or.inr (Finset.mem_insert_self x A))]
      have hSint : S ∩ prefixSet (x.val + 1) = insert x (S ∩ prefixSet x.val) := by
        rw [hpre, Finset.inter_insert_of_mem hv0]
      rw [hSint]
      refine Finset.sum_bij (fun T _ => insert x T) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact ⟨Finset.insert_subset_insert x hT.1, Finset.mem_union_left A (Finset.mem_insert_self x T)⟩
      · intro T1 hT1 T2 hT2 heq
        have h1 : x ∉ T1 := fun h => hxnotPre (Finset.mem_inter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1) h)).2
        have h2 : x ∉ T2 := fun h => hxnotPre (Finset.mem_inter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1) h)).2
        ext i
        have := congrArg (i ∈ ·) heq
        simp only [Finset.mem_insert] at this
        by_cases hi : i = x
        · subst hi; simp [h1, h2]
        · simpa [hi] using this
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        have hxT : x ∈ T := by
          rcases Finset.mem_union.mp hT.2 with h | h
          · exact h
          · exact absurd h hxnotA
        refine ⟨T.erase x, ?_, Finset.insert_erase hxT⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, Finset.mem_union_right (T.erase x) (Finset.mem_insert_self x A)⟩
        intro i hi
        have hi' := hT.1 (Finset.mem_of_mem_erase hi)
        rcases Finset.mem_insert.mp hi' with rfl | hmem
        · exact absurd rfl (Finset.ne_of_mem_erase hi)
        · exact hmem
      · intro T _
        have hunion : T ∪ insert x A = insert x T ∪ A := by
          ext i; simp
        rw [hunion]
    · simp only [hkv, ↓reduceIte]
      have hv0next : v0.val < k ∨ v0 ∈ A := by
        rcases hv0cond with h | h
        · exact Or.inl (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Ne.symm hkv))
        · exact Or.inr h
      by_cases hxS : x ∈ S
      · have htb : (maskOf S).testBit k = true := (maskOf_testBit S x).mpr hxS
        simp only [htb, ↓reduceIte]
        rw [← hmaskIns]
        rw [ih (Nat.le_of_succ_le hk) A hAS hAgek hv0next]
        rw [ih (Nat.le_of_succ_le hk) (insert x A) (Finset.insert_subset hxS hAS) hA'ge
          (hv0next.imp id (fun h => Finset.mem_insert_of_mem h))]
        have hSint : S ∩ prefixSet (k + 1) = insert x (S ∩ prefixSet k) := by
          rw [hpre, Finset.inter_insert_of_mem hxS]
        rw [hSint]
        set F := (insert x (S ∩ prefixSet k)).powerset.filter (fun T => v0 ∈ T ∪ A)
        rw [← Finset.sum_filter_add_sum_filter_not F (fun T => x ∉ T)]
        congr 1
        · refine Finset.sum_bij (fun T _ => T) ?_ ?_ ?_ ?_
          · intro T hT
            rw [Finset.mem_filter]
            rw [Finset.mem_filter, Finset.mem_powerset] at hT
            have hxT : x ∉ T := fun h => hxnotPre (Finset.mem_inter.mp (hT.1 h)).2
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun i hi => Finset.mem_insert_of_mem (hT.1 hi)), hT.2⟩, hxT⟩
          · intro _ _ _ _ h; exact h
          · intro T hT
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hT
            refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hT.1.2⟩, rfl⟩
            intro i hi
            rcases Finset.mem_insert.mp (hT.1.1 hi) with rfl | hmem
            · exact absurd hi hT.2
            · exact hmem
          · intro _ _; rfl
        · refine Finset.sum_bij (fun T _ => insert x T) ?_ ?_ ?_ ?_
          · intro T hT
            rw [Finset.mem_filter, Finset.mem_powerset] at hT
            rw [Finset.mem_filter, not_not]
            have hv0' : v0 ∈ insert x T ∪ A := by
              have : T ∪ insert x A = insert x T ∪ A := by ext i; simp
              rw [← this]; exact hT.2
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_insert x hT.1), hv0'⟩,
              Finset.mem_insert_self x T⟩
          · intro T1 hT1 T2 hT2 heq
            have h1 : x ∉ T1 := fun h => hxnotPre (Finset.mem_inter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1) h)).2
            have h2 : x ∉ T2 := fun h => hxnotPre (Finset.mem_inter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1) h)).2
            ext i
            have := congrArg (i ∈ ·) heq
            simp only [Finset.mem_insert] at this
            by_cases hi : i = x
            · subst hi; simp [h1, h2]
            · simpa [hi] using this
          · intro T hT
            rw [Finset.mem_filter, not_not, Finset.mem_filter, Finset.mem_powerset] at hT
            refine ⟨T.erase x, ?_, Finset.insert_erase hT.2⟩
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨?_, ?_⟩
            · intro i hi
              rcases Finset.mem_insert.mp (hT.1.1 (Finset.mem_of_mem_erase hi)) with rfl | hmem
              · exact absurd rfl (Finset.ne_of_mem_erase hi)
              · exact hmem
            · have hunion : T.erase x ∪ insert x A = T ∪ A := by
                ext i
                by_cases hi : i = x
                · subst hi; simp [hT.2]
                · simp [hi]
              rw [hunion]; exact hT.1.2
          · intro T _
            have hunion : T ∪ insert x A = insert x T ∪ A := by ext i; simp
            rw [hunion]
      · have htb : (maskOf S).testBit k = false := by
          cases h : (maskOf S).testBit k
          · rfl
          · exfalso; exact hxS ((maskOf_testBit S x).mp h)
        simp only [htb, Bool.false_eq_true, ↓reduceIte]
        rw [ih (Nat.le_of_succ_le hk) A hAS hAgek hv0next]
        have hSint : S ∩ prefixSet (k + 1) = S ∩ prefixSet k := by
          rw [hpre, Finset.inter_insert_of_notMem hxS]
        rw [hSint]

private lemma connSet_card_eq (S : Finset (Fin 7)) (hS : S.Nonempty) :
    (connSet S).card = connFn (maskOf S) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    set v0 := S.min' hS
    have hv0S : v0 ∈ S := Finset.min'_mem S hS
    have hpart := partition_identity S hS
    rw [edgesIn_card S] at hpart
    have hsum1 := sumSubmasks_eq (maskOf S) (maskOf_pos S hS) (maskOf_lt S)
    rw [firstBit_maskOf S hS] at hsum1
    have hpre7 : prefixSet 7 = Finset.univ := by
      ext i; simp [prefixSet]
    have hspec := sumSubmasks_spec S v0 hv0S 7 le_rfl ∅ (Finset.empty_subset S)
      (by simp) (Or.inl v0.isLt)
    have hmaskEmpty0 : maskOf ∅ = 0 := rfl
    simp only [hpre7, Finset.inter_univ, hmaskEmpty0, Finset.union_empty] at hspec
    rw [hspec] at hsum1
    have hSmem : S ∈ S.powerset.filter (fun T => v0 ∈ T) := by
      simp [hv0S]
    rw [← Finset.add_sum_erase _ _ hSmem] at hpart hsum1
    have hSdiff : S \ S = ∅ := Finset.sdiff_self S
    have heEmpty : (edgesIn ∅).card = 0 := by
      simp [edgesIn]
    have hmaskEmpty : eCountFast 0 = 0 := by rfl
    simp only [hSdiff, heEmpty, Nat.pow_zero, Nat.mul_one, Nat.sub_self, hmaskEmpty] at hpart hsum1
    have hrest :
        ∑ T ∈ (S.powerset.filter (fun T => v0 ∈ T)).erase S,
          (connSet T).card * 2 ^ (edgesIn (S \ T)).card =
        ∑ T ∈ (S.powerset.filter (fun T => v0 ∈ T)).erase S,
          connFn (maskOf T) * 2 ^ eCountFast (maskOf S - maskOf T) := by
      apply Finset.sum_congr rfl
      intro T hT
      have hTne : T ≠ S := Finset.ne_of_mem_erase hT
      have hTf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hT)
      have hTS : T ⊆ S := Finset.mem_powerset.mp hTf.1
      have hTss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hTne⟩
      have hTcard : T.card < n := hcard ▸ Finset.card_lt_card hTss
      have hTnonempty : T.Nonempty := ⟨v0, hTf.2⟩
      rw [ih T.card hTcard T hTnonempty rfl]
      rw [edgesIn_card (S \ T), maskOf_sdiff hTS]
    rw [hrest] at hpart
    omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  constructor
  · have hbij : (weissConnectedSpanning weissExample).ncard = (connSet Finset.univ).card := by
      have hset : weissConnectedSpanning weissExample = graphOf '' (connSet Finset.univ : Set (Finset (Fin 13))) := by
        ext H
        simp only [weissConnectedSpanning, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
          mem_connSet, isConnOn]
        constructor
        · rintro ⟨hHle, hHconn⟩
          rcases graphOf_surj H hHle with ⟨B, rfl⟩
          refine ⟨B, ⟨?_, ?_, ?_⟩, rfl⟩
          · intro k _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, Finset.mem_univ _, Finset.mem_univ _⟩
          · intro k _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, Finset.mem_univ _, Finset.mem_univ _⟩
          · intro u _ v _
            exact hHconn.preconnected u v
        · rintro ⟨B, ⟨_, _, hreach⟩, rfl⟩
          refine ⟨graphOf_le B, ⟨fun u v => hreach u (Finset.mem_univ u) v (Finset.mem_univ v)⟩⟩
      rw [hset, Set.ncard_image_of_injective _ graphOf_inj, Set.ncard_coe_finset]
    rw [hbij, connSet_card_eq Finset.univ Finset.univ_nonempty]
    have hmask : maskOf Finset.univ = 127 := by decide
    rw [hmask, connFn_full]
  · have hset : weissSpanning weissExample = graphOf '' ((Finset.univ : Finset (Finset (Fin 13))) : Set (Finset (Fin 13))) := by
      ext H
      simp only [weissSpanning, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
      constructor
      · intro hH
        exact graphOf_surj H hH
      · rintro ⟨B, rfl⟩
        exact graphOf_le B
    rw [hset, Set.ncard_image_of_injective _ graphOf_inj, Set.ncard_coe_finset, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    rfl

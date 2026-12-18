import Target

private lemma be44_fst_pow {α β : Type*} [Monoid α] [Monoid β] (x : α × β) (n : ℕ) :
    (x ^ n).1 = x.1 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [pow_succ, ih]

private lemma be44_snd_pow {α β : Type*} [Monoid α] [Monoid β] (x : α × β) (n : ℕ) :
    (x ^ n).2 = x.2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [pow_succ, ih]

private def be44Admissible (a : AddMonoidAlgebra ℕ ℝ × ℕ) : Prop :=
  a.1 ≠ 0 ∧
  (∀ r : ℝ, a.1.coeff r = a.1.coeff (-r)) ∧
  a.2 ≤ a.1.coeff 0 ∧
  a.2 % 2 = a.1.coeff 0 % 2

private def be44Atom (a : AddMonoidAlgebra ℕ ℝ × ℕ) : Prop :=
  be44Admissible a ∧ a ≠ 1 ∧
  (∀ b c : AddMonoidAlgebra ℕ ℝ × ℕ,
    be44Admissible b → be44Admissible c → b * c = a → b = 1 ∨ c = 1)

private noncomputable def be44Orbit (h : ℝ) : AddMonoidAlgebra ℕ ℝ × ℕ :=
  (AddMonoidAlgebra.single h 1 + AddMonoidAlgebra.single (-h) 1, 0)

private noncomputable def be44Aug (f : AddMonoidAlgebra ℕ ℝ) : ℕ :=
  f.coeff.sum fun _ c => c

private lemma be44_coeff_single_finsupp (r : ℝ) (c : ℕ) :
    (AddMonoidAlgebra.single r c : AddMonoidAlgebra ℕ ℝ).coeff = Finsupp.single r c := by
  ext x
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma be44Aug_single (r : ℝ) (c : ℕ) :
    be44Aug (AddMonoidAlgebra.single r c : AddMonoidAlgebra ℕ ℝ) = c := by
  unfold be44Aug
  rw [be44_coeff_single_finsupp]
  exact Finsupp.sum_single_index rfl

private lemma be44Aug_one : be44Aug (1 : AddMonoidAlgebra ℕ ℝ) = 1 := by
  change be44Aug (AddMonoidAlgebra.single 0 1) = 1
  exact be44Aug_single 0 1

private lemma be44Aug_add (f g : AddMonoidAlgebra ℕ ℝ) :
    be44Aug (f + g) = be44Aug f + be44Aug g := by
  unfold be44Aug
  have h : (f + g).coeff = f.coeff + g.coeff := by ext r; simp
  rw [h]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma be44Aug_mul (f g : AddMonoidAlgebra ℕ ℝ) :
    be44Aug (f * g) = be44Aug f * be44Aug g := by
  unfold be44Aug
  let φ : AddMonoidAlgebra ℕ ℝ →ₐ[ℕ] ℕ := AddMonoidAlgebra.lift ℕ ℕ ℝ (1 : Multiplicative ℝ →* ℕ)
  have hφ : ∀ x : AddMonoidAlgebra ℕ ℝ, φ x = x.coeff.sum fun _ c => c := by
    intro x
    simp [φ, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  rw [← hφ, ← hφ, ← hφ, map_mul]

private lemma be44Aug_pow (f : AddMonoidAlgebra ℕ ℝ) (n : ℕ) :
    be44Aug (f ^ n) = (be44Aug f) ^ n := by
  induction n with
  | zero => simp [be44Aug_one]
  | succ k ih => rw [pow_succ, be44Aug_mul, ih, pow_succ]

private lemma be44Aug_prod (L : List (AddMonoidAlgebra ℕ ℝ × ℕ)) :
    be44Aug L.prod.1 = (L.map fun a => be44Aug a.1).prod := by
  induction L with
  | nil => simp [be44Aug_one]
  | cons a tl ih =>
    simp only [List.prod_cons, Prod.fst_mul, be44Aug_mul, List.map_cons, ih]

private lemma be44_coeff_le_aug (f : AddMonoidAlgebra ℕ ℝ) (r : ℝ) :
    f.coeff r ≤ be44Aug f := by
  unfold be44Aug Finsupp.sum
  by_cases hr : r ∈ f.coeff.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
  · have h0 : f.coeff r = 0 := Finsupp.notMem_support_iff.mp hr
    omega

private lemma be44_coeff_ne_zero_of_ne_zero {f : AddMonoidAlgebra ℕ ℝ} (hf : f ≠ 0) :
    f.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  intro h0
  apply hf
  ext r
  simp [h0]

private lemma be44_aug_ge_two {a : AddMonoidAlgebra ℕ ℝ × ℕ}
    (ha : be44Admissible a) (hne : a ≠ 1) : 2 ≤ be44Aug a.1 := by
  rcases ha with ⟨h1ne, hsym, hle, hmod⟩
  have hpos : 0 < be44Aug a.1 := by
    obtain ⟨r, hr⟩ := be44_coeff_ne_zero_of_ne_zero h1ne
    have hcr : 0 < a.1.coeff r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
    exact lt_of_lt_of_le hcr (be44_coeff_le_aug a.1 r)
  by_contra hlt
  have haug1 : be44Aug a.1 = 1 := by omega
  obtain ⟨r, hr⟩ := be44_coeff_ne_zero_of_ne_zero h1ne
  have hcr : a.1.coeff r = 1 := by
    have h1 : 0 < a.1.coeff r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
    have h2 : a.1.coeff r ≤ 1 := haug1 ▸ be44_coeff_le_aug a.1 r
    omega
  have hr0 : r = 0 := by
    by_contra hrne
    have hnr : -r ≠ r := by intro heq; apply hrne; linarith
    have hcnr : a.1.coeff (-r) = 1 := by rw [← hsym r, hcr]
    have hmem_nr : -r ∈ a.1.coeff.support := Finsupp.mem_support_iff.mpr (by omega)
    have hsum2 : a.1.coeff r + a.1.coeff (-r) ≤ be44Aug a.1 := by
      have hsub : ({r, -r} : Finset ℝ) ⊆ a.1.coeff.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => a.1.coeff x) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hnr.symm] at this
      exact this
    omega
  subst hr0
  have ha1 : a.1 = 1 := by
    ext x
    by_cases hx : x = 0
    · subst hx
      change a.1.coeff 0 = (AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra ℕ ℝ).coeff 0
      simp [hcr]
    · have hcx : a.1.coeff x = 0 := by
        by_contra hne0
        have hmx : x ∈ a.1.coeff.support := Finsupp.mem_support_iff.mpr hne0
        have hsub : ({0, x} : Finset ℝ) ⊆ a.1.coeff.support := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => a.1.coeff x) hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hx)] at this
        have : 1 ≤ a.1.coeff x := Nat.pos_of_ne_zero hne0
        have haug1' : (Finset.sum a.1.coeff.support fun i => a.1.coeff i) = 1 := haug1
        omega
      change a.1.coeff x = (AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra ℕ ℝ).coeff x
      simp [hcx, Ne.symm hx]
  have ha2 : a.2 = 1 := by
    rw [hcr] at hle hmod
    omega
  exact hne (Prod.ext ha1 ha2)

private lemma be44_coeff_mul_eq_sum (f g : AddMonoidAlgebra ℕ ℝ) (m : ℝ) :
    (f * g).coeff m =
      ((f.coeff.support ×ˢ g.coeff.support).filter fun p => p.1 + p.2 = m).sum
        fun p => f.coeff p.1 * g.coeff p.2 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  rw [← Finset.sum_product', Finset.sum_filter]

private lemma be44_sym_mul {f g : AddMonoidAlgebra ℕ ℝ}
    (hf : ∀ r, f.coeff r = f.coeff (-r))
    (hg : ∀ r, g.coeff r = g.coeff (-r)) :
    ∀ r, (f * g).coeff r = (f * g).coeff (-r) := by
  intro r
  rw [be44_coeff_mul_eq_sum, be44_coeff_mul_eq_sum]
  refine Finset.sum_bij (fun p _ => (-p.1, -p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff] at hp ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hf p.1]; exact hp.1.1
    · rw [← hg p.2]; exact hp.1.2
    · linarith [hp.2]
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq, neg_inj] at heq
    exact Prod.ext heq.1 heq.2
  · intro q hq
    refine ⟨(-q.1, -q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff] at hq ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hf q.1]; exact hq.1.1
    · rw [← hg q.2]; exact hq.1.2
    · linarith [hq.2]
  · intro p _
    rw [hf p.1, hg p.2]

private lemma be44_sym_pow {f : AddMonoidAlgebra ℕ ℝ}
    (hf : ∀ r, f.coeff r = f.coeff (-r)) (n : ℕ) :
    ∀ r, (f ^ n).coeff r = (f ^ n).coeff (-r) := by
  induction n with
  | zero =>
    intro r
    change (AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra ℕ ℝ).coeff r =
      (AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra ℕ ℝ).coeff (-r)
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    grind
  | succ k ih =>
    rw [pow_succ]
    exact be44_sym_mul ih hf

private lemma be44_orbit_aug (h : ℝ) : be44Aug (be44Orbit h).1 = 2 := by
  unfold be44Orbit
  rw [be44Aug_add, be44Aug_single, be44Aug_single]

private lemma be44_orbit_admissible (h : ℝ) (hh : 0 < h) :
    be44Admissible (be44Orbit h) := by
  refine ⟨?_, ?_, Nat.zero_le _, ?_⟩
  · intro h0
    have := be44_orbit_aug h
    rw [h0] at this
    simp [be44Aug] at this
  · intro r
    simp only [be44Orbit, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply]
    grind
  · simp only [be44Orbit, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single]
    have h1 : h ≠ 0 := ne_of_gt hh
    have h2 : -h ≠ 0 := by linarith
    simp [h1, h2]

private lemma be44_orbit_atom (h : ℝ) (hh : 0 < h) : be44Atom (be44Orbit h) := by
  refine ⟨be44_orbit_admissible h hh, ?_, ?_⟩
  · intro h1
    have := congrArg Prod.snd h1
    simp [be44Orbit] at this
  · intro b c hb hc hbc
    have haug : be44Aug b.1 * be44Aug c.1 = 2 := by
      have := congrArg (fun x => be44Aug x.1) hbc
      rw [Prod.fst_mul, be44Aug_mul, be44_orbit_aug] at this
      exact this
    by_cases hb1 : b = 1
    · exact Or.inl hb1
    · by_cases hc1 : c = 1
      · exact Or.inr hc1
      · have h2b := be44_aug_ge_two hb hb1
        have h2c := be44_aug_ge_two hc hc1
        nlinarith

private lemma be44_orbit_pow_eq (h : ℝ) (m : ℕ) :
    (be44Orbit h).1 ^ m =
      Finset.sum (Finset.range (m + 1)) fun i =>
        AddMonoidAlgebra.single (((2 * (i : ℤ) - (m : ℤ)) : ℝ) * h) (Nat.choose m i) := by
  unfold be44Orbit
  dsimp only
  rw [add_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, one_pow, one_mul]
  have hcast : (Nat.choose m i : AddMonoidAlgebra ℕ ℝ) =
      AddMonoidAlgebra.single 0 (Nat.choose m i) := by
    ext r; simp [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_natCast]
  rw [hcast, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  congr 1
  simp only [nsmul_eq_mul, mul_neg]
  push_cast [him]
  ring

private lemma be44_orbit_pow_coeff (h : ℝ) (hh : 0 < h) (m : ℕ) (r : ℝ) :
    ((be44Orbit h).1 ^ m).coeff r =
      Finset.sum (Finset.range (m + 1)) fun i =>
        if ((2 * (i : ℤ) - (m : ℤ)) : ℝ) * h = r then Nat.choose m i else 0 := by
  classical
  rw [be44_orbit_pow_eq]
  have hsum : ∀ (S : Finset ℕ) (F : ℕ → AddMonoidAlgebra ℕ ℝ),
      (S.sum F).coeff r = S.sum fun i => (F i).coeff r := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma be44_orbit_even_pow_coeff_idx (h : ℝ) (hh : 0 < h) (k i : ℕ) (hi : i ≤ 2 * k) :
    ((be44Orbit h).1 ^ (2 * k)).coeff (((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) * h) =
      Nat.choose (2 * k) i := by
  rw [be44_orbit_pow_coeff h hh (2 * k)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    rw [if_neg]
    intro heq
    have hmul : ((2 * (j : ℤ) - (2 * k : ℤ)) : ℝ) = ((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) :=
      mul_right_cancel₀ (ne_of_gt hh) heq
    have hmul' : (2 * (j : ℝ) - 2 * (k : ℝ)) = (2 * (i : ℝ) - 2 * (k : ℝ)) := by
      simpa using hmul
    have : (j : ℝ) = (i : ℝ) := by linarith
    exact hne (Nat.cast_injective this)
  · intro hni
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hni

private lemma be44_orbit_even_pow_coeff_zero (h : ℝ) (hh : 0 < h) (k : ℕ) :
    ((be44Orbit h).1 ^ (2 * k)).coeff 0 = Nat.choose (2 * k) k := by
  have := be44_orbit_even_pow_coeff_idx h hh k k (by omega)
  have hz : ((2 * (k : ℤ) - (2 * k : ℤ)) : ℝ) * h = 0 := by push_cast; ring
  rw [hz] at this
  exact this

private lemma be44_orbit_even_pow_supp (h : ℝ) (hh : 0 < h) (k : ℕ) {r : ℝ}
    (hr : ((be44Orbit h).1 ^ (2 * k)).coeff r ≠ 0) :
    ∃ i ≤ 2 * k, r = ((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) * h := by
  rw [be44_orbit_pow_coeff h hh (2 * k) r] at hr
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  split_ifs at hne with heq
  · exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), heq.symm⟩
  · exact absurd rfl hne

private noncomputable def be44EvenAtom (h : ℝ) (k : ℕ) : AddMonoidAlgebra ℕ ℝ × ℕ :=
  ((be44Orbit h).1 ^ (2 * k), ((be44Orbit h).1 ^ (2 * k)).coeff 0)

private noncomputable def be44ToPoly (h : ℝ) (k : ℕ) (f : AddMonoidAlgebra ℕ ℝ) : Polynomial ℚ :=
  Finset.sum (Finset.range (2 * k + 1)) fun i =>
    Polynomial.C ((f.coeff (((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) * h) : ℕ) : ℚ) *
      Polynomial.X ^ i

private lemma be44ToPoly_coeff (h : ℝ) (k : ℕ) (f : AddMonoidAlgebra ℕ ℝ) (i : ℕ) :
    (be44ToPoly h k f).coeff i =
      if i ≤ 2 * k then (f.coeff (((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) * h) : ℚ) else 0 := by
  unfold be44ToPoly
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i ≤ 2 * k
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hni; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hni
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro j hj
    have hlt : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : i ≠ j := by omega
    simp [hne]

private lemma be44_poly_dvd_X_pow_mul_X_add_one_pow {P : Polynomial ℚ} {a b : ℕ}
    (hP : P ≠ 0) (hdvd : P ∣ Polynomial.X ^ a * (Polynomial.X + 1) ^ b) :
    ∃ (u : ℚ) (p r : ℕ), u ≠ 0 ∧ p ≤ a ∧ r ≤ b ∧
      P = Polynomial.C u * Polynomial.X ^ p * (Polynomial.X + 1) ^ r := by
  induction a generalizing P with
  | zero =>
    simp only [pow_zero, one_mul] at hdvd
    have hprime : Prime (Polynomial.X + 1 : Polynomial ℚ) := by
      have hirr : Irreducible (Polynomial.X + 1 : Polynomial ℚ) :=
        Polynomial.irreducible_of_degree_eq_one (by compute_degree!)
      exact hirr.prime
    obtain ⟨r, hr, hassoc⟩ := (dvd_prime_pow hprime b).mp hdvd
    obtain ⟨u, hu⟩ := hassoc
    have hu_inv : P = ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) * (Polynomial.X + 1) ^ r := by
      rw [← hu, mul_comm P (u : Polynomial ℚ), ← mul_assoc, Units.inv_mul, one_mul]
    have hu_nz : ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) ≠ 0 := u⁻¹.ne_zero
    have hdeg : ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit u⁻¹.isUnit
    have hu_eq : ((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) =
        Polynomial.C (((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc_nz : (((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ).coeff 0) ≠ 0 := by
      intro hc0
      rw [hc0, map_zero] at hu_eq
      exact hu_nz hu_eq
    refine ⟨(((u⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ).coeff 0), 0, r, hc_nz, le_rfl, hr, ?_⟩
    rw [pow_zero, mul_one, ← hu_eq]
    exact hu_inv
  | succ a ih =>
    by_cases hX : (Polynomial.X : Polynomial ℚ) ∣ P
    · obtain ⟨Q, rfl⟩ := hX
      have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
      have hdvd' : Q ∣ Polynomial.X ^ a * (Polynomial.X + 1) ^ b := by
        rw [pow_succ', mul_assoc] at hdvd
        exact (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hdvd
      obtain ⟨u, p, r, hu, hp, hr, hQeq⟩ := ih hQ hdvd'
      refine ⟨u, p + 1, r, hu, Nat.succ_le_succ hp, hr, ?_⟩
      rw [hQeq, pow_succ']
      ring
    · have hcop : IsCoprime (Polynomial.X : Polynomial ℚ) P :=
        (Polynomial.prime_X.irreducible.coprime_iff_not_dvd).mpr hX
      have hdvd' : P ∣ Polynomial.X ^ a * (Polynomial.X + 1) ^ b := by
        rw [pow_succ', mul_assoc] at hdvd
        exact hcop.symm.dvd_of_dvd_mul_left hdvd
      obtain ⟨u, p, r, hu, hp, hr, hPeq⟩ := ih hP hdvd'
      exact ⟨u, p, r, hu, Nat.le_succ_of_le hp, hr, hPeq⟩

private lemma be44_coeff_mul_single_zero (f : AddMonoidAlgebra ℕ ℝ) (n : ℕ) (r : ℝ) :
    (f * AddMonoidAlgebra.single 0 n).coeff r = f.coeff r * n := by
  classical
  rw [be44_coeff_mul_eq_sum]
  by_cases hn : n = 0
  · subst hn
    simp [AddMonoidAlgebra.single_zero]
  · by_cases hr : r ∈ f.coeff.support
    · rw [Finset.sum_eq_single (r, (0 : ℝ))]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro p hp hne
        simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hp
        have hp2 : p.2 = 0 := by
          by_contra h2
          exact hp.1.2 (if_neg (Ne.symm h2))
        have hp1 : p.1 = r := by linarith [hp.2]
        exact absurd (Prod.ext hp1 hp2) hne
      · intro hni
        exfalso; apply hni
        simp [Finsupp.mem_support_iff, Finsupp.mem_support_iff.mp hr,
          AddMonoidAlgebra.coeff_single, hn]
    · have h0 : f.coeff r = 0 := Finsupp.notMem_support_iff.mp hr
      rw [h0, zero_mul]
      apply Finset.sum_eq_zero
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hp
      have hp2 : p.2 = 0 := by
        by_contra h2
        exact hp.1.2 (if_neg (Ne.symm h2))
      have hp1 : p.1 = r := by linarith [hp.2]
      exact absurd (Finsupp.notMem_support_iff.mp hr) (hp1 ▸ hp.1.1)

private lemma be44_even_atom (h : ℝ) (hh : 0 < h) (k : ℕ) (hk : 1 ≤ k) :
    be44Atom (be44EvenAtom h k) := by
  classical
  have hadm : be44Admissible (be44EvenAtom h k) := by
    refine ⟨?_, ?_, le_rfl, rfl⟩
    · intro h0
      have haug : be44Aug ((be44Orbit h).1 ^ (2 * k)) = 2 ^ (2 * k) := by
        rw [be44Aug_pow, be44_orbit_aug]
      change (be44Orbit h).1 ^ (2 * k) = 0 at h0
      rw [h0] at haug
      have h0' : (0 : ℕ) = 2 ^ (2 * k) := by simpa [be44Aug] using haug
      have hpos : 0 < 2 ^ (2 * k) := by positivity
      omega
    · exact be44_sym_pow (be44_orbit_admissible h hh).2.1 (2 * k)
  refine ⟨hadm, ?_, ?_⟩
  · intro h1
    have haug : be44Aug ((be44Orbit h).1 ^ (2 * k)) = 2 ^ (2 * k) := by
      rw [be44Aug_pow, be44_orbit_aug]
    have h1' := congrArg (fun x => be44Aug x.1) h1
    simp only [be44EvenAtom, Prod.fst_one, be44Aug_one] at h1'
    rw [haug] at h1'
    have h4 : 4 ≤ 2 ^ (2 * k) := by
      have : 2 ^ 2 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  · intro c d hc hd hcd
    have hmul1 : c.1 * d.1 = (be44Orbit h).1 ^ (2 * k) := congrArg Prod.fst hcd
    have hmul2 : c.2 * d.2 = ((be44Orbit h).1 ^ (2 * k)).coeff 0 := congrArg Prod.snd hcd
    have hchoose_pos : 0 < Nat.choose (2 * k) k := Nat.choose_pos (by omega)
    have hb0_pos : 0 < ((be44Orbit h).1 ^ (2 * k)).coeff 0 := by
      rw [be44_orbit_even_pow_coeff_zero h hh k]; exact hchoose_pos
    have hc2_pos : 0 < c.2 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hmul2; omega)
    have hd2_pos : 0 < d.2 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul2; omega)
    have hc0_pos : 0 < c.1.coeff 0 := lt_of_lt_of_le hc2_pos hc.2.2.1
    have hd0_pos : 0 < d.1.coeff 0 := lt_of_lt_of_le hd2_pos hd.2.2.1
    have hdisj : ∀ r : ℝ, r ≠ 0 → c.1.coeff r = 0 ∨ d.1.coeff r = 0 := by
      intro r hr
      by_contra hboth
      push_neg at hboth
      have hcr_pos : 0 < c.1.coeff r := Nat.pos_of_ne_zero hboth.1
      have hdnr_pos : 0 < d.1.coeff (-r) := by
        rw [← hd.2.1 r]; exact Nat.pos_of_ne_zero hboth.2
      have hprod_ge : c.1.coeff 0 * d.1.coeff 0 + c.1.coeff r * d.1.coeff (-r) ≤
          (c.1 * d.1).coeff 0 := by
        rw [be44_coeff_mul_eq_sum]
        let S := Finset.filter (fun p : ℝ × ℝ => p.1 + p.2 = 0)
          (c.1.coeff.support ×ˢ d.1.coeff.support)
        have h00 : ((0 : ℝ), (0 : ℝ)) ∈ S := by
          simp [S, Finsupp.mem_support_iff, ne_of_gt hc0_pos, ne_of_gt hd0_pos]
        have hrnr : (r, -r) ∈ S := by
          simp [S, Finsupp.mem_support_iff, ne_of_gt hcr_pos, ne_of_gt hdnr_pos]
        have hne_pair : ((0 : ℝ), (0 : ℝ)) ≠ (r, -r) := by
          intro heq; exact hr (congrArg Prod.fst heq).symm
        have hsub : ({((0 : ℝ), (0 : ℝ)), (r, -r)} : Finset (ℝ × ℝ)) ⊆ S := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> assumption
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℝ × ℝ => c.1.coeff p.1 * d.1.coeff p.2) hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hne_pair] at this
        exact this
      have hle_prod : c.2 * d.2 ≤ c.1.coeff 0 * d.1.coeff 0 :=
        Nat.mul_le_mul hc.2.2.1 hd.2.2.1
      have hpos_extra : 0 < c.1.coeff r * d.1.coeff (-r) := Nat.mul_pos hcr_pos hdnr_pos
      rw [hmul1] at hprod_ge
      omega
    have hsupp_c : ∀ r : ℝ, c.1.coeff r ≠ 0 →
        ∃ i ≤ 2 * k, r = ((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) * h := by
      intro r hr
      apply be44_orbit_even_pow_supp h hh k
      rw [← hmul1]
      have hge : c.1.coeff r * d.1.coeff 0 ≤ (c.1 * d.1).coeff r := by
        rw [be44_coeff_mul_eq_sum]
        have hmem : (r, (0 : ℝ)) ∈ Finset.filter (fun p : ℝ × ℝ => p.1 + p.2 = r)
            (c.1.coeff.support ×ˢ d.1.coeff.support) := by
          simp [Finsupp.mem_support_iff, hr, ne_of_gt hd0_pos]
        exact Finset.single_le_sum (f := fun p : ℝ × ℝ => c.1.coeff p.1 * d.1.coeff p.2) (fun _ _ => Nat.zero_le _) hmem
      have : 0 < c.1.coeff r * d.1.coeff 0 := Nat.mul_pos (Nat.pos_of_ne_zero hr) hd0_pos
      omega
    have hsupp_d : ∀ r : ℝ, d.1.coeff r ≠ 0 →
        ∃ j ≤ 2 * k, r = ((2 * (j : ℤ) - (2 * k : ℤ)) : ℝ) * h := by
      intro r hr
      apply be44_orbit_even_pow_supp h hh k
      rw [← hmul1]
      have hge : c.1.coeff 0 * d.1.coeff r ≤ (c.1 * d.1).coeff r := by
        rw [be44_coeff_mul_eq_sum]
        have hmem : ((0 : ℝ), r) ∈ Finset.filter (fun p : ℝ × ℝ => p.1 + p.2 = r)
            (c.1.coeff.support ×ˢ d.1.coeff.support) := by
          simp [Finsupp.mem_support_iff, hr, ne_of_gt hc0_pos]
        exact Finset.single_le_sum (f := fun p : ℝ × ℝ => c.1.coeff p.1 * d.1.coeff p.2) (fun _ _ => Nat.zero_le _) hmem
      have : 0 < c.1.coeff 0 * d.1.coeff r := Nat.mul_pos hc0_pos (Nat.pos_of_ne_zero hr)
      omega
    have hpoly_mul : be44ToPoly h k c.1 * be44ToPoly h k d.1 =
        Polynomial.X ^ k * (Polynomial.X + 1) ^ (2 * k) := by
      ext m
      rw [Polynomial.coeff_mul, Polynomial.coeff_X_pow_mul']
      have hsum_eq :
          (Finset.HasAntidiagonal.antidiagonal m).sum (fun p => (be44ToPoly h k c.1).coeff p.1 * (be44ToPoly h k d.1).coeff p.2) =
            (((c.1 * d.1).coeff (((2 * (m : ℤ) - (4 * k : ℤ)) : ℝ) * h) : ℕ) : ℚ) := by
        rw [be44_coeff_mul_eq_sum]
        push_cast
        have hfilt :
            (Finset.HasAntidiagonal.antidiagonal m).sum (fun p => (be44ToPoly h k c.1).coeff p.1 * (be44ToPoly h k d.1).coeff p.2) =
            ((Finset.HasAntidiagonal.antidiagonal m).filter (fun p => p.1 ≤ 2 * k ∧ p.2 ≤ 2 * k)).sum
              (fun p => (c.1.coeff (((2 * (p.1 : ℤ) - (2 * k : ℤ)) : ℝ) * h) : ℚ) *
                (d.1.coeff (((2 * (p.2 : ℤ) - (2 * k : ℤ)) : ℝ) * h) : ℚ)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [be44ToPoly_coeff, be44ToPoly_coeff]
          by_cases h1 : p.1 ≤ 2 * k <;> by_cases h2 : p.2 ≤ 2 * k <;> simp [h1, h2]
        rw [hfilt]
        refine Finset.sum_bij_ne_zero
          (fun p _ _ => (((2 * (p.1 : ℤ) - (2 * k : ℤ)) : ℝ) * h,
            ((2 * (p.2 : ℤ) - (2 * k : ℤ)) : ℝ) * h)) ?_ ?_ ?_ ?_
        · intro p hp hnz
          simp only [Finset.mem_filter] at hp
          have hp_eq : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp.1
          simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff]
          have h1nz : c.1.coeff (((2 * (p.1 : ℤ) - (2 * k : ℤ)) : ℝ) * h) ≠ 0 := by
            intro h0; rw [h0] at hnz; simp at hnz
          have h2nz : d.1.coeff (((2 * (p.2 : ℤ) - (2 * k : ℤ)) : ℝ) * h) ≠ 0 := by
            intro h0; rw [h0] at hnz; simp at hnz
          refine ⟨⟨h1nz, h2nz⟩, ?_⟩
          have hm : (p.1 : ℝ) + (p.2 : ℝ) = (m : ℝ) := by exact_mod_cast hp_eq
          push_cast; rw [← hm]; ring
        · intro p₁ _ _ p₂ _ _ heq
          simp only [Prod.mk.injEq] at heq
          have h1 : ((2 * (p₁.1 : ℤ) - (2 * k : ℤ)) : ℝ) = ((2 * (p₂.1 : ℤ) - (2 * k : ℤ)) : ℝ) :=
            mul_right_cancel₀ (ne_of_gt hh) heq.1
          have h2 : ((2 * (p₁.2 : ℤ) - (2 * k : ℤ)) : ℝ) = ((2 * (p₂.2 : ℤ) - (2 * k : ℤ)) : ℝ) :=
            mul_right_cancel₀ (ne_of_gt hh) heq.2
          have h1' : 2 * (p₁.1 : ℝ) - 2 * (k : ℝ) = 2 * (p₂.1 : ℝ) - 2 * (k : ℝ) := by simpa using h1
          have h2' : 2 * (p₁.2 : ℝ) - 2 * (k : ℝ) = 2 * (p₂.2 : ℝ) - 2 * (k : ℝ) := by simpa using h2
          have e1 : p₁.1 = p₂.1 := Nat.cast_injective (by linarith : (p₁.1 : ℝ) = (p₂.1 : ℝ))
          have e2 : p₁.2 = p₂.2 := Nat.cast_injective (by linarith : (p₁.2 : ℝ) = (p₂.2 : ℝ))
          exact Prod.ext e1 e2
        · intro q hq hnz
          simp only [Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff] at hq
          obtain ⟨i, hi, hqi⟩ := hsupp_c q.1 hq.1.1
          obtain ⟨j, hj, hqj⟩ := hsupp_d q.2 hq.1.2
          refine ⟨(i, j), ?_, ?_, Prod.ext hqi.symm hqj.symm⟩
          · simp only [Finset.mem_filter]
            refine ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, hi, hj⟩
            have hsum_r : ((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) * h +
                ((2 * (j : ℤ) - (2 * k : ℤ)) : ℝ) * h =
                ((2 * (m : ℤ) - (4 * k : ℤ)) : ℝ) * h := by
              rw [← hqi, ← hqj]; simpa using hq.2
            have hsum_c : ((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) + ((2 * (j : ℤ) - (2 * k : ℤ)) : ℝ) =
                ((2 * (m : ℤ) - (4 * k : ℤ)) : ℝ) := by
              apply mul_right_cancel₀ (ne_of_gt hh)
              linarith
            have : (i : ℝ) + (j : ℝ) = (m : ℝ) := by push_cast at hsum_c; linarith
            exact_mod_cast this
          · rw [← hqi, ← hqj]; exact hnz
        · intro p _ _; rfl
      rw [hsum_eq, hmul1]
      by_cases hmk : k ≤ m
      · rw [if_pos hmk]
        have hrhs : ((Polynomial.X + 1 : Polynomial ℚ) ^ (2 * k)).coeff (m - k) =
            (Nat.choose (2 * k) (m - k) : ℚ) := by
          rw [add_comm, Polynomial.coeff_one_add_X_pow]
        rw [hrhs]
        by_cases hm3k : m ≤ 3 * k
        · have hi : m - k ≤ 2 * k := by omega
          have heq := be44_orbit_even_pow_coeff_idx h hh k (m - k) hi
          have harg : ((2 * ((m - k : ℕ) : ℤ) - (2 * k : ℤ)) : ℝ) * h =
              ((2 * (m : ℤ) - (4 * k : ℤ)) : ℝ) * h := by
            push_cast [hmk]; ring
          rw [harg] at heq
          exact_mod_cast heq
        · have hch0 : Nat.choose (2 * k) (m - k) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          rw [hch0, Nat.cast_zero]
          have hcz : ((be44Orbit h).1 ^ (2 * k)).coeff (((2 * (m : ℤ) - (4 * k : ℤ)) : ℝ) * h) = 0 := by
            by_contra hne0
            obtain ⟨i, hi, heq⟩ := be44_orbit_even_pow_supp h hh k hne0
            have hlin : ((2 * (m : ℤ) - (4 * k : ℤ)) : ℝ) = ((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) :=
              mul_right_cancel₀ (ne_of_gt hh) heq
            have : (m : ℝ) = (i : ℝ) + (k : ℝ) := by push_cast at hlin; linarith
            have hm_eq : m = i + k := by exact_mod_cast this
            omega
          exact_mod_cast hcz
      · rw [if_neg hmk]
        have hcz : ((be44Orbit h).1 ^ (2 * k)).coeff (((2 * (m : ℤ) - (4 * k : ℤ)) : ℝ) * h) = 0 := by
          by_contra hne0
          obtain ⟨i, hi, heq⟩ := be44_orbit_even_pow_supp h hh k hne0
          have hlin : ((2 * (m : ℤ) - (4 * k : ℤ)) : ℝ) = ((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) :=
            mul_right_cancel₀ (ne_of_gt hh) heq
          have : (m : ℝ) = (i : ℝ) + (k : ℝ) := by push_cast at hlin; linarith
          have hm_eq : m = i + k := by exact_mod_cast this
          omega
        exact_mod_cast hcz
    have hPc_ne : be44ToPoly h k c.1 ≠ 0 := by
      intro h0
      have := congrArg (fun P => Polynomial.coeff P k) h0
      rw [be44ToPoly_coeff, if_pos (by omega), Polynomial.coeff_zero] at this
      have hz : ((2 * (k : ℤ) - (2 * k : ℤ)) : ℝ) * h = 0 := by push_cast; ring
      rw [hz] at this
      have : c.1.coeff 0 = 0 := by exact_mod_cast this
      omega
    have hPd_ne : be44ToPoly h k d.1 ≠ 0 := by
      intro h0
      have := congrArg (fun P => Polynomial.coeff P k) h0
      rw [be44ToPoly_coeff, if_pos (by omega), Polynomial.coeff_zero] at this
      have hz : ((2 * (k : ℤ) - (2 * k : ℤ)) : ℝ) * h = 0 := by push_cast; ring
      rw [hz] at this
      have : d.1.coeff 0 = 0 := by exact_mod_cast this
      omega
    obtain ⟨uc, pc, rc, huc, hpc, hrc, hPceq⟩ :=
      be44_poly_dvd_X_pow_mul_X_add_one_pow hPc_ne ⟨be44ToPoly h k d.1, hpoly_mul.symm⟩
    obtain ⟨ud, pd, rd, hud, hpd, hrd, hPdeq⟩ :=
      be44_poly_dvd_X_pow_mul_X_add_one_pow hPd_ne ⟨be44ToPoly h k c.1, by rw [← hpoly_mul, mul_comm]⟩
    have hsym_poly : ∀ (f : AddMonoidAlgebra ℕ ℝ), (∀ r, f.coeff r = f.coeff (-r)) →
        ∀ i ≤ 2 * k, (be44ToPoly h k f).coeff (2 * k - i) = (be44ToPoly h k f).coeff i := by
      intro f hf i hi
      rw [be44ToPoly_coeff, if_pos (by omega), be44ToPoly_coeff, if_pos hi]
      have harg : ((2 * ((2 * k - i : ℕ) : ℤ) - (2 * k : ℤ)) : ℝ) * h =
          -(((2 * (i : ℤ) - (2 * k : ℤ)) : ℝ) * h) := by
        push_cast [hi]; ring
      rw [harg, ← hf]
    have hdeg_eq : ∀ (u : ℚ) (p r : ℕ), u ≠ 0 →
        (Polynomial.C u * Polynomial.X ^ p * (Polynomial.X + 1) ^ r).natDegree = p + r := by
      intro u p r hu
      have h1 : (Polynomial.C u * Polynomial.X ^ p : Polynomial ℚ) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hu) (pow_ne_zero p Polynomial.X_ne_zero)
      have h2 : ((Polynomial.X + 1 : Polynomial ℚ) ^ r) ≠ 0 :=
        pow_ne_zero r (by intro h0; have := congrArg (fun P => Polynomial.coeff P 0) h0; simp at this)
      have hdeg1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
      rw [Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_C_mul hu,
        Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, hdeg1, mul_one]
    have hcoeff_form : ∀ (u : ℚ) (p r m : ℕ),
        (Polynomial.C u * Polynomial.X ^ p * (Polynomial.X + 1) ^ r).coeff m =
          if p ≤ m then u * (Nat.choose r (m - p) : ℚ) else 0 := by
      intro u p r m
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hpm
      · rw [add_comm, Polynomial.coeff_one_add_X_pow]
      · simp
    have hsym_params : ∀ (f : AddMonoidAlgebra ℕ ℝ) (u : ℚ) (p r : ℕ),
        (∀ x, f.coeff x = f.coeff (-x)) → u ≠ 0 → p ≤ k →
        be44ToPoly h k f = Polynomial.C u * Polynomial.X ^ p * (Polynomial.X + 1) ^ r →
        2 * p + r = 2 * k := by
      intro f u p r hf hu hp hfeq
      have hdeg_le : p + r ≤ 2 * k := by
        rw [← hdeg_eq u p r hu, ← hfeq]
        unfold be44ToPoly
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun i hi => ?_⟩
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have htop_nz : (be44ToPoly h k f).coeff (p + r) ≠ 0 := by
        rw [hfeq, hcoeff_form, if_pos (Nat.le_add_right p r)]
        simp [hu]
      have hmir_nz : (be44ToPoly h k f).coeff (2 * k - (p + r)) ≠ 0 := by
        rw [hsym_poly f hf (p + r) hdeg_le]; exact htop_nz
      have hge_p : p ≤ 2 * k - (p + r) := by
        by_contra hlt
        rw [hfeq, hcoeff_form, if_neg hlt] at hmir_nz
        exact hmir_nz rfl
      have hbot_nz : (be44ToPoly h k f).coeff p ≠ 0 := by
        rw [hfeq, hcoeff_form, if_pos le_rfl]
        simp [hu]
      have hmir_bot_nz : (be44ToPoly h k f).coeff (2 * k - p) ≠ 0 := by
        rw [hsym_poly f hf p (by omega)]; exact hbot_nz
      have hle_pr : 2 * k - p ≤ p + r := by
        by_contra hgt
        rw [hfeq, hcoeff_form, if_pos (by omega)] at hmir_bot_nz
        have hch : Nat.choose r (2 * k - p - p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch, Nat.cast_zero, mul_zero] at hmir_bot_nz
        exact hmir_bot_nz rfl
      omega
    have hrc_eq : 2 * pc + rc = 2 * k := hsym_params c.1 uc pc rc hc.2.1 huc hpc hPceq
    have hrd_eq : 2 * pd + rd = 2 * k := hsym_params d.1 ud pd rd hd.2.1 hud hpd hPdeq
    by_cases hpc_lt : pc < k
    · by_cases hpd_lt : pd < k
      · have hc_2h : c.1.coeff (2 * h) ≠ 0 := by
          have h1 : (be44ToPoly h k c.1).coeff (k + 1) ≠ 0 := by
            rw [hPceq, hcoeff_form, if_pos (by omega)]
            have hch : 0 < Nat.choose rc (k + 1 - pc) := Nat.choose_pos (by omega)
            exact mul_ne_zero huc (Nat.cast_ne_zero.mpr (ne_of_gt hch))
          rw [be44ToPoly_coeff, if_pos (by omega)] at h1
          have harg : ((2 * ((k + 1 : ℕ) : ℤ) - (2 * k : ℤ)) : ℝ) * h = 2 * h := by
            push_cast; ring
          rw [harg] at h1
          exact Nat.cast_ne_zero.mp h1
        have hd_2h : d.1.coeff (2 * h) ≠ 0 := by
          have h1 : (be44ToPoly h k d.1).coeff (k + 1) ≠ 0 := by
            rw [hPdeq, hcoeff_form, if_pos (by omega)]
            have hch : 0 < Nat.choose rd (k + 1 - pd) := Nat.choose_pos (by omega)
            exact mul_ne_zero hud (Nat.cast_ne_zero.mpr (ne_of_gt hch))
          rw [be44ToPoly_coeff, if_pos (by omega)] at h1
          have harg : ((2 * ((k + 1 : ℕ) : ℤ) - (2 * k : ℤ)) : ℝ) * h = 2 * h := by
            push_cast; ring
          rw [harg] at h1
          exact Nat.cast_ne_zero.mp h1
        rcases hdisj (2 * h) (by linarith) with hc0 | hd0
        · exact absurd hc0 hc_2h
        · exact absurd hd0 hd_2h
      · have hpd_k : pd = k := by omega
        have hrd_0 : rd = 0 := by omega
        have hd_supp0 : ∀ r : ℝ, r ≠ 0 → d.1.coeff r = 0 := by
          intro r hr
          by_contra hne0
          obtain ⟨j, hj, rfl⟩ := hsupp_d r hne0
          have hjk : j ≠ k := by
            intro hjk; subst hjk; apply hr; push_cast; ring
          have hcj : (be44ToPoly h k d.1).coeff j = 0 := by
            rw [hPdeq, hpd_k, hrd_0, hcoeff_form]
            split_ifs with hkj
            · have : j - k ≠ 0 := by omega
              simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero this)]
            · rfl
          rw [be44ToPoly_coeff, if_pos hj] at hcj
          exact hne0 (Nat.cast_eq_zero.mp hcj)
        have hd_eq_single : d.1 = AddMonoidAlgebra.single 0 (d.1.coeff 0) := by
          ext r
          by_cases hr : r = 0
          · subst hr; simp
          · simp [hd_supp0 r hr, Ne.symm hr]
        have hd0_eq1 : d.1.coeff 0 = 1 := by
          have hlead := be44_orbit_even_pow_coeff_idx h hh k (2 * k) le_rfl
          rw [Nat.choose_self] at hlead
          rw [← hmul1, hd_eq_single, be44_coeff_mul_single_zero] at hlead
          have hdiv : d.1.coeff 0 ∣ 1 := ⟨c.1.coeff (((2 * ((2 * k : ℕ) : ℤ) - (2 * k : ℤ)) : ℝ) * h), by linarith⟩
          exact Nat.eq_one_of_dvd_one hdiv
        have hd1 : d.1 = 1 := by rw [hd_eq_single, hd0_eq1]; rfl
        have hd2 : d.2 = 1 := by have := hd.2.2.1; have := hd.2.2.2; omega
        exact Or.inr (Prod.ext hd1 hd2)
    · have hpc_k : pc = k := by omega
      have hrc_0 : rc = 0 := by omega
      have hc_supp0 : ∀ r : ℝ, r ≠ 0 → c.1.coeff r = 0 := by
        intro r hr
        by_contra hne0
        obtain ⟨i, hi, rfl⟩ := hsupp_c r hne0
        have hik : i ≠ k := by
          intro hik; subst hik; apply hr; push_cast; ring
        have hci : (be44ToPoly h k c.1).coeff i = 0 := by
          rw [hPceq, hpc_k, hrc_0, hcoeff_form]
          split_ifs with hki
          · have : i - k ≠ 0 := by omega
            simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero this)]
          · rfl
        rw [be44ToPoly_coeff, if_pos hi] at hci
        exact hne0 (Nat.cast_eq_zero.mp hci)
      have hc_eq_single : c.1 = AddMonoidAlgebra.single 0 (c.1.coeff 0) := by
        ext r
        by_cases hr : r = 0
        · subst hr; simp
        · simp [hc_supp0 r hr, Ne.symm hr]
      have hc0_eq1 : c.1.coeff 0 = 1 := by
        have hlead := be44_orbit_even_pow_coeff_idx h hh k (2 * k) le_rfl
        rw [Nat.choose_self] at hlead
        rw [← hmul1, mul_comm, hc_eq_single, be44_coeff_mul_single_zero] at hlead
        have hdiv : c.1.coeff 0 ∣ 1 := ⟨d.1.coeff (((2 * ((2 * k : ℕ) : ℤ) - (2 * k : ℤ)) : ℝ) * h), by linarith⟩
        exact Nat.eq_one_of_dvd_one hdiv
      have hc1 : c.1 = 1 := by rw [hc_eq_single, hc0_eq1]; rfl
      have hc2 : c.2 = 1 := by have := hc.2.2.1; have := hc.2.2.2; omega
      exact Or.inl (Prod.ext hc1 hc2)

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro t ht j hj
  set half : ℝ := t / 2
  have hhalf : 0 < half := by positivity
  intro length
  change (∃ factors : List (AddMonoidAlgebra ℕ ℝ × ℕ),
      (∀ a ∈ factors, be44Atom a) ∧
      factors.prod = (be44Orbit half) ^ (2 * j + 1) ∧ factors.length = length) ↔
    2 ≤ length ∧ length ≤ 2 * j + 1
  constructor
  · rintro ⟨factors, hatoms, hprod, rfl⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hlen : factors.length = 0 ∨ factors.length = 1 := by omega
      rcases hlen with h0 | h1
      · rw [List.length_eq_zero_iff.mp h0, List.prod_nil] at hprod
        have hsnd := congrArg Prod.snd hprod
        simp [be44Orbit, zero_pow (by omega : 2 * j + 1 ≠ 0)] at hsnd
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
        rw [List.prod_singleton] at hprod
        have ha : be44Atom ((be44Orbit half) ^ (2 * j + 1)) := hprod ▸ hatoms a (by simp)
        have hsplit : be44Orbit half * (be44Orbit half) ^ (2 * j) = (be44Orbit half) ^ (2 * j + 1) := by
          rw [pow_succ']
        have hpow_snd : ((be44Orbit half) ^ (2 * j)).2 = 0 := by
          rw [be44_snd_pow]; simp [be44Orbit, zero_pow (by omega : 2 * j ≠ 0)]
        have hadm_pow : be44Admissible ((be44Orbit half) ^ (2 * j)) := by
          refine ⟨?_, ?_, hpow_snd ▸ Nat.zero_le _, ?_⟩
          swap
          · rw [be44_fst_pow]; exact be44_sym_pow (be44_orbit_admissible half hhalf).2.1 (2 * j)
          · intro h0
            have haug : be44Aug ((be44Orbit half).1 ^ (2 * j)) = 2 ^ (2 * j) := by
              rw [be44Aug_pow, be44_orbit_aug]
            rw [← be44_fst_pow, h0] at haug
            have h0' : (0 : ℕ) = 2 ^ (2 * j) := by simpa [be44Aug] using haug
            have hpos : 0 < 2 ^ (2 * j) := by positivity
            omega
          · have h2 : ((be44Orbit half) ^ (2 * j)).2 = 0 := by
              simp [be44Orbit, zero_pow (by omega : 2 * j ≠ 0)]
            rw [h2, be44_fst_pow, be44_orbit_even_pow_coeff_zero half hhalf j]
            have hch : Nat.choose (2 * j) j = 2 * Nat.choose (2 * j - 1) (j - 1) := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
              have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
              have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
              have hsub2 : m + 1 - 1 = m := by omega
              rw [hsub1, hsub2, h2m, Nat.choose_succ_succ]
              have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
                have hs := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
                have hsub : 2 * m + 1 - m = m + 1 := by omega
                rw [hsub] at hs
                exact hs
              rw [hsym]; ring
            omega
        rcases ha.2.2 (be44Orbit half) ((be44Orbit half) ^ (2 * j))
            (be44_orbit_admissible half hhalf) hadm_pow hsplit with h1 | h2
        · exact (be44_orbit_atom half hhalf).2.1 h1
        · have hsnd := congrArg Prod.snd h2
          simp [be44Orbit, zero_pow (by omega : 2 * j ≠ 0)] at hsnd
    · have hpow_le : 2 ^ factors.length ≤ be44Aug factors.prod.1 := by
        rw [be44Aug_prod]
        have hge : ∀ x ∈ factors.map (fun a => be44Aug a.1), 2 ≤ x := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
          exact be44_aug_ge_two (hatoms a ha).1 (hatoms a ha).2.1
        clear hprod hatoms
        induction factors with
        | nil => simp
        | cons a tl ih =>
          simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
          have ha2 : 2 ≤ be44Aug a.1 := hge (be44Aug a.1) (by simp)
          have htl := ih (fun x hx => hge x (List.mem_cons_of_mem _ hx))
          calc 2 ^ tl.length * 2 = 2 * 2 ^ tl.length := mul_comm _ _
            _ ≤ be44Aug a.1 * (tl.map fun a => be44Aug a.1).prod := Nat.mul_le_mul ha2 htl
      rw [hprod, be44_fst_pow, be44Aug_pow, be44_orbit_aug] at hpow_le
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
  · rintro ⟨h2, hle⟩
    by_cases htop : length = 2 * j + 1
    · refine ⟨List.replicate (2 * j + 1) (be44Orbit half), ?_, ?_, ?_⟩
      · intro a ha
        rw [(List.mem_replicate.mp ha).2]
        exact be44_orbit_atom half hhalf
      · rw [List.prod_replicate]
      · simp [htop]
    · by_cases heven : length % 2 = 0
      · set k : ℕ := (2 * j + 2 - length) / 2
        have hk1 : 1 ≤ k := by omega
        have hk_eq : length - 1 + 2 * k = 2 * j + 1 := by omega
        refine ⟨List.replicate (length - 1) (be44Orbit half) ++ [be44EvenAtom half k], ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_append.mp ha with ha1 | ha2
          · rw [(List.mem_replicate.mp ha1).2]; exact be44_orbit_atom half hhalf
          · rw [List.mem_singleton.mp ha2]; exact be44_even_atom half hhalf k hk1
        · rw [List.prod_append, List.prod_replicate, List.prod_singleton]
          apply Prod.ext
          · simp only [Prod.fst_mul, be44_fst_pow, be44EvenAtom, ← pow_add, hk_eq]
          · simp only [Prod.snd_mul, be44_snd_pow, be44Orbit, zero_pow (by omega : length - 1 ≠ 0),
              zero_mul, zero_pow (by omega : 2 * j + 1 ≠ 0)]
        · simp; omega
      · set k : ℕ := (2 * j + 1 - length) / 2
        have hk1 : 1 ≤ k := by omega
        have hk_eq : length - 2 + 2 + 2 * k = 2 * j + 1 := by omega
        refine ⟨List.replicate (length - 2) (be44Orbit half) ++
            [be44EvenAtom half 1, be44EvenAtom half k], ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_append.mp ha with ha1 | ha2
          · rw [(List.mem_replicate.mp ha1).2]; exact be44_orbit_atom half hhalf
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2
            rcases ha2 with rfl | rfl
            · exact be44_even_atom half hhalf 1 le_rfl
            · exact be44_even_atom half hhalf k hk1
        · rw [List.prod_append, List.prod_replicate, List.prod_cons, List.prod_singleton]
          apply Prod.ext
          · simp only [Prod.fst_mul, be44_fst_pow, be44EvenAtom, mul_one, ← mul_assoc, ← pow_add, hk_eq]
          · simp only [Prod.snd_mul, be44_snd_pow, be44Orbit, zero_pow (by omega : length - 2 ≠ 0),
              zero_mul, zero_pow (by omega : 2 * j + 1 ≠ 0)]
        · simp; omega

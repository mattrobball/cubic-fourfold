module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import Hironaka.Scheme.BlowUp.AffineAlgebra

public section

open AlgebraicGeometry Multiplicative TauCeti.Toric

namespace HodgeAtoms

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The chart of the blow-up of the affine toric chart of a regular cone `τ` along the monomial
ideal of the face spanned by the rays in `A`, at the monomial of `ρ₀ ∈ A`, is the affine toric
chart of the subdivided cone obtained by omitting the ray `ρ₀` and adjoining the sum of the
generators in `A`: its coordinate ring is the blow-up chart ring `R[I/a]`, compatibly with the
map from `R` induced by the inclusion of dual semigroups (Cox–Little–Schenck, §3.3). -/
@[blueprint "toric_star_chart"]
theorem starChartRingEquiv (hi : IsIntegralLattice i) {τ : PointedCone ℝ V}
    (hτ : IsRegularCone i τ) (A : Finset (ToricRay τ)) (ρ₀ : ToricRay τ) (hρ₀ : ρ₀ ∈ A)
    (e : dualSemigroup hi τ)
    (he₁ : (e : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₀) = 1)
    (he₂ : ∀ ρ : ToricRay τ, ρ ≠ ρ₀ →
      (e : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ) = 0) :
    ∃ equiv : affineBlowUpAlgebra
        (Ideal.span {y | ∃ (m : dualSemigroup hi τ), (∃ ρ ∈ A,
            0 < (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ)) ∧
          y = MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)})
        (MonoidAlgebra.single (Multiplicative.ofAdd e) (1 : ℂ)) ≃ₐ[ℂ]
      affineCoordinateRing hi
        (starSubdivisionCone hi A hτ.toIsToricCone {k | k ≠ Option.some ρ₀}),
      ∀ (m : dualSemigroup hi τ) (z : ℂ),
        equiv (algebraMap (affineCoordinateRing hi τ) _
          (MonoidAlgebra.single (Multiplicative.ofAdd m) z)) =
          MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨(m : N →+ ℤ), dualSemigroup_anti hi
              (starSubdivisionCone_le hi A hτ.toIsToricCone _) m.property⟩ :
              dualSemigroup hi
                (starSubdivisionCone hi A hτ.toIsToricCone {k | k ≠ Option.some ρ₀}))) z := by
  classical
  set S : Set (Option (ToricRay τ)) := {k | k ≠ Option.some ρ₀} with hSdef
  set τ' := starSubdivisionCone hi A hτ.toIsToricCone S with hτ'def
  obtain ⟨l, b, hb⟩ := hτ.exists_basis_sum
  have hbρ : ∀ ρ : ToricRay τ, b (Sum.inl ρ) =
      primitiveGenerator hi hτ.toIsToricCone ρ :=
    fun ρ => (hb ρ).eq_primitiveGenerator hi hτ.toIsToricCone
  have hmemτ : ∀ m : N →+ ℤ, m ∈ dualSemigroup hi τ ↔
      ∀ ρ : ToricRay τ, 0 ≤ m (primitiveGenerator hi hτ.toIsToricCone ρ) :=
    fun m => mem_dualSemigroup_iff_of_isPrimitiveGenerator hi hτ.toIsToricCone
      (fun ρ => isPrimitiveGenerator_primitiveGenerator hi hτ.toIsToricCone ρ) m
  have hmemτ' : ∀ m : N →+ ℤ, m ∈ dualSemigroup hi τ' ↔
      (∀ ρ : ToricRay τ, ρ ≠ ρ₀ → 0 ≤ m (primitiveGenerator hi hτ.toIsToricCone ρ)) ∧
      0 ≤ ∑ ρ ∈ A, m (primitiveGenerator hi hτ.toIsToricCone ρ) := by
    intro m
    have h1 : τ' = PointedCone.hull ℝ
        (i '' (starSubdivisionGenerator hi A hτ.toIsToricCone '' S)) :=
      starSubdivisionCone_def hi A hτ.toIsToricCone S
    rw [h1, mem_dualSemigroup_hull_image]
    constructor
    · intro h
      refine ⟨fun ρ hρ => ?_, ?_⟩
      · have h2 := h (primitiveGenerator hi hτ.toIsToricCone ρ)
          ⟨Option.some ρ, fun hh => hρ (Option.some.inj hh), by simp⟩
        exact h2
      · have h2 := h (∑ ρ ∈ A, primitiveGenerator hi hτ.toIsToricCone ρ)
          ⟨Option.none, fun hh => by simp [hSdef] at hh, by simp⟩
        simpa [map_sum] using h2
    · intro h g hg
      obtain ⟨k, hk, rfl⟩ := hg
      cases k with
      | none =>
        rw [starSubdivisionGenerator_none]
        simpa [map_sum] using h.2
      | some ρ =>
        simp only [starSubdivisionGenerator_some]
        exact h.1 ρ (fun hh => hk (congrArg Option.some hh))
  have hd : ∀ ρ ρ' : ToricRay τ,
      ((dualSemigroupCoord hi hτ.toIsToricCone hb (Sum.inl ρ) : dualSemigroup hi τ) :
        N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ') = if ρ = ρ' then 1 else 0 := by
    intro ρ ρ'
    rw [← hbρ ρ']
    by_cases h : ρ = ρ'
    · subst h
      simp [dualSemigroupCoord_apply_basis_self]
    · have hne : (Sum.inl ρ' : ToricRay τ ⊕ Fin l) ≠ Sum.inl ρ :=
        fun hh => h (Sum.inl_injective hh).symm
      rw [dualSemigroupCoord_apply_basis_of_ne hi hτ.toIsToricCone hb hne]
      simp [h]
  have hd_self : ∀ ρ : ToricRay τ,
      ((dualSemigroupCoord hi hτ.toIsToricCone hb (Sum.inl ρ) : dualSemigroup hi τ) :
        N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ) = 1 :=
    fun ρ => by rw [hd ρ ρ, if_pos rfl]
  have hd_ne : ∀ {ρ ρ' : ToricRay τ}, ρ ≠ ρ' →
      ((dualSemigroupCoord hi hτ.toIsToricCone hb (Sum.inl ρ) : dualSemigroup hi τ) :
        N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ') = 0 :=
    fun h => by rw [hd _ _, if_neg h]
  have hsum_e : ∑ ρ ∈ A, (e : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ) = 1 :=
    (Finset.sum_eq_single_of_mem ρ₀ hρ₀ (fun ρ _ hρ => he₂ ρ hρ)).trans he₁
  have hsum_d : ∀ ρ₁ ∈ A, ∑ ρ ∈ A,
      ((dualSemigroupCoord hi hτ.toIsToricCone hb (Sum.inl ρ₁) : dualSemigroup hi τ) :
        N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ) = 1 := by
    intro ρ₁ hρ₁
    exact (Finset.sum_eq_single_of_mem ρ₁ hρ₁
      (fun ρ _ hρ => hd_ne (Ne.symm hρ))).trans (hd_self ρ₁)
  have hsingle_add : ∀ {S' : AddSubmonoid (N →+ ℤ)} (x y : S'),
      MonoidAlgebra.single (Multiplicative.ofAdd (x + y)) (1 : ℂ) =
        MonoidAlgebra.single (Multiplicative.ofAdd x) 1 *
          MonoidAlgebra.single (Multiplicative.ofAdd y) 1 := by
    intro S' x y
    simp [MonoidAlgebra.single_mul_single]
  have hsingle_one : ∀ {S' : AddSubmonoid (N →+ ℤ)},
      MonoidAlgebra.single (1 : Multiplicative S') (1 : ℂ) = 1 := by
    intro S'
    rw [← MonoidAlgebra.of_apply, map_one]
  have hpow : ∀ {S' : AddSubmonoid (N →+ ℤ)} (x : S') (n : ℕ),
      (MonoidAlgebra.single (Multiplicative.ofAdd x) (1 : ℂ)) ^ n =
        MonoidAlgebra.single (Multiplicative.ofAdd (n • x)) 1 := by
    intro S' x n
    induction n with
    | zero =>
      simp only [pow_zero, zero_nsmul]
      exact hsingle_one.symm
    | succ k ih =>
      rw [pow_succ', ih,
        show (k + 1) • x = x + k • x from by rw [add_nsmul, one_nsmul, add_comm],
        hsingle_add]
  have hcoe_add : ∀ {S' : AddSubmonoid (N →+ ℤ)} (x y : S'),
      ((x + y : S') : N →+ ℤ) = (x : N →+ ℤ) + (y : N →+ ℤ) :=
    fun x y => rfl
  have hcoe_nsmul : ∀ {S' : AddSubmonoid (N →+ ℤ)} (n : ℕ) (x : S'),
      ((n • x : S') : N →+ ℤ) = n • (x : N →+ ℤ) :=
    fun n x => map_nsmul (AddSubmonoid.subtype _) n x
  have hcoe_sum : ∀ {S' : AddSubmonoid (N →+ ℤ)} (s : Finset (ToricRay τ))
      (f : ToricRay τ → S'),
      (((∑ ρ ∈ s, f ρ) : S') : N →+ ℤ) = ∑ ρ ∈ s, ((f ρ) : N →+ ℤ) :=
    fun s f => map_sum (AddSubmonoid.subtype _) f s
  have hsingle_sum : ∀ {S' : AddSubmonoid (N →+ ℤ)} (s : Finset (ToricRay τ))
      (f : ToricRay τ → S') (c : ToricRay τ → ℕ),
      MonoidAlgebra.single (Multiplicative.ofAdd (∑ ρ ∈ s, c ρ • f ρ)) (1 : ℂ) =
        ∏ ρ ∈ s, (MonoidAlgebra.single (Multiplicative.ofAdd (f ρ)) (1 : ℂ)) ^ (c ρ) := by
    intro S' s f c
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      exact hsingle_one
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hsingle_add, ih, Finset.prod_insert ha, hpow]
  set a : affineCoordinateRing hi τ :=
    MonoidAlgebra.single (Multiplicative.ofAdd e) (1 : ℂ) with hadef
  set I : Ideal (affineCoordinateRing hi τ) := Ideal.span
    {y | ∃ (m : dualSemigroup hi τ), (∃ ρ ∈ A,
        0 < (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ)) ∧
      y = MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)} with hIdef
  have hf : a ∈ I := by
    apply Ideal.subset_span
    exact ⟨e, ⟨ρ₀, hρ₀, by rw [he₁]; exact one_pos⟩, rfl⟩
  have hprod_mem : ∀ (s : Finset (ToricRay τ))
      (f : ToricRay τ → affineCoordinateRing hi τ) (c : ToricRay τ → ℕ),
      (∀ ρ ∈ s, f ρ ∈ I) → ∏ ρ ∈ s, (f ρ) ^ (c ρ) ∈ I ^ (∑ ρ ∈ s, c ρ) := by
    intro s f c
    induction s using Finset.induction with
    | empty => intro; simp
    | insert a s ha ih =>
      intro hf
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hf a (Finset.mem_insert_self a s)) (c a))
        (ih (fun ρ hρ => hf ρ (Finset.mem_insert_of_mem hρ)))
  have hle : dualSemigroup hi τ ≤ dualSemigroup hi τ' :=
    dualSemigroup_anti hi (starSubdivisionCone_le hi A hτ.toIsToricCone S)
  set incl : dualSemigroup hi τ →+ dualSemigroup hi τ' :=
    AddSubmonoid.inclusion hle with hincldef
  have hincl_val : ∀ m : dualSemigroup hi τ,
      ((incl m : dualSemigroup hi τ') : N →+ ℤ) = (m : N →+ ℤ) :=
    fun m => by simp [hincldef]
  set β : affineCoordinateRing hi τ →ₐ[ℂ] affineCoordinateRing hi τ' :=
    affineCoordinateRingMap hi hi (AddMonoidHom.id N) LinearMap.id (fun _ => rfl)
      (fun x hx => starSubdivisionCone_le hi A hτ.toIsToricCone S hx) with hβdef
  have hβsingle : ∀ (m : dualSemigroup hi τ) (z : ℂ),
      β (MonoidAlgebra.single (Multiplicative.ofAdd m) z) =
        MonoidAlgebra.single (Multiplicative.ofAdd (incl m)) z := by
    intro m z
    refine (affineCoordinateRingMap_single hi hi (AddMonoidHom.id N) LinearMap.id
      (fun _ => rfl) (fun x hx => starSubdivisionCone_le hi A hτ.toIsToricCone S hx)
      m z).trans ?_
    congr 2
    apply Subtype.ext
    ext n
    exact dualSemigroupMap_apply hi hi (AddMonoidHom.id N) LinearMap.id _ _ m n
  have hβa : β a = MonoidAlgebra.single (Multiplicative.ofAdd (incl e)) (1 : ℂ) :=
    hβsingle e 1
  have hτ'reg : IsRegularCone i τ' :=
    isRegularCone_starSubdivisionCone hi A hτ ⟨ρ₀, hρ₀, by simp [hSdef]⟩
  have hβf : β a ∈ nonZeroDivisors (affineCoordinateRing hi τ') := by
    obtain ⟨l', b', hb'⟩ := hτ'reg.exists_basis_sum
    haveI : Finite (ToricRay τ') := ToricRay.finite_of_fg hτ'reg.fg
    set E := regularDualSemigroupEquiv hi hτ'reg.toIsToricCone hb' with hEdef
    set Φ : Multiplicative (dualSemigroup hi τ') ≃*
        Multiplicative ((ToricRay τ' →₀ ℕ) × (Fin l' →₀ ℤ)) :=
      AddEquiv.toMultiplicative E with hΦdef
    set EA : affineCoordinateRing hi τ' ≃ₐ[ℂ]
        MonoidAlgebra ℂ (Multiplicative ((ToricRay τ' →₀ ℕ) × (Fin l' →₀ ℤ))) :=
      AlgEquiv.ofAlgHom (MonoidAlgebra.mapDomainAlgHom ℂ ℂ Φ.toMonoidHom)
        (MonoidAlgebra.mapDomainAlgHom ℂ ℂ Φ.symm.toMonoidHom)
        (by
          rw [← MonoidAlgebra.mapDomainAlgHom_comp]
          have hcomp : Φ.toMonoidHom.comp Φ.symm.toMonoidHom =
              MonoidHom.id _ := by
            apply MonoidHom.ext
            intro x
            exact Φ.apply_symm_apply x
          rw [hcomp, MonoidAlgebra.mapDomainAlgHom_id])
        (by
          rw [← MonoidAlgebra.mapDomainAlgHom_comp]
          have hcomp : Φ.symm.toMonoidHom.comp Φ.toMonoidHom =
              MonoidHom.id _ := by
            apply MonoidHom.ext
            intro x
            exact Φ.symm_apply_apply x
          rw [hcomp, MonoidAlgebra.mapDomainAlgHom_id]) with hEAdef
    have hEAa : EA (β a) =
        MonoidAlgebra.single (Multiplicative.ofAdd (E (incl e))) (1 : ℂ) := by
      rw [hβa]
      show MonoidAlgebra.mapDomain Φ.toMonoidHom
          (MonoidAlgebra.single (Multiplicative.ofAdd (incl e)) (1 : ℂ)) = _
      rw [MonoidAlgebra.mapDomain_single]
      rfl
    have hne : EA (β a) ≠ 0 := by
      rw [hEAa]
      intro h
      have h2 := congrArg (fun f => MonoidAlgebra.coeff f
        (Multiplicative.ofAdd (E (incl e)))) h
      simp at h2
    have key : ∀ z : affineCoordinateRing hi τ', z * β a = 0 → z = 0 := by
      intro z hz
      have h1 : EA z * EA (β a) = 0 := by rw [← map_mul, hz, map_zero]
      rcases mul_eq_zero.mp h1 with h | h
      · have h2 : EA z = EA 0 := by rw [h, map_zero]
        have h3 : EA.symm (EA z) = EA.symm 0 := congrArg EA.symm h2
        rw [AlgEquiv.symm_apply_apply, map_zero] at h3
        exact h3
      · exact absurd h hne
    exact mem_nonZeroDivisors_iff.mpr
      ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩
  have hI : I.map β.toRingHom = Ideal.span {β a} := by
    apply le_antisymm
    · rw [hIdef, Ideal.map_span, Ideal.span_le]
      rintro y ⟨x, hx, rfl⟩
      obtain ⟨m, ⟨ρ₁, hρ₁A, hmρ₁⟩, rfl⟩ := hx
      show β (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) ∈
        Ideal.span {β a}
      rw [hβsingle, Ideal.mem_span_singleton]
      set s : ℕ := ((m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₁)).toNat
        with hsdef
      have hs_cast : ((s : ℕ) : ℤ) =
          (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₁) := by
        rw [hsdef]
        have h0 := hmρ₁
        omega
      have hs1 : 1 ≤ s := by omega
      set dρ₁ : dualSemigroup hi τ :=
        dualSemigroupCoord hi hτ.toIsToricCone hb (Sum.inl ρ₁) with hdρ₁def
      have hdρ₁pair : ∀ ρ : ToricRay τ,
          ((dρ₁) : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ) =
            if ρ₁ = ρ then 1 else 0 := fun ρ => hd ρ₁ ρ
      set u₁ : dualSemigroup hi τ' := ⟨(m : N →+ ℤ) - s • ((dρ₁) : N →+ ℤ), by
        rw [hmemτ']
        constructor
        · intro ρ hρ
          by_cases hρρ₁ : ρ = ρ₁
          · rw [hρρ₁]
            simp only [hdρ₁def, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
              nsmul_eq_mul, hd_self ρ₁, mul_one, hs_cast, sub_self]
            exact le_refl 0
          · simp only [hdρ₁def, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
              hd_ne (Ne.symm hρρ₁), smul_zero, sub_zero]
            exact (hmemτ _).mp m.property ρ
        · have h1 : ∑ ρ ∈ A, ((m : N →+ ℤ) - s • ((dρ₁) : N →+ ℤ))
              (primitiveGenerator hi hτ.toIsToricCone ρ)
              = (∑ ρ ∈ A, (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ))
                - (s : ℤ) := by
            simp only [hdρ₁def, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
              nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hsum_d ρ₁ hρ₁A, mul_one]
          rw [h1]
          have h2 : (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₁) ≤
              ∑ ρ ∈ A, (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ) :=
            Finset.single_le_sum (fun ρ _ => (hmemτ _).mp m.property ρ) hρ₁A
          omega⟩ with hu₁def
      have hu₁val : ((u₁ : dualSemigroup hi τ') : N →+ ℤ) =
          (m : N →+ ℤ) - s • ((dρ₁) : N →+ ℤ) := rfl
      set w : dualSemigroup hi τ' := ⟨((dρ₁) : N →+ ℤ) - (e : N →+ ℤ), by
        rw [hmemτ']
        constructor
        · intro ρ hρ
          simp only [AddMonoidHom.sub_apply, hdρ₁pair ρ, he₂ ρ hρ, sub_zero]
          split_ifs <;> simp
        · have h1 : ∑ ρ ∈ A, (((dρ₁) : N →+ ℤ) - (e : N →+ ℤ))
              (primitiveGenerator hi hτ.toIsToricCone ρ)
              = (∑ ρ ∈ A, ((dρ₁) : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ))
                - ∑ ρ ∈ A, (e : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ) := by
            simp only [AddMonoidHom.sub_apply, Finset.sum_sub_distrib]
          rw [h1, hsum_d ρ₁ hρ₁A, hsum_e, sub_self]⟩ with hwdef
      have hwval : ((w : dualSemigroup hi τ') : N →+ ℤ) =
          ((dρ₁) : N →+ ℤ) - (e : N →+ ℤ) := rfl
      have hdecomp : incl m = u₁ + (s - 1) • incl dρ₁ + w + incl e := by
        obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
        apply Subtype.ext
        simp only [hcoe_add, hcoe_nsmul, hincl_val, hu₁val, hwval]
        rw [hk]
        simp only [Nat.add_sub_cancel]
        rw [add_nsmul, one_nsmul]
        abel
      refine ⟨MonoidAlgebra.single
        (Multiplicative.ofAdd (u₁ + (s - 1) • incl dρ₁ + w)) (1 : ℂ), ?_⟩
      try rw [hβsingle]
      rw [hdecomp, hsingle_add, mul_comm]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem β.toRingHom hf
  set j : dualSemigroup hi τ' → ℕ := fun m =>
    if 0 ≤ (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₀) then 0
    else (-((m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₀))).toNat with hjdef
  have hjcast : ∀ m : dualSemigroup hi τ', ((j m : ℕ) : ℤ) =
      max (-((m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₀))) 0 := by
    intro m
    by_cases h : 0 ≤ (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₀)
    · simp only [hjdef, h, ↓reduceIte, Nat.cast_zero]
      exact (max_eq_right (by omega)).symm
    · simp only [hjdef, h, ↓reduceIte]
      omega
  have hj0 : ∀ m : dualSemigroup hi τ',
      0 ≤ (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₀) + (j m : ℤ) ∧
      (0 ≤ (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ₀) → j m = 0) := by
    intro m
    refine ⟨by rw [hjcast m]; omega, fun h => ?_⟩
    have h2 : ((j m : ℕ) : ℤ) = 0 := by
      rw [hjcast m]
      exact max_eq_right (by omega)
    exact_mod_cast h2
  have hjle : ∀ m₁ m₂ : dualSemigroup hi τ', j (m₁ + m₂) ≤ j m₁ + j m₂ := by
    intro m₁ m₂
    have h2 : ((j (m₁ + m₂) : ℕ) : ℤ) ≤ ((j m₁ + j m₂ : ℕ) : ℤ) := by
      push_cast
      rw [hjcast, hjcast, hjcast]
      simp only [hcoe_add, AddMonoidHom.add_apply]
      omega
    exact_mod_cast h2
  set mplus : dualSemigroup hi τ' → dualSemigroup hi τ := fun m =>
    ⟨(m : N →+ ℤ) + (j m) • (e : N →+ ℤ), by
      rw [hmemτ]
      intro ρ
      by_cases hρ : ρ = ρ₀
      · subst hρ
        simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul, he₁,
          mul_one]
        exact (hj0 m).1
      · have hmρ := ((hmemτ' (m : N →+ ℤ)).mp m.property).1 ρ hρ
        simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, he₂ ρ hρ, smul_zero,
          add_zero]
        exact hmρ⟩ with hmplusdef
  have hmplus_val : ∀ m : dualSemigroup hi τ',
      ((mplus m : dualSemigroup hi τ) : N →+ ℤ) =
        (m : N →+ ℤ) + (j m) • (e : N →+ ℤ) := fun m => rfl
  have hmplus_nonneg : ∀ (m : dualSemigroup hi τ') (ρ : ToricRay τ),
      0 ≤ ((mplus m : dualSemigroup hi τ) : N →+ ℤ)
        (primitiveGenerator hi hτ.toIsToricCone ρ) :=
    fun m ρ => (hmemτ _).mp (mplus m).property ρ
  have hsum_mplus : ∀ m : dualSemigroup hi τ', (j m : ℤ) ≤
      ∑ ρ ∈ A, ((mplus m : dualSemigroup hi τ) : N →+ ℤ)
        (primitiveGenerator hi hτ.toIsToricCone ρ) := by
    intro m
    have h1 : ∑ ρ ∈ A, ((mplus m : dualSemigroup hi τ) : N →+ ℤ)
        (primitiveGenerator hi hτ.toIsToricCone ρ)
        = (∑ ρ ∈ A, (m : N →+ ℤ) (primitiveGenerator hi hτ.toIsToricCone ρ)) + (j m : ℤ) := by
      simp only [hmplus_val, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hsum_e, mul_one]
    rw [h1]
    have h2 := ((hmemτ' (m : N →+ ℤ)).mp m.property).2
    omega
  have hnum_mem : ∀ m : dualSemigroup hi τ',
      MonoidAlgebra.single (Multiplicative.ofAdd (mplus m)) (1 : ℂ) ∈ I ^ (j m) := by
    intro m
    set c : ToricRay τ → ℕ := fun ρ =>
      (((mplus m : dualSemigroup hi τ) : N →+ ℤ)
        (primitiveGenerator hi hτ.toIsToricCone ρ)).toNat with hcdef
    have hc_cast : ∀ ρ : ToricRay τ, ((c ρ : ℕ) : ℤ) =
        ((mplus m : dualSemigroup hi τ) : N →+ ℤ)
          (primitiveGenerator hi hτ.toIsToricCone ρ) := by
      intro ρ
      have h0 := hmplus_nonneg m ρ
      simp only [hcdef]
      omega
    set restM : N →+ ℤ := ((mplus m : dualSemigroup hi τ) : N →+ ℤ) -
      ∑ ρ ∈ A, (c ρ) • ((dualSemigroupCoord hi hτ.toIsToricCone hb (Sum.inl ρ) :
        dualSemigroup hi τ) : N →+ ℤ) with hrestMdef
    have hrest : restM ∈ dualSemigroup hi τ := by
      rw [hmemτ]
      intro ρ'
      have hsum : ∑ ρ ∈ A, ((c ρ : ℤ)) * ((dualSemigroupCoord hi hτ.toIsToricCone hb
            (Sum.inl ρ) : dualSemigroup hi τ) : N →+ ℤ)
          (primitiveGenerator hi hτ.toIsToricCone ρ')
          = if ρ' ∈ A then (c ρ' : ℤ) else 0 := by
        by_cases hρ' : ρ' ∈ A
        · rw [if_pos hρ']
          refine (Finset.sum_eq_single_of_mem ρ' hρ' ?_).trans ?_
          · intro ρ _ hρ
            rw [hd_ne hρ, mul_zero]
          · rw [hd_self ρ', mul_one]
        · rw [if_neg hρ']
          apply Finset.sum_eq_zero
          intro ρ hρA
          have hne : ρ ≠ ρ' := fun hh => hρ' (hh ▸ hρA)
          rw [hd_ne hne, mul_zero]
      have hval : restM (primitiveGenerator hi hτ.toIsToricCone ρ') =
          ((mplus m : dualSemigroup hi τ) : N →+ ℤ)
            (primitiveGenerator hi hτ.toIsToricCone ρ') -
            (if ρ' ∈ A then (c ρ' : ℤ) else 0) := by
        simp only [hrestMdef, AddMonoidHom.sub_apply, AddMonoidHom.coe_finsetSum,
          Finset.sum_apply, AddMonoidHom.smul_apply, nsmul_eq_mul, hsum]
      rw [hval]
      split_ifs with h'
      · rw [hc_cast ρ', sub_self]
      · rw [sub_zero]
        exact hmplus_nonneg m ρ'
    have hfact : mplus m = (∑ ρ ∈ A, (c ρ) • dualSemigroupCoord hi hτ.toIsToricCone hb
        (Sum.inl ρ)) + ⟨restM, hrest⟩ := by
      apply Subtype.ext
      simp only [hcoe_add, hcoe_sum, hcoe_nsmul]
      rw [hrestMdef]
      abel
    rw [hfact, hsingle_add, hsingle_sum]
    have hmem1 : (∏ ρ ∈ A, (MonoidAlgebra.single
        (Multiplicative.ofAdd (dualSemigroupCoord hi hτ.toIsToricCone hb (Sum.inl ρ)))
        (1 : ℂ)) ^ (c ρ)) ∈ I ^ (∑ ρ ∈ A, c ρ) :=
      hprod_mem A _ c (fun ρ hρA => Ideal.subset_span
        ⟨dualSemigroupCoord hi hτ.toIsToricCone hb (Sum.inl ρ),
          ⟨ρ, hρA, by rw [hd_self ρ]; exact one_pos⟩, rfl⟩)
    have hle2 : j m ≤ ∑ ρ ∈ A, c ρ := by
      have h2 : ((j m : ℕ) : ℤ) ≤ ((∑ ρ ∈ A, c ρ : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        simp only [hc_cast]
        exact hsum_mplus m
      exact_mod_cast h2
    have hmem2 := Ideal.mul_mem_right
      (MonoidAlgebra.single (Multiplicative.ofAdd ⟨restM, hrest⟩) (1 : ℂ)) _ hmem1
    have hle3 : I ^ (∑ ρ ∈ A, c ρ) ≤ I ^ (j m) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle2
      rw [hk, pow_add]
      exact Ideal.mul_le_left
    exact hle3 hmem2
  have hjz : j (0 : dualSemigroup hi τ') = 0 := (hj0 0).2 (by simp)
  have hmplusz : mplus (0 : dualSemigroup hi τ') = 0 :=
    Subtype.ext (by simp [hmplus_val, hjz])
  set φ₀ : Multiplicative (dualSemigroup hi τ') →* Localization.Away a := {
    toFun := fun m => algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
        (MonoidAlgebra.single (Multiplicative.ofAdd (mplus (Multiplicative.toAdd m)))
          (1 : ℂ)) *
      (IsLocalization.Away.invSelf a) ^ (j (Multiplicative.toAdd m))
    map_one' := by
      show algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
          (MonoidAlgebra.single (Multiplicative.ofAdd (mplus 0)) (1 : ℂ)) *
        (IsLocalization.Away.invSelf a) ^ (j 0) = 1
      have h1 : MonoidAlgebra.single (Multiplicative.ofAdd (0 : dualSemigroup hi τ))
          (1 : ℂ) = 1 := hsingle_one
      rw [hmplusz, hjz, h1, pow_zero, mul_one, map_one]
    map_mul' := by
      intro x₁ x₂
      have htoAdd : Multiplicative.toAdd (x₁ * x₂) =
          Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂ := rfl
      rw [htoAdd]
      set m₁ : dualSemigroup hi τ' := Multiplicative.toAdd x₁ with hm₁def
      set m₂ : dualSemigroup hi τ' := Multiplicative.toAdd x₂ with hm₂def
      have hkey : MonoidAlgebra.single (Multiplicative.ofAdd (mplus m₁)) (1 : ℂ) *
            MonoidAlgebra.single (Multiplicative.ofAdd (mplus m₂)) (1 : ℂ)
          = MonoidAlgebra.single (Multiplicative.ofAdd (mplus (m₁ + m₂))) (1 : ℂ) *
            a ^ ((j m₁ + j m₂) - j (m₁ + m₂)) := by
        rw [hadef, hpow, ← hsingle_add, ← hsingle_add]
        congr 2
        apply Subtype.ext
        simp only [hcoe_add, hmplus_val]
        have hsmul : (j m₁ + j m₂) • (e : N →+ ℤ) =
            (j (m₁ + m₂)) • (e : N →+ ℤ) +
              ((j m₁ + j m₂) - j (m₁ + m₂)) • (e : N →+ ℤ) := by
          rw [← add_smul]
          have hjle12 := hjle m₁ m₂
          congr 1
          omega
        calc ((m₁ : N →+ ℤ) + (j m₁) • (e : N →+ ℤ)) +
              ((m₂ : N →+ ℤ) + (j m₂) • (e : N →+ ℤ))
            = ((m₁ : N →+ ℤ) + (m₂ : N →+ ℤ)) +
              ((j m₁) • (e : N →+ ℤ) + (j m₂) • (e : N →+ ℤ)) := by abel
          _ = ((m₁ : N →+ ℤ) + (m₂ : N →+ ℤ)) + (j m₁ + j m₂) • (e : N →+ ℤ) := by
            rw [add_smul]
          _ = ((m₁ : N →+ ℤ) + (m₂ : N →+ ℤ)) +
              ((j (m₁ + m₂)) • (e : N →+ ℤ) +
                ((j m₁ + j m₂) - j (m₁ + m₂)) • (e : N →+ ℤ)) := by rw [hsmul]
          _ = (((m₁ : N →+ ℤ) + (m₂ : N →+ ℤ)) + (j (m₁ + m₂)) • (e : N →+ ℤ)) +
              ((j m₁ + j m₂) - j (m₁ + m₂)) • (e : N →+ ℤ) := by abel
      have hΔ : j m₁ + j m₂ = j (m₁ + m₂) + ((j m₁ + j m₂) - j (m₁ + m₂)) :=
        (Nat.add_sub_cancel' (hjle m₁ m₂)).symm
      symm
      calc algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
              (MonoidAlgebra.single (Multiplicative.ofAdd (mplus m₁)) (1 : ℂ)) *
            (IsLocalization.Away.invSelf a) ^ (j m₁) *
          (algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
              (MonoidAlgebra.single (Multiplicative.ofAdd (mplus m₂)) (1 : ℂ)) *
            (IsLocalization.Away.invSelf a) ^ (j m₂))
          = algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
              (MonoidAlgebra.single (Multiplicative.ofAdd (mplus m₁)) (1 : ℂ) *
                MonoidAlgebra.single (Multiplicative.ofAdd (mplus m₂)) (1 : ℂ)) *
            (IsLocalization.Away.invSelf a) ^ (j m₁ + j m₂) := by
            rw [map_mul, pow_add]
            ring
        _ = algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
              (MonoidAlgebra.single (Multiplicative.ofAdd (mplus (m₁ + m₂))) (1 : ℂ)) *
            (algebraMap (affineCoordinateRing hi τ) (Localization.Away a) a) ^
              ((j m₁ + j m₂) - j (m₁ + m₂)) *
            (IsLocalization.Away.invSelf a) ^ (j m₁ + j m₂) := by
            rw [hkey, map_mul, map_pow]
        _ = algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
              (MonoidAlgebra.single (Multiplicative.ofAdd (mplus (m₁ + m₂))) (1 : ℂ)) *
            (IsLocalization.Away.invSelf a) ^ (j (m₁ + m₂)) := by
            have h1 : (algebraMap (affineCoordinateRing hi τ) (Localization.Away a) a) ^
                  ((j m₁ + j m₂) - j (m₁ + m₂)) *
                (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                  ((j m₁ + j m₂) - j (m₁ + m₂)) = 1 := by
              rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
            have h2 : (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                  (j m₁ + j m₂) =
                (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                    (j (m₁ + m₂)) *
                (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                  ((j m₁ + j m₂) - j (m₁ + m₂)) := by
              rw [← pow_add, ← hΔ]
            have h3 : (algebraMap (affineCoordinateRing hi τ) (Localization.Away a) a) ^
                  ((j m₁ + j m₂) - j (m₁ + m₂)) *
                ((IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                    (j (m₁ + m₂)) *
                  (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                    ((j m₁ + j m₂) - j (m₁ + m₂))) =
                (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                  (j (m₁ + m₂)) := by
              calc (algebraMap (affineCoordinateRing hi τ) (Localization.Away a) a) ^
                    ((j m₁ + j m₂) - j (m₁ + m₂)) *
                  ((IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                      (j (m₁ + m₂)) *
                    (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                      ((j m₁ + j m₂) - j (m₁ + m₂)))
                  = ((algebraMap (affineCoordinateRing hi τ) (Localization.Away a) a) ^
                      ((j m₁ + j m₂) - j (m₁ + m₂)) *
                    (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                      ((j m₁ + j m₂) - j (m₁ + m₂))) *
                    (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                      (j (m₁ + m₂)) := by ring
                _ = (IsLocalization.Away.invSelf (S := Localization.Away a) a) ^
                      (j (m₁ + m₂)) := by
                    rw [h1, one_mul]
            rw [h2, mul_assoc, h3] } with hφ₀def
  have hφ₀apply : ∀ m : Multiplicative (dualSemigroup hi τ'), φ₀ m =
      algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
        (MonoidAlgebra.single (Multiplicative.ofAdd (mplus (Multiplicative.toAdd m)))
          (1 : ℂ)) *
        (IsLocalization.Away.invSelf a) ^ (j (Multiplicative.toAdd m)) :=
    fun m => rfl
  set φ : Multiplicative (dualSemigroup hi τ') →* ↥(affineBlowUpAlgebra I a) :=
    φ₀.codRestrict (affineBlowUpAlgebra I a).toSubmonoid (fun m => by
      show φ₀ m ∈ affineBlowUpAlgebra I a
      rw [affineBlowUpAlgebra.mem_iff hf]
      refine ⟨j (Multiplicative.toAdd m),
        MonoidAlgebra.single (Multiplicative.ofAdd (mplus (Multiplicative.toAdd m)))
          (1 : ℂ), hnum_mem _, ?_⟩
      rw [hφ₀apply, mul_assoc, ← mul_pow,
        mul_comm (IsLocalization.Away.invSelf a)
          (algebraMap (affineCoordinateRing hi τ) (Localization.Away a) a),
        IsLocalization.Away.mul_invSelf, one_pow, mul_one]) with hφdef
  have hφval : ∀ m : Multiplicative (dualSemigroup hi τ'),
      ((φ m : ↥(affineBlowUpAlgebra I a)) : Localization.Away a) = φ₀ m :=
    fun m => rfl
  set Θ : affineCoordinateRing hi τ' →ₐ[ℂ] ↥(affineBlowUpAlgebra I a) :=
    (MonoidAlgebra.lift ℂ (↥(affineBlowUpAlgebra I a))
      (Multiplicative (dualSemigroup hi τ'))) φ with hΘdef
  have hΘsingle1 : ∀ g : Multiplicative (dualSemigroup hi τ'),
      Θ (MonoidAlgebra.single g (1 : ℂ)) = φ g := by
    intro g
    rw [hΘdef, MonoidAlgebra.lift_single, one_smul]
  have hΘapply : ∀ m : dualSemigroup hi τ',
      ((Θ (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) :
        ↥(affineBlowUpAlgebra I a)) : Localization.Away a) =
        φ₀ (Multiplicative.ofAdd m) := by
    intro m
    rw [hΘsingle1, hφval]
  set δ := affineBlowUpAlgebra.lift β.toRingHom hf hβf hI with hδdef
  have hδcomp : δ.comp (algebraMap (affineCoordinateRing hi τ)
      (affineBlowUpAlgebra I a)) = β.toRingHom :=
    affineBlowUpAlgebra.lift_comp_algebraMap β.toRingHom hf hβf hI
  have hδalg : ∀ r : affineCoordinateRing hi τ,
      δ (algebraMap (affineCoordinateRing hi τ) (affineBlowUpAlgebra I a) r) = β r := by
    intro r
    have h := DFunLike.congr_fun hδcomp r
    simpa using h
  set δ' : ↥(affineBlowUpAlgebra I a) →ₐ[ℂ] affineCoordinateRing hi τ' :=
    AlgHom.mk' δ (fun c x => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      rw [IsScalarTower.algebraMap_apply ℂ (affineCoordinateRing hi τ)
        (↥(affineBlowUpAlgebra I a)), hδalg]
      exact β.commutes c) with hδ'def
  have hδ'apply : ∀ x : ↥(affineBlowUpAlgebra I a), δ' x = δ x :=
    fun x => rfl
  have hΘβsingle : ∀ m : dualSemigroup hi τ,
      Θ (β (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ))) =
        algebraMap (affineCoordinateRing hi τ) (↥(affineBlowUpAlgebra I a))
          (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) := by
    intro m
    rw [hβsingle]
    apply Subtype.ext
    rw [hΘapply, hφ₀apply]
    show algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
        (MonoidAlgebra.single (Multiplicative.ofAdd (mplus (incl m))) (1 : ℂ)) *
      (IsLocalization.Away.invSelf a) ^ (j (incl m)) = _
    have hjm : j (incl m) = 0 := (hj0 (incl m)).2 (by
      rw [hincl_val]
      exact (hmemτ _).mp m.property ρ₀)
    have hmplusincl : mplus (incl m) = m :=
      Subtype.ext (by simp [hmplus_val, hjm, hincl_val])
    rw [hjm, hmplusincl]
    simp
  have hΘβ : Θ.comp β =
      (Algebra.ofId (affineCoordinateRing hi τ)
        (↥(affineBlowUpAlgebra I a))).restrictScalars ℂ := by
    apply MonoidAlgebra.algHom_ext
    · intro m
      obtain ⟨m', rfl⟩ : ∃ m' : dualSemigroup hi τ, Multiplicative.ofAdd m' = m :=
        ⟨Multiplicative.toAdd m, rfl⟩
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply]
      exact hΘβsingle m'
    · apply AlgHom.ext
      intro c
      have e1 : MonoidAlgebra.single (1 : Multiplicative (dualSemigroup hi τ)) c =
          algebraMap ℂ (affineCoordinateRing hi τ) c :=
        (MonoidAlgebra.singleOneAlgHom_apply (R := ℂ) (A := ℂ)
          (M := Multiplicative (dualSemigroup hi τ)) c).symm
      simp only [AlgHom.comp_apply, MonoidAlgebra.singleOneAlgHom_apply, e1,
        AlgHom.commutes,
        IsScalarTower.algebraMap_apply ℂ (affineCoordinateRing hi τ)
          (↥(affineBlowUpAlgebra I a)), AlgHom.restrictScalars_apply,
        Algebra.ofId_apply]
  have hΘδring : Θ.toRingHom.comp δ = RingHom.id _ := by
    have h1 : (Θ.toRingHom.comp δ).comp
        (algebraMap (affineCoordinateRing hi τ) (affineBlowUpAlgebra I a)) =
        algebraMap (affineCoordinateRing hi τ) (affineBlowUpAlgebra I a) := by
      rw [RingHom.comp_assoc, hδcomp]
      have h2 : Θ.toRingHom.comp β.toRingHom =
          algebraMap (affineCoordinateRing hi τ) (affineBlowUpAlgebra I a) := by
        apply RingHom.ext
        intro r
        have h : (Θ.comp β) r =
            algebraMap (affineCoordinateRing hi τ) (↥(affineBlowUpAlgebra I a)) r := by
          rw [hΘβ]
          simp only [AlgHom.restrictScalars_apply, Algebra.ofId_apply]
        exact h
      exact h2
    have h2 : (RingHom.id (affineBlowUpAlgebra I a)).comp
        (algebraMap (affineCoordinateRing hi τ) (affineBlowUpAlgebra I a)) =
        algebraMap (affineCoordinateRing hi τ) (affineBlowUpAlgebra I a) := by
      simp
    have h1' := affineBlowUpAlgebra.lift_unique
      (algebraMap (affineCoordinateRing hi τ) (affineBlowUpAlgebra I a)) hf
      affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
      (affineBlowUpAlgebra.map_algebraMap_eq_span_singleton hf)
      (Θ.toRingHom.comp δ) h1
    have h2' := affineBlowUpAlgebra.lift_unique
      (algebraMap (affineCoordinateRing hi τ) (affineBlowUpAlgebra I a)) hf
      affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
      (affineBlowUpAlgebra.map_algebraMap_eq_span_singleton hf)
      (RingHom.id (affineBlowUpAlgebra I a)) h2
    exact h1'.trans h2'.symm
  have hΘδ : Θ.comp δ' = AlgHom.id ℂ _ := by
    ext x
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [hδ'apply]
    have h := DFunLike.congr_fun hΘδring x
    simpa using h
  have hsingle_id : ∀ m : dualSemigroup hi τ',
      δ (Θ (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ))) =
        MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) := by
    intro m
    have hz : ((Θ (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) :
          ↥(affineBlowUpAlgebra I a)) : Localization.Away a) *
        (algebraMap (affineCoordinateRing hi τ) (Localization.Away a) a) ^ (j m) =
        algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
          (MonoidAlgebra.single (Multiplicative.ofAdd (mplus m)) (1 : ℂ)) := by
      rw [hΘapply, hφ₀apply]
      show (algebraMap (affineCoordinateRing hi τ) (Localization.Away a)
          (MonoidAlgebra.single (Multiplicative.ofAdd (mplus m)) (1 : ℂ)) *
        (IsLocalization.Away.invSelf a) ^ (j m)) *
        (algebraMap (affineCoordinateRing hi τ) (Localization.Away a) a) ^ (j m) = _
      rw [mul_assoc, ← mul_pow,
        mul_comm (IsLocalization.Away.invSelf a)
          (algebraMap (affineCoordinateRing hi τ) (Localization.Away a) a),
        IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    have hmul := affineBlowUpAlgebra.mul_pow_of_comp_eq β.toRingHom δ hδcomp
      (Θ (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)))
      (MonoidAlgebra.single (Multiplicative.ofAdd (mplus m)) (1 : ℂ)) (j m) hz
    have hincle : incl (mplus m) = m + (j m) • incl e :=
      Subtype.ext (by simp only [hincl_val, hmplus_val, hcoe_add, hcoe_nsmul])
    have hβnum : β.toRingHom
          (MonoidAlgebra.single (Multiplicative.ofAdd (mplus m)) (1 : ℂ)) =
        MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) * (β a) ^ (j m) := by
      show β (MonoidAlgebra.single (Multiplicative.ofAdd (mplus m)) (1 : ℂ)) = _
      rw [hβsingle, hincle, hsingle_add, ← hpow, ← hβa]
    rw [hβnum] at hmul
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem hβf (j m))).mp hmul
  have hδΘ : δ'.comp Θ = AlgHom.id ℂ _ := by
    apply MonoidAlgebra.algHom_ext
    · intro m
      obtain ⟨m', rfl⟩ : ∃ m' : dualSemigroup hi τ', Multiplicative.ofAdd m' = m :=
        ⟨Multiplicative.toAdd m, rfl⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [hδ'apply]
      exact hsingle_id m'
    · apply AlgHom.ext
      intro c
      have e1 : MonoidAlgebra.single (1 : Multiplicative (dualSemigroup hi τ')) c =
          algebraMap ℂ (affineCoordinateRing hi τ') c :=
        (MonoidAlgebra.singleOneAlgHom_apply (R := ℂ) (A := ℂ)
          (M := Multiplicative (dualSemigroup hi τ')) c).symm
      simp only [AlgHom.comp_apply, MonoidAlgebra.singleOneAlgHom_apply, e1,
        AlgHom.commutes, AlgHom.id_apply]
  refine ⟨AlgEquiv.ofAlgHom δ' Θ hδΘ hΘδ, ?_⟩
  intro m z
  show δ' (algebraMap (affineCoordinateRing hi τ) _
    (MonoidAlgebra.single (Multiplicative.ofAdd m) z)) = _
  rw [hδ'apply, hδalg, hβsingle]
  exact congrArg (fun t => MonoidAlgebra.single (Multiplicative.ofAdd t) z)
    (Subtype.ext (hincl_val m))


end HodgeAtoms

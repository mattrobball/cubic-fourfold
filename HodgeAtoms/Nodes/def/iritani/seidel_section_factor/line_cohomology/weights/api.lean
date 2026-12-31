module

public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.line_cohomology
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basis
public import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import all HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.line_cohomology

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The weight spaces of the actual line-cohomology action have the dimensions of the
monomial Čech bases: one for each exponent in the H⁰ range `[α,0]` and each exponent in the
H¹ range `[1,α)`. -/
theorem seidelLineCohomologyWeightSpace_finrank (α b : ℤ) (q : Bool) :
    Module.finrank ℂ (seidelLineCohomologyWeightSpace α b q) =
      (if q then (if 1 ≤ b ∧ b < α then 1 else 0)
        else (if α ≤ b ∧ b ≤ 0 then 1 else 0)) := by
  have hconstr : ∀ {ι M M' : Type} [AddCommGroup M] [Module ℂ M]
      [AddCommGroup M'] [Module ℂ M']
      (v : ι → M) (hli : LinearIndependent ℂ v)
      (hsp : ⊤ ≤ Submodule.span ℂ (Set.range v)) (f : ι → M') (i : ι),
      (Module.Basis.mk hli hsp).constr ℂ f (v i) = f i := by
    intro ι M M' _ _ _ _ v hli hsp f i
    have h := Module.Basis.constr_basis (b := Module.Basis.mk hli hsp) (S := ℂ) (f := f) i
    rwa [Module.Basis.mk_apply] at h
  -- A basis of eigenvectors: the weight space is spanned by the matching basis vectors.
  have hdiag : ∀ {ι M : Type} [AddCommGroup M] [Module ℂ M]
      (B : Module.Basis ι ℂ M) (e : ι → ℤ) (ρ : Representation ℂ (Bool → ℂˣ) M),
      (∀ (t : Bool → ℂˣ) (i : ι),
        ρ t (B i) = (((t true) ^ α * (t false) ^ (-(e i)) : ℂˣ) : ℂ) • B i) →
      ∀ x : M, (∀ t : Bool → ℂˣ,
        ρ t x = (((t true) ^ α * (t false) ^ b : ℂˣ) : ℂ) • x) →
      x ∈ Submodule.span ℂ (B '' {i : ι | e i = -b}) := by
    intro ι M _ _ B e ρ hρ x hx
    have hker : ∀ i, e i ≠ -b → B.repr x i = 0 := by
      intro i hi
      have hwt : (fun j : Bool => if j then α else -(e i)) ≠
          (fun j : Bool => if j then α else b) := by
        intro h
        have h2 : -(e i) = b := by simpa using congrFun h false
        omega
      obtain ⟨t, ht⟩ := TauCeti.exists_torusCharacter_ne (K := ℂ) hwt
      have hchar : ∀ (s : Bool → ℂˣ) (z : ℤ),
          ((TauCeti.torusCharacter s (fun j : Bool => if j then α else z) : ℂˣ) : ℂ) =
            (((s true) ^ α * (s false) ^ z : ℂˣ) : ℂ) := by
        intro s z
        rw [TauCeti.torusCharacter_def, Fintype.prod_bool]
        simp
      have hne : (((t true) ^ α * (t false) ^ (-(e i)) : ℂˣ) : ℂ) ≠
          (((t true) ^ α * (t false) ^ b : ℂˣ) : ℂ) := by
        intro h
        exact ht (Units.ext (by rw [hchar, hchar]; exact h))
      exact Module.Basis.repr_eq_zero_of_weight_ne B
        (κ := Unit) (f := fun _ => ρ t)
        (a := fun i _ => (((t true) ^ α * (t false) ^ (-(e i)) : ℂˣ) : ℂ))
        (c := fun _ => (((t true) ^ α * (t false) ^ b : ℂˣ) : ℂ))
        (fun i _ => hρ t i) (fun _ => hx t) (fun h => hne (congrFun h ()))
    exact (Module.Basis.mem_span_image B (s := {i | e i = -b}) (m := x)).mpr
      (fun i hi => by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hi (hker i hne))
  -- The monomial family is a basis for the polynomial-over instance of the projective line.
  have hOver : (⟨Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ
        ((MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 0)))⟩ :
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).Over (Spec (.of ℂ))) =
      Proj.polynomialOver ℂ (Fin 2) := by
    cases h : Proj.polynomialOver ℂ (Fin 2) with
    | ofHom f =>
      have hf : f = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) := by
        have h' := Proj.over_polynomial ℂ (Fin 2)
        change CategoryTheory.over _ _ (Proj.polynomialOver ℂ (Fin 2)) = _ at h'
        rw [h] at h'
        exact h'
      rw [hf, Proj.toSpecCoeff_def]
  cases q
  · -- H⁰
    have hval : ∀ (t : Bool → ℂˣ)
        (a : {a : Fin 2 → ℤ // (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α}),
        seidelLineCohomologyAction α false t ((cechMonomialBasisFamily 1 (-α)).1 a) =
          ((((t true) ^ α * (t false) ^ (-(a.val 1)) : ℂˣ) : ℂ)) •
            (cechMonomialBasisFamily 1 (-α)).1 a := by
      intro t a
      unfold seidelLineCohomologyAction
      dsimp only
      rw [MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hconstr _ _ _ _ a, Module.Basis.mk_apply]
    have hli : LinearIndependent ℂ (cechMonomialBasisFamily 1 (-α)).1 :=
      hOver ▸ (monomial_cech_cohomology_one (-α)).2.1.1
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (cechMonomialBasisFamily 1 (-α)).1) :=
      hOver ▸ (monomial_cech_cohomology_one (-α)).2.1.2.ge
    have hspan : seidelLineCohomologyWeightSpace α b false =
        Submodule.span ℂ ((cechMonomialBasisFamily 1 (-α)).1 '' {a : {a : Fin 2 → ℤ //
          (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α} | a.val 1 = -b}) := by
      rw [seidelLineCohomologyWeightSpace]
      apply le_antisymm
      · intro x hx
        rw [Representation.mem_weightSpace] at hx
        have hx' : ∀ t : Bool → ℂˣ,
            seidelLineCohomologyAction α false t x =
              (((t true) ^ α * (t false) ^ b : ℂˣ) : ℂ) • x := by
          intro t
          have h := hx t
          rwa [MonoidHom.coe_mk, OneHom.coe_mk] at h
        have hd := hdiag (Module.Basis.mk hli hsp) (fun a => a.val 1) _ ?_ x hx'
        · have himg : ((Module.Basis.mk hli hsp) '' {i : {a : Fin 2 → ℤ //
              (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α} | i.val 1 = -b}) =
              ((cechMonomialBasisFamily 1 (-α)).1 '' {i : {a : Fin 2 → ℤ //
              (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α} | i.val 1 = -b}) := by
            congr 1
            exact funext fun i => Module.Basis.mk_apply hli hsp i
          rw [himg] at hd
          exact hd
        · intro t a
          rw [Module.Basis.mk_apply]
          exact hval t a
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        change (cechMonomialBasisFamily 1 (-α)).1 i ∈
          (seidelLineCohomologyAction α false).weightSpace _
        rw [Representation.mem_weightSpace]
        intro t
        rw [MonoidHom.coe_mk, OneHom.coe_mk]
        have h1 := hval t i
        have h2 : -(i.val 1) = b := by rw [hi, neg_neg]
        rw [h2] at h1
        exact h1
    have hcond_of : ∀ (y : {a : {a : Fin 2 → ℤ //
        (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α} | a.val 1 = -b}), α ≤ b ∧ b ≤ 0 := by
      intro y
      have h0 : 0 ≤ y.val.val 0 := y.val.property.1 0
      have h1 : 0 ≤ y.val.val 1 := y.val.property.1 1
      have hs : y.val.val 0 + y.val.val 1 = -α := by
        have := y.val.property.2
        simpa [Fin.sum_univ_two] using this
      have hy : y.val.val 1 = -b := y.property
      omega
    by_cases hcond : α ≤ b ∧ b ≤ 0
    · rw [hspan]
      have hmem : Nonempty {a : {a : Fin 2 → ℤ //
          (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α} | a.val 1 = -b} := by
        refine ⟨⟨⟨fun j : Fin 2 => if j = 0 then b - α else -b, ?_, ?_⟩, ?_⟩⟩
        · intro j
          fin_cases j
          · simpa using (by omega : 0 ≤ b - α)
          · simpa using (by omega : 0 ≤ -b)
        · rw [Fin.sum_univ_two]
          simp
          omega
        · simp
      obtain ⟨a, ha⟩ := hmem
      let A : {a : {a : Fin 2 → ℤ //
          (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α} | a.val 1 = -b} := ⟨a, ha⟩
      have huniq : ∀ y : {a : {a : Fin 2 → ℤ //
          (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α} | a.val 1 = -b}, y = A := by
        intro y
        have hy0 : y.val.val 0 + y.val.val 1 = -α := by
          have := y.val.property.2
          simpa [Fin.sum_univ_two] using this
        have ha0 : A.val.val 0 + A.val.val 1 = -α := by
          have := A.val.property.2
          simpa [Fin.sum_univ_two] using this
        have hy1 : y.val.val 1 = -b := y.property
        have ha1 : A.val.val 1 = -b := A.property
        have h0 : y.val.val 0 = A.val.val 0 := by omega
        have h1 : y.val.val 1 = A.val.val 1 := by omega
        refine Subtype.ext (Subtype.ext (funext fun j => ?_))
        fin_cases j
        · exact h0
        · exact h1
      have hrange : ((cechMonomialBasisFamily 1 (-α)).1 '' {a : {a : Fin 2 → ℤ //
          (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α} | a.val 1 = -b}) =
          {(cechMonomialBasisFamily 1 (-α)).1 A.val} := by
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨A.val, A.property, rfl⟩, ?_⟩
        rintro y ⟨i, hi, rfl⟩
        rw [show i = A.val from congrArg Subtype.val (huniq ⟨i, hi⟩)]
      rw [hrange, if_pos hcond]
      exact finrank_span_singleton (hli.ne_zero A.val)
    · rw [hspan]
      have hempty : ((cechMonomialBasisFamily 1 (-α)).1 '' {a : {a : Fin 2 → ℤ //
          (∀ j, 0 ≤ a j) ∧ ∑ j, a j = -α} | a.val 1 = -b}) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro y ⟨i, hi, rfl⟩
        exact hcond (hcond_of ⟨i, hi⟩)
      rw [hempty, Submodule.span_empty, finrank_bot]
      simp [hcond]
  · -- H¹
    have hval : ∀ (t : Bool → ℂˣ)
        (a : {a : Fin 2 → ℤ // (∀ j, a j < 0) ∧ ∑ j, a j = -α}),
        seidelLineCohomologyAction α true t ((cechMonomialBasisFamily 1 (-α)).2 a) =
          ((((t true) ^ α * (t false) ^ (-(a.val 1)) : ℂˣ) : ℂ)) •
            (cechMonomialBasisFamily 1 (-α)).2 a := by
      intro t a
      unfold seidelLineCohomologyAction
      dsimp only
      rw [MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hconstr _ _ _ _ a, Module.Basis.mk_apply]
    have hli : LinearIndependent ℂ (cechMonomialBasisFamily 1 (-α)).2 :=
      hOver ▸ (monomial_cech_cohomology_one (-α)).2.2.1.1
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (cechMonomialBasisFamily 1 (-α)).2) :=
      hOver ▸ (monomial_cech_cohomology_one (-α)).2.2.1.2.ge
    have hspan : seidelLineCohomologyWeightSpace α b true =
        Submodule.span ℂ ((cechMonomialBasisFamily 1 (-α)).2 '' {a : {a : Fin 2 → ℤ //
          (∀ j, a j < 0) ∧ ∑ j, a j = -α} | a.val 1 = -b}) := by
      rw [seidelLineCohomologyWeightSpace]
      apply le_antisymm
      · intro x hx
        rw [Representation.mem_weightSpace] at hx
        have hx' : ∀ t : Bool → ℂˣ,
            seidelLineCohomologyAction α true t x =
              (((t true) ^ α * (t false) ^ b : ℂˣ) : ℂ) • x := by
          intro t
          have h := hx t
          rwa [MonoidHom.coe_mk, OneHom.coe_mk] at h
        have hd := hdiag (Module.Basis.mk hli hsp) (fun a => a.val 1) _ ?_ x hx'
        · have himg : ((Module.Basis.mk hli hsp) '' {i : {a : Fin 2 → ℤ //
              (∀ j, a j < 0) ∧ ∑ j, a j = -α} | i.val 1 = -b}) =
              ((cechMonomialBasisFamily 1 (-α)).2 '' {i : {a : Fin 2 → ℤ //
              (∀ j, a j < 0) ∧ ∑ j, a j = -α} | i.val 1 = -b}) := by
            congr 1
            exact funext fun i => Module.Basis.mk_apply hli hsp i
          rw [himg] at hd
          exact hd
        · intro t a
          rw [Module.Basis.mk_apply]
          exact hval t a
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        change (cechMonomialBasisFamily 1 (-α)).2 i ∈
          (seidelLineCohomologyAction α true).weightSpace _
        rw [Representation.mem_weightSpace]
        intro t
        rw [MonoidHom.coe_mk, OneHom.coe_mk]
        have h1 := hval t i
        have h2 : -(i.val 1) = b := by rw [hi, neg_neg]
        rw [h2] at h1
        exact h1
    have hcond_of : ∀ (y : {a : {a : Fin 2 → ℤ //
        (∀ j, a j < 0) ∧ ∑ j, a j = -α} | a.val 1 = -b}), 1 ≤ b ∧ b < α := by
      intro y
      have h0 : y.val.val 0 < 0 := y.val.property.1 0
      have h1 : y.val.val 1 < 0 := y.val.property.1 1
      have hs : y.val.val 0 + y.val.val 1 = -α := by
        have := y.val.property.2
        simpa [Fin.sum_univ_two] using this
      have hy : y.val.val 1 = -b := y.property
      omega
    by_cases hcond : 1 ≤ b ∧ b < α
    · rw [hspan]
      have hmem : Nonempty {a : {a : Fin 2 → ℤ //
          (∀ j, a j < 0) ∧ ∑ j, a j = -α} | a.val 1 = -b} := by
        refine ⟨⟨⟨fun j : Fin 2 => if j = 0 then b - α else -b, ?_, ?_⟩, ?_⟩⟩
        · intro j
          fin_cases j
          · simpa using (by omega : b - α < 0)
          · simpa using (by omega : -b < 0)
        · rw [Fin.sum_univ_two]
          simp
          omega
        · simp
      obtain ⟨a, ha⟩ := hmem
      let A : {a : {a : Fin 2 → ℤ //
          (∀ j, a j < 0) ∧ ∑ j, a j = -α} | a.val 1 = -b} := ⟨a, ha⟩
      have huniq : ∀ y : {a : {a : Fin 2 → ℤ //
          (∀ j, a j < 0) ∧ ∑ j, a j = -α} | a.val 1 = -b}, y = A := by
        intro y
        have hy0 : y.val.val 0 + y.val.val 1 = -α := by
          have := y.val.property.2
          simpa [Fin.sum_univ_two] using this
        have ha0 : A.val.val 0 + A.val.val 1 = -α := by
          have := A.val.property.2
          simpa [Fin.sum_univ_two] using this
        have hy1 : y.val.val 1 = -b := y.property
        have ha1 : A.val.val 1 = -b := A.property
        have h0 : y.val.val 0 = A.val.val 0 := by omega
        have h1 : y.val.val 1 = A.val.val 1 := by omega
        refine Subtype.ext (Subtype.ext (funext fun j => ?_))
        fin_cases j
        · exact h0
        · exact h1
      have hrange : ((cechMonomialBasisFamily 1 (-α)).2 '' {a : {a : Fin 2 → ℤ //
          (∀ j, a j < 0) ∧ ∑ j, a j = -α} | a.val 1 = -b}) =
          {(cechMonomialBasisFamily 1 (-α)).2 A.val} := by
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨A.val, A.property, rfl⟩, ?_⟩
        rintro y ⟨i, hi, rfl⟩
        rw [show i = A.val from congrArg Subtype.val (huniq ⟨i, hi⟩)]
      rw [hrange, if_pos hcond]
      exact finrank_span_singleton (hli.ne_zero A.val)
    · rw [hspan]
      have hempty : ((cechMonomialBasisFamily 1 (-α)).2 '' {a : {a : Fin 2 → ℤ //
          (∀ j, a j < 0) ∧ ∑ j, a j = -α} | a.val 1 = -b}) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro y ⟨i, hi, rfl⟩
        exact hcond (hcond_of ⟨i, hi⟩)
      rw [hempty, Submodule.span_empty, finrank_bot]
      simp [hcond]

end HodgeAtoms

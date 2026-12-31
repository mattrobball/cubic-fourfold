module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.structure_map
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_basechange_isomorphism
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "R6" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => homogeneousSubmodule (Fin 6) ℂ
local notation "Istd" => (Ideal.span {X (2 : Fin 6), X (3 : Fin 6), X (4 : Fin 6), X (5 : Fin 6)} :
  Ideal (MvPolynomial (Fin 6) ℂ))
local notation "P1" => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))
local notation "p1Base" => ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))

namespace HodgeAtoms

/-- Let `I` be a homogeneous ideal of `ℂ[x₀,…,x₅]` carried onto `(x₂,x₃,x₄,x₅)` by a `ℂ`-algebra
automorphism that sends each variable to a linear form. Then `Proj(R/I)` is isomorphic over
`Spec ℂ` to `Proj(R/(x₂,…,x₅))`, to `Proj ℂ[y₀,y₁]` and to the projective line `P^1_ℂ`, and the
restriction of `O_{P^5}(1)` to `Proj(R/I)` is the pullback of the native `O(1)` of `P^1_ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.line_model"]
theorem lineDegreeLineModel (I : Ideal R6) (hI : Ideal.IsHomogeneous 𝒜 I)
    (hIstd : Ideal.IsHomogeneous 𝒜 Istd)
    (e : R6 ≃ₐ[ℂ] R6) (he₁ : ∀ i, e (X i) ∈ 𝒜 1)
    (heI : Ideal.map (e : R6 →+* R6) I = Istd) :
    let B := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
    let Bstd := TauCeti.GradedAlgebra.quotientPiece 𝒜 Istd
    letI : GradedRing B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    letI : GradedRing Bstd := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 Istd hIstd
    let L := relativeProjOverComplex (R6 ⧸ I) B
    let Lstd := relativeProjOverComplex (R6 ⧸ Istd) Bstd
    let q : 𝒜 →+*ᵍ B :=
      { toRingHom := Ideal.Quotient.mk I
        map_mem := fun {_ _} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hx }
    let j : L.left ⟶ Proj 𝒜 := Proj.map q (by
      show (HomogeneousIdeal.irrelevant B).toIdeal ≤
        ((HomogeneousIdeal.irrelevant 𝒜).map q).toIdeal
      rw [HomogeneousIdeal.toIdeal_irrelevant_le]
      intro i hi y hy
      obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hy
      exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx))
    ∃ (eLines : L.left ≅ Lstd.left)
      (ePoly : Lstd.left ≅ Proj (homogeneousSubmodule (Fin 2) ℂ))
      (eP1 : L.left ≅ P1),
      eLines.hom ≫ Lstd.hom = L.hom ∧
      ePoly.hom ≫
          (Proj.toSpecZero (homogeneousSubmodule (Fin 2) ℂ) ≫
            (Scheme.Spec.mapIso
              (ProjectiveSpace.degreeZeroEquiv (Fin 2) ℂ).toCommRingCatIso.op).symm.hom) =
        Lstd.hom ∧
      eP1.hom ≫ p1Base = L.hom ∧
      Nonempty ((Scheme.Modules.pullback j).obj (Proj.twistingSheaf 𝒜 1) ≅
        (Scheme.Modules.pullback eP1.hom).obj
          ((Scheme.Modules.pullback
            (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
              (terminal.from (Proj (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
            (Proj.twistingSheaf (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1))) := by
  classical
  intro B Bstd L Lstd q j
  letI : Algebra (ULift.{0} ℤ) ℂ := ULift.algebra' ℤ ℂ
  letI : GradedAlgebra B := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  letI : GradedAlgebra Bstd := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 Istd hIstd
  -- An algebra homomorphism from a polynomial ring sending each variable into the degree-one
  -- piece of a grading preserves all homogeneous pieces.
  have hpres : ∀ {σ : Type} {B' : Type} [CommRing B'] [Algebra ℂ B']
      {ℬ : ℕ → Submodule ℂ B'} [GradedAlgebra ℬ]
      (φ : MvPolynomial σ ℂ →ₐ[ℂ] B'), (∀ i, φ (X i) ∈ ℬ 1) → ∀ (n : ℕ)
      (p : MvPolynomial σ ℂ), p ∈ homogeneousSubmodule σ ℂ n → φ p ∈ ℬ n := by
    intro σ B' _ _ ℬ _ φ hφ n p hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    have hφeq : φ = MvPolynomial.aeval (fun i => φ (X i)) :=
      MvPolynomial.algHom_ext fun i => by simp
    have h1mem : (1 : B') ∈ ℬ 0 := SetLike.one_mem_graded ℬ
    have hpow : ∀ (k : ℕ) {x : B'}, x ∈ ℬ 1 → x ^ k ∈ ℬ k := by
      intro k
      induction k with
      | zero => intro x _; simpa using h1mem
      | succ k ih =>
        intro x hx
        rw [pow_succ]
        exact SetLike.mul_mem_graded (ih hx) hx
    have hprod : ∀ (d : σ →₀ ℕ),
        (∏ i ∈ d.support, (φ (X i)) ^ (d i)) ∈ ℬ (∑ i ∈ d.support, d i) := by
      intro d
      induction d.support using Finset.induction with
      | empty => simpa using h1mem
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        exact SetLike.mul_mem_graded (hpow _ (hφ i)) ih
    rw [hφeq, MvPolynomial.as_sum p, map_sum]
    apply Submodule.sum_mem
    intro d hd
    rw [MvPolynomial.aeval_monomial]
    have h0 : algebraMap ℂ B' (p.coeff d) ∈ ℬ 0 := by
      rw [← SetLike.GradeZero.coe_algebraMap ℬ]
      exact SetLike.coe_mem _
    have h1 := hprod d
    rw [(MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support hp hd).symm] at h1
    show (algebraMap ℂ B' (p.coeff d) * ∏ i ∈ d.support, (φ (X i)) ^ (d i)) ∈ ℬ n
    simpa using SetLike.mul_mem_graded h0 h1
  have he_deg : ∀ (n : ℕ) (p : R6), p ∈ 𝒜 n → (e p) ∈ 𝒜 n :=
    fun n p hp => hpres e.toAlgHom he₁ n p hp
  have he_symm₁ : ∀ i, e.symm (X i) ∈ 𝒜 1 := by
    have hV : Module.Finite ℂ (𝒜 1) :=
      Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 6) ℂ 1)
    haveI := hV
    let E' : (𝒜 1) →ₗ[ℂ] (𝒜 1) :=
      { toFun := fun v => ⟨e v, he_deg 1 v v.2⟩
        map_add' := fun a b => Subtype.ext (map_add (e : R6 →ₐ[ℂ] R6) (a : R6) (b : R6))
        map_smul' := fun r a => Subtype.ext (map_smul (e : R6 →ₐ[ℂ] R6) r (a : R6)) }
    have hE'inj : Function.Injective E' := by
      intro a b h
      apply Subtype.ext
      apply e.injective
      exact congrArg Subtype.val h
    have hE'surj : Function.Surjective E' := LinearMap.surjective_of_injective hE'inj
    intro i
    obtain ⟨v, hv⟩ := hE'surj ⟨X i, MvPolynomial.isHomogeneous_X ℂ i⟩
    have hev : e v = X i := congrArg Subtype.val hv
    have : e.symm (X i) = v := by
      rw [← hev]
      exact AlgEquiv.symm_apply_apply e v
    exact this ▸ v.2
  have he_symm_deg : ∀ (n : ℕ) (p : R6), p ∈ 𝒜 n → (e.symm p) ∈ 𝒜 n :=
    fun n p hp => hpres e.symm.toAlgHom he_symm₁ n p hp
  -- The two quotient algebra homs induced by `e` and its inverse, and the graded ring homs.
  have hle1 : I ≤ Ideal.comap (e : R6 →+* R6) Istd := by
    intro x hx
    rw [Ideal.mem_comap, ← heI]
    exact Ideal.mem_map_of_mem _ hx
  have hmap2 : Ideal.map (e.symm : R6 →+* R6) Istd = I := by
    rw [← heI, Ideal.map_map]
    have hcomp : (e.symm : R6 →+* R6).comp (e : R6 →+* R6) = RingHom.id R6 :=
      RingHom.ext fun x => AlgEquiv.symm_apply_apply e x
    rw [hcomp, Ideal.map_id]
  have hle2 : Istd ≤ Ideal.comap (e.symm : R6 →+* R6) I := by
    intro x hx
    rw [Ideal.mem_comap]
    exact hmap2 ▸ Ideal.mem_map_of_mem _ hx
  let f₀ : (R6 ⧸ Istd) →ₐ[ℂ] (R6 ⧸ I) := Ideal.quotientMapₐ I e.symm.toAlgHom hle2
  let g₀ : (R6 ⧸ I) →ₐ[ℂ] (R6 ⧸ Istd) := Ideal.quotientMapₐ Istd e.toAlgHom hle1
  have f₀_mk : ∀ x : R6, f₀ (Ideal.Quotient.mk Istd x) = Ideal.Quotient.mk I (e.symm x) := by
    intro x
    show Ideal.quotientMapₐ I e.symm.toAlgHom hle2 (Ideal.Quotient.mk Istd x) = _
    exact Ideal.quotient_map_mkₐ I e.symm.toAlgHom hle2 (x := x)
  have g₀_mk : ∀ x : R6, g₀ (Ideal.Quotient.mk I x) = Ideal.Quotient.mk Istd (e x) := by
    intro x
    show Ideal.quotientMapₐ Istd e.toAlgHom hle1 (Ideal.Quotient.mk I x) = _
    exact Ideal.quotient_map_mkₐ Istd e.toAlgHom hle1 (x := x)
  let f : Bstd →+*ᵍ B :=
    { toRingHom := f₀.toRingHom
      map_mem := fun {n} y hy => by
        obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 Istd).1 hy
        exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).2
          ⟨e.symm x, he_symm_deg n x hx, (f₀_mk x).symm⟩ }
  let g : B →+*ᵍ Bstd :=
    { toRingHom := g₀.toRingHom
      map_mem := fun {n} y hy => by
        obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hy
        exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 Istd).2
          ⟨e x, he_deg n x hx, (g₀_mk x).symm⟩ }
  have hfg : Function.RightInverse g f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    show f₀ (g₀ (Ideal.Quotient.mk I x)) = Ideal.Quotient.mk I x
    rw [g₀_mk, f₀_mk, AlgEquiv.symm_apply_apply]
  have hgf : Function.LeftInverse g f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    show g₀ (f₀ (Ideal.Quotient.mk Istd x)) = Ideal.Quotient.mk Istd x
    rw [f₀_mk, g₀_mk, AlgEquiv.apply_symm_apply]
  let eLines : L.left ≅ Lstd.left := Proj.mapIso f g hfg hgf
  have halg1 : ∀ r : ℂ, f₀ (algebraMap ℂ (R6 ⧸ Istd) r) = algebraMap ℂ (R6 ⧸ I) r :=
    fun r => AlgHom.commutes f₀ r
  have hR1 : ∀ r : ℂ, f.gradedZeroRingHom (algebraMap ℂ (Bstd 0) r) = algebraMap ℂ (B 0) r := by
    intro r
    apply Subtype.ext
    show f₀ ((algebraMap ℂ (Bstd 0) r : Bstd 0) : R6 ⧸ Istd) =
      ((algebraMap ℂ (B 0) r : B 0) : R6 ⧸ I)
    rw [SetLike.GradeZero.coe_algebraMap Bstd r, SetLike.GradeZero.coe_algebraMap B r]
    exact halg1 r
  have h1 : eLines.hom ≫ Lstd.hom = L.hom := by
    rw [Proj.mapIso_hom]
    exact Proj.map_toSpecCoeff Bstd f _ hR1
  -- The standard quotient `R6 ⧸ Istd` is the polynomial ring in the two remaining variables.
  have hIstd_eq : Istd = Ideal.span (X '' ({2, 3, 4, 5} : Set (Fin 6))) := by
    show Ideal.span {X 2, X 3, X 4, X 5} = Ideal.span (X '' ({2, 3, 4, 5} : Set (Fin 6)))
    congr 1
    simp [Set.image_insert_eq]
  have hc : ∀ i : {i : Fin 6 // i ∉ ({2, 3, 4, 5} : Set (Fin 6))}, i.1.val < 2 := by
    intro i
    have h : (i.1 : Fin 6) ∉ ({2, 3, 4, 5} : Set (Fin 6)) := i.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    obtain ⟨h2, h3, h4, h5⟩ := h
    have e2 : i.1.val ≠ 2 := fun hh => h2 (Fin.ext hh)
    have e3 : i.1.val ≠ 3 := fun hh => h3 (Fin.ext hh)
    have e4 : i.1.val ≠ 4 := fun hh => h4 (Fin.ext hh)
    have e5 : i.1.val ≠ 5 := fun hh => h5 (Fin.ext hh)
    omega
  have hc' : ∀ j : Fin 2, (⟨j.val, by omega⟩ : Fin 6) ∉ ({2, 3, 4, 5} : Set (Fin 6)) := by
    intro j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
    all_goals have hv := congrArg Fin.val hh; simp at hv; omega
  let c : {i : Fin 6 // i ∉ ({2, 3, 4, 5} : Set (Fin 6))} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.1.val, hc i⟩
      invFun := fun j => ⟨⟨j.val, by omega⟩, hc' j⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  let E : (R6 ⧸ Istd) ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    (Ideal.quotientEquivAlgOfEq ℂ hIstd_eq).trans
      ((MvPolynomial.quotientSpanXImageEquiv ℂ ({2, 3, 4, 5} : Set (Fin 6))).trans
        (MvPolynomial.renameEquiv ℂ c))
  have hu₁ : ∀ j : Fin 2, E.symm (X j) ∈ Bstd 1 := by
    intro j
    have h : E.symm (X j) = Ideal.Quotient.mk Istd (X ((c.symm j).val)) := by
      simp [E, hIstd_eq, Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk,
        MvPolynomial.quotientSpanXImageEquiv_symm_X, MvPolynomial.renameEquiv_symm,
        MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [h]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 Istd (MvPolynomial.isHomogeneous_X ℂ _)
  let u : homogeneousSubmodule (Fin 2) ℂ →+*ᵍ Bstd :=
    { toRingHom := E.symm.toRingHom
      map_mem := fun {n} x hx => hpres E.symm.toAlgHom hu₁ n x hx }
  have hv_mem : ∀ {n : ℕ} {y : R6 ⧸ Istd}, y ∈ Bstd n → E y ∈ homogeneousSubmodule (Fin 2) ℂ n := by
    intro n y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 Istd).1 hy
    have hψ : ∀ i : Fin 6, (E.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Istd)) (X i) ∈
        homogeneousSubmodule (Fin 2) ℂ 1 := by
      intro i
      by_cases hi : i ∈ ({2, 3, 4, 5} : Set (Fin 6))
      · have h0 : Ideal.Quotient.mk Istd (X i) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, hIstd_eq]
          exact Ideal.subset_span (Set.mem_image_of_mem X hi)
        show E (Ideal.Quotient.mk Istd (X i)) ∈ homogeneousSubmodule (Fin 2) ℂ 1
        rw [h0, map_zero]
        exact (homogeneousSubmodule (Fin 2) ℂ 1).zero_mem
      · have hE : E (Ideal.Quotient.mk Istd (X i)) = X (c ⟨i, hi⟩) := by
          simp [E, hi, Ideal.quotientEquivAlgOfEq_mk,
            MvPolynomial.quotientSpanXImageEquiv_mk_X_of_notMem,
            MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        show E (Ideal.Quotient.mk Istd (X i)) ∈ homogeneousSubmodule (Fin 2) ℂ 1
        rw [hE]
        exact MvPolynomial.isHomogeneous_X ℂ _
    have h := hpres (E.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Istd)) hψ n x hx
    show E (Ideal.Quotient.mk Istd x) ∈ homogeneousSubmodule (Fin 2) ℂ n
    exact h
  let v : Bstd →+*ᵍ homogeneousSubmodule (Fin 2) ℂ :=
    { toRingHom := E.toRingHom
      map_mem := fun {n} y hy => hv_mem hy }
  have hfg2 : Function.RightInverse v u := by
    intro y
    show E.symm (E y) = y
    exact E.symm_apply_apply y
  have hgf2 : Function.LeftInverse v u := by
    intro x
    show E (E.symm x) = x
    exact E.apply_symm_apply x
  let ePoly : Lstd.left ≅ Proj (homogeneousSubmodule (Fin 2) ℂ) := Proj.mapIso u v hfg2 hgf2
  have halg2 : ∀ r : ℂ, E.symm (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) r) =
      algebraMap ℂ (R6 ⧸ Istd) r :=
    fun r => AlgHom.commutes E.symm.toAlgHom r
  have hR2 : ∀ r : ℂ, u.gradedZeroRingHom
      (algebraMap ℂ (homogeneousSubmodule (Fin 2) ℂ 0) r) = algebraMap ℂ (Bstd 0) r := by
    intro r
    apply Subtype.ext
    show E.symm ((algebraMap ℂ (homogeneousSubmodule (Fin 2) ℂ 0) r :
        homogeneousSubmodule (Fin 2) ℂ 0) : MvPolynomial (Fin 2) ℂ) =
      ((algebraMap ℂ (Bstd 0) r : Bstd 0) : R6 ⧸ Istd)
    rw [SetLike.GradeZero.coe_algebraMap (homogeneousSubmodule (Fin 2) ℂ) r,
      SetLike.GradeZero.coe_algebraMap Bstd r]
    exact halg2 r
  have h2core : ePoly.hom ≫ Proj.toSpecCoeff (homogeneousSubmodule (Fin 2) ℂ) = Lstd.hom := by
    rw [Proj.mapIso_hom]
    exact Proj.map_toSpecCoeff (homogeneousSubmodule (Fin 2) ℂ) u _ hR2
  have h2 : ePoly.hom ≫ (Proj.toSpecZero (homogeneousSubmodule (Fin 2) ℂ) ≫
      (Scheme.Spec.mapIso (ProjectiveSpace.degreeZeroEquiv (Fin 2) ℂ).toCommRingCatIso.op).symm.hom) =
      Lstd.hom := by
    rw [lineDegreeStructureMap (Fin 2) ℂ]
    exact h2core
  -- The identification of `Proj ℂ[y₀,y₁]` with the native projective line.
  let p1map : Proj (homogeneousSubmodule (Fin 2) ℂ) ⟶ P1 :=
    pullback.lift (Proj.projToSpec (Fin 2) ℂ) (Proj.projMap (Fin 2) (ULift.{0} ℤ) ℂ)
      (by apply terminal.hom_ext)
  haveI : IsIso p1map := HodgeAtoms.polynomialProjectiveLineBaseChange_isIso
  let p1iso : Proj (homogeneousSubmodule (Fin 2) ℂ) ≅ P1 := asIso p1map
  let eP1 : L.left ≅ P1 := eLines ≪≫ ePoly ≪≫ p1iso
  have hp1fst : p1iso.hom ≫ p1Base = Proj.projToSpec (Fin 2) ℂ :=
    pullback.lift_fst _ _ _
  have h3 : eP1.hom ≫ p1Base = L.hom := by
    have he : eP1.hom = eLines.hom ≫ ePoly.hom ≫ p1iso.hom := by
      rw [Iso.trans_hom, Iso.trans_hom]
    rw [he, Category.assoc, Category.assoc, hp1fst]
    have hpt : Proj.projToSpec (Fin 2) ℂ = Proj.toSpecCoeff (homogeneousSubmodule (Fin 2) ℂ) := by
      simp only [Proj.projToSpec, Proj.toSpecCoeff_def]
    rw [hpt, h2core]
    exact h1
  -- Twisting sheaf: the pullbacks of `O(1)` along each of the comparison maps.
  have hcoverA : ⨆ i : Fin 6, Proj.basicOpen 𝒜 (X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top 𝒜 X (Proj.irrelevant_le_span_range_X (Fin 6) ℂ)
  have hcover2 : ⨆ i : Fin 2, Proj.basicOpen (homogeneousSubmodule (Fin 2) ℂ) (X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin 2) ℂ) X
      (Proj.irrelevant_le_span_range_X (Fin 2) ℂ)
  have hcoverZ : ⨆ i : Fin 2, Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) (X i) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) X
      (Proj.irrelevant_le_span_range_X (Fin 2) (ULift.{0} ℤ))
  have isoA : (Scheme.Modules.pullback j).obj (Proj.twistingSheaf 𝒜 1) ≅ Proj.twistingSheaf B 1 :=
    Proj.pullbackTwistingSheafIso q _ X (fun i => MvPolynomial.isHomogeneous_X _ i) hcoverA 1
  let IstdH : HomogeneousIdeal 𝒜 := ⟨Istd, hIstd⟩
  have haBstd : ∀ j : Fin 6, Ideal.Quotient.mk Istd (X j) ∈ Bstd 1 :=
    fun j => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 Istd (MvPolynomial.isHomogeneous_X ℂ j)
  have hcoverBstd : ⨆ j : Fin 6, Proj.basicOpen Bstd (Ideal.Quotient.mk Istd (X j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top Bstd (fun j => Ideal.Quotient.mk Istd (X j))
      IstdH.irrelevant_le_span_range_mk_X
  have isoB : (Scheme.Modules.pullback eLines.hom).obj (Proj.twistingSheaf Bstd 1) ≅
      Proj.twistingSheaf B 1 := by
    rw [Proj.mapIso_hom]
    exact Proj.pullbackTwistingSheafIso f _ (fun j => Ideal.Quotient.mk Istd (X j)) haBstd hcoverBstd 1
  have isoC : (Scheme.Modules.pullback ePoly.hom).obj
      (Proj.twistingSheaf (homogeneousSubmodule (Fin 2) ℂ) 1) ≅ Proj.twistingSheaf Bstd 1 := by
    rw [Proj.mapIso_hom]
    exact Proj.pullbackTwistingSheafIso u _ X (fun i => MvPolynomial.isHomogeneous_X _ i) hcover2 1
  have isoD : (Scheme.Modules.pullback (Proj.projMap (Fin 2) (ULift.{0} ℤ) ℂ)).obj
      (Proj.twistingSheaf (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1) ≅
      Proj.twistingSheaf (homogeneousSubmodule (Fin 2) ℂ) 1 :=
    Proj.pullbackTwistingSheafIso (Proj.gradedMap (ULift.{0} ℤ) ℂ)
      (Proj.irrelevant_le_map_gradedMap (Fin 2) (ULift.{0} ℤ) ℂ) X
      (fun i => MvPolynomial.isHomogeneous_X _ i) hcoverZ 1
  have hsnd : p1iso.hom ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) =
      Proj.projMap (Fin 2) (ULift.{0} ℤ) ℂ := by
    show pullback.lift (Proj.projToSpec (Fin 2) ℂ) (Proj.projMap (Fin 2) (ULift.{0} ℤ) ℂ) _ ≫
      pullback.snd _ _ = _
    exact pullback.lift_snd _ _ _
  have w : (Scheme.Modules.pullback j).obj (Proj.twistingSheaf 𝒜 1) ≅
      (Scheme.Modules.pullback eP1.hom).obj ((Scheme.Modules.pullback
        (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
        (Proj.twistingSheaf (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)) := by
    have hstep6 : (Scheme.Modules.pullback p1iso.hom).obj ((Scheme.Modules.pullback
          (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
            (terminal.from (Proj (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
          (Proj.twistingSheaf (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)) ≅
        Proj.twistingSheaf (homogeneousSubmodule (Fin 2) ℂ) 1 :=
      (Scheme.Modules.pullbackComp _ _).app _ ≪≫
        eqToIso (congrArg (fun φ => (Scheme.Modules.pullback φ).obj _) hsnd) ≪≫ isoD
    have hassoc : (eLines.hom ≫ ePoly.hom) ≫ p1iso.hom = eP1.hom := by
      rw [Iso.trans_hom, Iso.trans_hom, Category.assoc]
    refine isoA ≪≫ isoB.symm ≪≫ ?_
    refine (Scheme.Modules.pullback eLines.hom).mapIso isoC.symm ≪≫ ?_
    refine (Scheme.Modules.pullbackComp _ _).app _ ≪≫ ?_
    refine (Scheme.Modules.pullback (eLines.hom ≫ ePoly.hom)).mapIso hstep6.symm ≪≫ ?_
    refine (Scheme.Modules.pullbackComp _ _).app _ ≪≫ ?_
    exact eqToIso (congrArg (fun φ => (Scheme.Modules.pullback φ).obj _) hassoc)
  exact ⟨eLines, ePoly, eP1, h1, h2, h3, ⟨w⟩⟩

end HodgeAtoms

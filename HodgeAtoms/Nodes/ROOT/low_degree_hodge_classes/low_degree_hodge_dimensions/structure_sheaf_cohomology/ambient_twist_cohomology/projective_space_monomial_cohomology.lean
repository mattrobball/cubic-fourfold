module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ordered_cech_complex.degree_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_laurent_cech_comparisonChild1
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.ambient_twist_cohomology.projective_space_monomial_cohomology.h0_polynomial_identification
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.ambient_twist_cohomology.projective_space_monomial_cohomology.top_laurent_basis_identification

@[expose] public section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Let `R = C[x_0,x_1,x_2,x_3,x_4,x_5]` with its total-degree grading, let `P = Proj(R)`, and for each integer `k` let `O_P(k)` be the quasi-coherent sheaf on `P` associated to the graded `R`-module `R(k)`, where `R(k)_n = R_{n+k}`. Let `U_i = D_+(x_i)` for `i = 0,1,2,3,4,5` be the standard affine open cover of `P`. Then for every integer `k` the sheaf cohomology `H^q(P,O_P(k))` (right derived functors of global sections) satisfies: (i) `H^0(P,O_P(k))` is canonically isomorphic as a `C`-vector space to the space `R_k` of homogeneous polynomials of degree `k` when `k >= 0` and is zero when `k < 0`; (ii) `H^q(P,O_P(k)) = 0` for `0 < q < 5` and for `q > 5`; and (iii) `H^5(P,O_P(k))` has a `C`-basis indexed by the tuples `(a_0,...,a_5)` of positive integers with `a_0+...+a_5 = -k`, given by the images under the canonical Cech-to-cohomology isomorphism of the Cech classes on `U_0 ∩ ... ∩ U_5` represented by the Laurent monomials `x_0^{-a_0}x_1^{-a_1}...x_5^{-a_5}`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.ambient_twist_cohomology.projective_space_monomial_cohomology"]
theorem projective_space_monomial_cohomology (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    -- `O_P(k)` as a sheaf of abelian groups, the standard cover `U_i = D_+(x_i)`, and
    -- `U_0 ∩ ... ∩ U_5`
    let F_sh : Sheaf (Opens.grothendieckTopology (Proj A).toTopCat) AddCommGrpCat.{0} :=
      (SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F
    let U : Fin 6 → Opens (Proj A).toTopCat := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let hU : IsOpenCover U := proj_mvPolynomial_iSup_basicOpen_X_eq_top
    let U05 : Opens (Proj A).toTopCat := ⨅ i : Fin 6, U i
    let E5 := {a : Fin 6 → ℤ // (∀ i, 0 < a i) ∧ ∑ i, a i = -k}
    -- the Laurent monomial `x^{-a} = 1 / (x_0^{a_0} ... x_5^{a_5})` as a section of `O_P(k)`
    -- on `U_0 ∩ ... ∩ U_5`
    let xinv : E5 → Γ(F, U05) := fun a =>
      projLaurentMonomialSection 5 k (fun i => -a.1 i)
        (by simp [Finset.sum_neg_distrib, a.2.2]) U05 (fun i _ => iInf_le U i) (1 : ℂ)
    -- the ordered Čech `5`-cochain whose value on the (unique) increasing `6`-tuple is `x^{-a}`
    let K := (strictMonoCechComplexFunctor U).obj F_sh.obj
    let c : E5 → K.X 5 := fun a => (orderedCechDegreeIso F_sh.obj U 5).hom.hom fun t =>
      F.presheaf.map (homOfLE (show (⨅ b : Fin 6, U (t b)) ≤ U05 from le_iInf fun i => by
          obtain ⟨b, rfl⟩ := Finite.injective_iff_surjective.mp t.injective i
          exact iInf_le (fun b : Fin 6 => U (t b)) b)).op (xinv a)
    -- the canonical Čech-to-cohomology map, through the ordered-to-full Čech cochain map
    let comp : K.homology 5 →+ TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5 :=
      (HodgeAtoms.cechToSheafCohomologyComparison (Proj A).toTopCat (Fin 6) U hU F_sh 5).comp
        (HomologicalComplex.homologyMap ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj) 5).hom
    -- (i) `H^0` is `R_k` via `r ↦ r/1`; (iii) `b a` is the image of the Čech class of the
    -- cocycle `z` lifting `c a` (every ordered `5`-cochain is a cocycle)
    (∀ hk : 0 ≤ k, ∃ e : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ k.toNat ≃ₗ[ℂ]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0,
        ∀ r, Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ (Proj A) F (e r) =
          Proj.toTwistingSheaf A (Int.toNat_of_nonneg hk) ⊤ r) ∧
      (k < 0 → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0)) ∧
      (∀ q : ℕ, 0 < q → q < 5 → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q)) ∧
      (∀ q : ℕ, 5 < q → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q)) ∧
      (∃ b : Module.Basis E5 ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5),
        ∀ a, ∃ z : K.cycles 5, (K.iCycles 5).hom z = c a ∧ b a = comp ((K.homologyπ 5).hom z)) ∧
      ((-6 : ℤ) < k → IsEmpty E5 ∧ Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5)) := by
  intro A p F F_sh U hU U05 E5 xinv K c comp
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  let bSym := Pi.basisFun ℂ (Fin 6)
  let fSym := (basisProjComparison ℂ (Fin 6 → ℂ) (Fin 6) bSym).inv
  let Fsym := Proj.twistingSheaf
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 6 → ℂ)) k
  obtain ⟨τ⟩ := twistingSheaf_iso_pushforward_projSym ℂ 5 k
  have transfer (q : ℕ)
      (h : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fsym q)) :
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) := by
    let := h
    let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ τ q
    let ep := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso fSym Fsym q
    exact (e.toEquiv.trans ep.addCommGroupIsoToAddEquiv.toEquiv).subsingleton
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk
    let t := Proj.toTwistingSheaf A (Int.toNat_of_nonneg hk) ⊤
    have hlin (r : ℂ) (f : A k.toNat) : t (r • f) = r • t f := by
      refine Proj.twistingSheaf.ext fun (x : (⊤ : (Proj A).Opens)) => ?_
      rw [Scheme.Modules.base_smul_globalSections, Proj.twistingSheaf.smul_apply]
      have hr :
          ((Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) r).val x).val =
            Localization.mk (algebraMap ℂ (MvPolynomial (Fin 6) ℂ) r) 1 := by
        rw [Scheme.Modules.baseRingToGlobalSections_apply]
        change ((p.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv r)).val x).val = _
        simpa only [Proj.toSpecCoeff_def] using Proj.val_toSpecCoeff_appTop_apply A r x
      rw [hr]
      simp only [t, Proj.toTwistingSheaf_apply_apply, Localization.mk_mul, one_mul,
        Submodule.coe_smul, Algebra.smul_def]
    let e : A k.toNat ≃ₗ[ℂ] Γ(F, ⊤) :=
      LinearEquiv.ofBijective
        { toFun := t
          map_add' := map_add t
          map_smul' := hlin }
        (projectiveSpaceH0PolynomialIdentification k hk)
    let e₀ := Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ (Proj A) F
    refine ⟨e.trans e₀.symm, fun r => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  · intro hk
    exact transfer 0 (TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hk bSym)
  · intro q hq₀ hq₅
    exact transfer q (bSym.subsingleton_cohomology_twistingSheaf_of_lt_card k hq₀ (by
      simp only [Fintype.card_fin]
      omega))
  · intro q hq₅
    exact projMvPolynomial_subsingleton_cohomology ℂ 5 F q hq₅
  · let : Module ℂ ↑(K.homology 5) :=
      Eq.mpr (congrArg (fun C : CochainComplex AddCommGrpCat ℕ =>
        Module ℂ ↑(C.homology 5)) (ordered_complex_identification k))
        (orderedCechAlgebraicHomologyModule k 5)
    obtain ⟨b, hb⟩ := projectiveSpaceTopLaurentBasisIdentification k
    obtain ⟨e, he⟩ := algebraic_cech_comparison k 5
    refine ⟨b.map e, fun a => ?_⟩
    obtain ⟨z, hz, hclass⟩ := hb a
    refine ⟨z, hz, ?_⟩
    rw [Module.Basis.map_apply, hclass]
    exact DFunLike.congr_fun he _
  · intro hk
    have hk' : -(Fintype.card (Fin 6) : ℤ) < k := by
      simp only [Fintype.card_fin]
      omega
    refine ⟨?_, transfer 5 (bSym.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      hk' (by decide))⟩
    refine ⟨fun a => ?_⟩
    have hs : (∑ i : Fin 6, (1 : ℤ)) ≤ ∑ i, a.1 i :=
      Finset.sum_le_sum fun i hi => by
        have hpos := a.2.1 i
        omega
    rw [a.2.2] at hs
    norm_num at hs
    omega

end HodgeAtoms

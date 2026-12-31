module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.castelnuovo_mumford_regular_ideal_sheaf
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
import HodgeAtoms.Nodes.«def».concept.castelnuovo_mumford_regular_ideal_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_kernel_type.projective_space_locally_noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import Hironaka.Scheme.Modules.IdealSheafFinite
import StacksFrontier.AlgebraicGeometry.StrictTransform.AffineChartHypotheses
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Fibers.TotalDimension
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.Rigidity
import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Trivialized
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import StacksFrontier.AlgebraicGeometry.Thickenings.Conormal
import StacksFrontier.AlgebraicGeometry.SectionsIso.Descent

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

universe u

local notation "Poly(" K "," n ")" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
local notation "PSpace(" K "," n ")" => Proj (Poly(K, n))

/-- Positive cohomology of `O(m)` on `P^e_K` vanishes whenever `m > -(e+1)`.
Route: compare `Proj` of polynomials to `Proj` of the symmetric algebra via
`basisProjComparison`, then apply
`Module.Basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.genus_zero_image_ideal_regular.twisting_pos_cohomology"]
theorem genusZeroCompleteSeries_twisting_pos_cohomology
    (K : Type u) [Field K] (e : ℕ) (m : ℤ) (hm : -(e + 1 : ℤ) < m)
    (q : ℕ) (hq : 0 < q) :
    Subsingleton
      (Scheme.Modules.Cohomology (Proj.twistingSheaf (Poly(K, e)) m) q) := by
  let := (show (PSpace(K, e)).Over (Spec (.of K)) from
    ⟨(relativeProjOverComplex (R := K) (A := MvPolynomial (Fin (e + 1)) K)
      (𝒜 := Poly(K, e))).hom⟩)
  let comparison := basisProjComparison.{u, 0} K (Fin (e + 1) → K) (Fin (e + 1))
    (Pi.basisFun K (Fin (e + 1)))
  have : comparison.inv.IsOver (Spec (.of K)) := projMvPolynomialIsoProjSym_inv_isOver K e
  obtain ⟨iso⟩ := twistingSheaf_iso_pushforward_projSym K e m
  have hS : Subsingleton (Scheme.Modules.Cohomology (Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (e + 1) → K)) m) q) :=
    (Pi.basisFun K (Fin (e + 1))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by simpa using hm) hq
  have h2 := comparison.inv.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K
    (Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (e + 1) → K)) m) q
  exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K iso q).toEquiv.subsingleton_congr.mpr
    (h2.toEquiv.subsingleton_congr.mpr hS)

/-- Complete-series coordinates make the tensored restriction surjective on `H^0` for `O(1)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.genus_zero_image_ideal_regular.sections_surjective"]
theorem genusZeroCompleteSeries_sections_surjective
    {K : Type u} [Field K] [IsAlgClosed K] {n e : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (_hgenus : Stack.GenusZero P.toBase)
    (L : InvertibleSheaf P.total)
    (_hRank : Module.finrank K Γ(L.obj, ⊤) = e + 1)
    (_hVery : IsVeryAmple K P.total L)
    (b : Module.Basis (Fin (e + 1)) K Γ(L.obj, ⊤))
    (j : P.total ⟶ PSpace(K, e)) (_hj : IsClosedImmersion j)
    (_hBase : j ≫ Proj.toSpecZero (Poly(K, e)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (Poly(K, e) 0))) = P.toBase)
    (_hCoordinates : ∃ α : (Scheme.Modules.pullback j).obj
      (Proj.twistingSheaf (Poly(K, e)) 1) ≅ L.obj,
        ∀ a : Fin (e + 1), α.hom.app ⊤
          (j.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = b a)
    (Ok : (PSpace(K, e)).Modules)
    [Ok.IsLocallyFree] [Ok.IsFiniteType]
    (_hOk : Ok = Proj.twistingSheaf (Poly(K, e)) 1) :
    Function.Surjective
      (Scheme.Modules.cohomologyMap
        (((ShortComplex.mk _ _ j.ker.sheafι_toPushforwardSubscheme).map
          (tensorLeft (C := (PSpace(K, e)).Modules) Ok)).g) 0) := by
  haveI := _hj
  obtain ⟨α, hα⟩ := _hCoordinates
  obtain ⟨e1, he1⟩ := Stacks.AlgebraicGeometry.exists_iso_subscheme_ker j j.ker rfl
  haveI hloc : IsLocallyNoetherian (PSpace(K, e)) := projective_space_locally_noetherian K e
  haveI : Ok.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsLocallyFree Ok
  haveI : SheafOfModules.IsCoherent Ok := HodgeAtoms.qc_finite_type_is_coherent_module Ok
  have hfp : Ok.IsFinitePresentation := SheafOfModules.IsCoherent.isFinitePresentation Ok
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (PSpace(K, e)) :=
    ⟨Ok, ⟨inferInstance, hfp⟩⟩
  have hS1 : Function.Surjective
      (j.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)) := by
    have hσ : ∀ c : K,
        (j.appLE ⊤ ⊤ (by simp)).hom
          ((Proj.toSpecCoeff (Poly(K, e))).appTop ((Scheme.ΓSpecIso (.of K)).inv c))
          = Scheme.Modules.baseRingToGlobalSections K P.total c := by
      intro c
      have hbase : j ≫ Proj.toSpecCoeff (Poly(K, e)) = P.toBase := by
        simpa only [Proj.toSpecCoeff_def, CategoryTheory.Category.assoc] using _hBase
      have hRHS : (P.total ↘ Spec (.of K)) = P.toBase := rfl
      have htop : j.appTop ((Proj.toSpecCoeff (Poly(K, e))).appTop
            ((Scheme.ΓSpecIso (.of K)).inv c))
          = P.toBase.appTop ((Scheme.ΓSpecIso (.of K)).inv c) := by
        rw [Stacks.Thickenings.appTop_comp_apply, hbase]
      rw [Scheme.Modules.baseRingToGlobalSections_apply, hRHS]
      have hconv := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Stacks.Tag0CKW.appLE_top_eq_appTop j (by simp)))
        ((Proj.toSpecCoeff (Poly(K, e))).appTop ((Scheme.ΓSpecIso (.of K)).inv c))
      rw [hconv]
      exact htop
    have hscalar : ∀ (a : Fin (e + 1)) (c : K),
        α.hom.app ⊤ (j.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
            (c • ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩))) = c • b a := by
      intro a c
      rw [← Proj.toSpecCoeff_appTop_smul_toTwistingSheaf, map_smulₛₗ,
        Scheme.Modules.Hom.app_smul, hα a, hσ c]
      rfl
    intro y
    refine ⟨Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
      (∑ a, (b.repr (α.hom.app ⊤ y) a) •
        (⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩ : Poly(K, e) 1)), ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (α.hom.app ⊤)).injective
    simp only [map_sum]
    refine (Finset.sum_congr rfl fun a _ ↦ hscalar a _).trans ?_
    exact b.sum_repr _
  have hS1Ok : Function.Surjective (j.pullbackSectionsLE Ok ⊤ ⊤ (by simp)) := by
    rw [_hOk]
    exact hS1
  have hinj_e : Function.Injective
      (e1.hom.pullbackSectionsLE ((Scheme.Modules.pullback j.ker.subschemeι).obj Ok)
        ⊤ ⊤ e1.hom.preimage_top.ge) := by
    have hleft : ∀ u : Γ(((Scheme.Modules.pullback j.ker.subschemeι).obj Ok), ⊤),
        ((Scheme.Modules.pullbackId _).hom.app _).app ⊤
          (((Scheme.Modules.pullbackCongr (Iso.inv_hom_id e1)).hom.app _).app ⊤
            (((Scheme.Modules.pullbackComp e1.inv e1.hom).hom.app _).app ⊤
              (e1.inv.pullbackSectionsLE _ ⊤ ⊤ e1.inv.preimage_top.ge
                (e1.hom.pullbackSectionsLE _ ⊤ ⊤ e1.hom.preimage_top.ge u)))) = u := by
      intro u
      rw [Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr]
      simp only [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_id]
    intro u v huv
    rw [← hleft u, ← hleft v, huv]
  have hS2 : Function.Surjective
      (j.ker.subschemeι.pullbackSectionsLE Ok ⊤ ⊤ j.ker.subschemeι.preimage_top.ge) := by
    intro t
    obtain ⟨s, hs⟩ := hS1Ok (((Scheme.Modules.pullbackCongr he1).hom.app Ok).app ⊤
      (((Scheme.Modules.pullbackComp e1.hom j.ker.subschemeι).hom.app Ok).app ⊤
        (e1.hom.pullbackSectionsLE _ ⊤ ⊤ e1.hom.preimage_top.ge t)))
    refine ⟨s, hinj_e ?_⟩
    apply (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackComp e1.hom j.ker.subschemeι).hom.app Ok).app ⊤)).injective
    apply (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackCongr he1).hom.app Ok).app ⊤)).injective
    simp only [Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr]
    exact hs
  have hS3 : Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction j.ker.subschemeι).unit.app Ok).app ⊤) := by
    intro t
    let N := (Scheme.Modules.pullback j.ker.subschemeι).obj Ok
    let e : Γ((Scheme.Modules.pushforward j.ker.subschemeι).obj N, ⊤) ≃
        Γ(N, j.ker.subschemeι ⁻¹ᵁ (⊤ : (PSpace(K, e)).Opens)) :=
      Equiv.cast (congrArg (fun A : AddCommGrpCat.{u} ↦ (A : Type u))
        (Scheme.Modules.pushforward_obj_obj j.ker.subschemeι N ⊤))
    obtain ⟨s, hs⟩ := hS2 (e t)
    refine ⟨s, e.injective ?_⟩
    have hunit := congrArg (fun φ ↦ φ.app ⊤ s) (j.ker.tensorPushforwardSubschemeHom_unit Ok)
    have he : j.ker.subschemeι.pullbackSections Ok ⊤ s =
        e (((j.ker.tensorPushforwardSubschemeHom Ok).app ⊤)
          (((ρ_ Ok).inv ≫ Ok ◁ j.ker.toPushforwardSubscheme).app ⊤ s)) := by
      rw [Scheme.Hom.pullbackSections_apply, ← hunit, Scheme.Modules.Hom.comp_app]
      rfl
    have hkey : (((Scheme.Modules.pullbackPushforwardAdjunction j.ker.subschemeι).unit.app Ok).app ⊤) s
        = ((j.ker.tensorPushforwardSubschemeHom Ok).app ⊤
          (((ρ_ Ok).inv ≫ Ok ◁ j.ker.toPushforwardSubscheme).app ⊤ s)) := by
      rw [← hunit]
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    refine (congrArg e hkey).trans ?_
    rw [← he, ← Scheme.Hom.pullbackSectionsLE_top]
    exact hs
  haveI : IsIso (j.ker.tensorPushforwardSubschemeHom Ok) :=
    j.ker.isIso_tensorPushforwardSubschemeHom E
  have hS4 : Function.Surjective
      (((ρ_ Ok).inv ≫ Ok ◁ j.ker.toPushforwardSubscheme).app ⊤) := by
    intro t
    obtain ⟨s, hs⟩ := hS3 ((j.ker.tensorPushforwardSubschemeHom Ok).app ⊤ t)
    refine ⟨s, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso
      ((j.ker.tensorPushforwardSubschemeHom Ok).app ⊤)).injective
    rw [← hs]
    have hunit := congrArg (fun φ ↦ φ.app ⊤ s) (j.ker.tensorPushforwardSubschemeHom_unit Ok)
    rw [← hunit]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  show Function.Surjective
    (Scheme.Modules.cohomologyMap (Ok ◁ j.ker.toPushforwardSubscheme) 0)
  intro y
  obtain ⟨s0, hs0⟩ := hS4 ((Scheme.Modules.cohomologyZeroEquiv _) y)
  refine ⟨(Scheme.Modules.cohomologyZeroEquiv _).symm ((ρ_ Ok).inv.app ⊤ s0), ?_⟩
  apply (Scheme.Modules.cohomologyZeroEquiv _).injective
  rw [Scheme.Modules.cohomologyZeroEquiv_cohomologyMap]
  simp only [AddEquiv.apply_symm_apply]
  exact hs0

/-- Genus zero gives `H^1(P^e, O ⊗ ι_* O_C)=0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.genus_zero_image_ideal_regular.pushforward_h1"]
theorem genusZeroCompleteSeries_pushforward_h1
    {K : Type u} [Field K] [IsAlgClosed K] {n e : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (_hgenus : Stack.GenusZero P.toBase)
    (j : P.total ⟶ PSpace(K, e)) (_hj : IsClosedImmersion j)
    (Ok : (PSpace(K, e)).Modules)
    [Ok.IsLocallyFree] [Ok.IsFiniteType]
    (_hOk : Ok = Proj.twistingSheaf (Poly(K, e)) 0) :
    Subsingleton
      (Scheme.Modules.Cohomology (Ok ⊗ j.ker.pushforwardSubscheme) 1) := by
  haveI := _hj
  haveI hloc : IsLocallyNoetherian (PSpace(K, e)) := projective_space_locally_noetherian K e
  haveI : Ok.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsLocallyFree Ok
  haveI : SheafOfModules.IsCoherent Ok := HodgeAtoms.qc_finite_type_is_coherent_module Ok
  have hfp : Ok.IsFinitePresentation := SheafOfModules.IsCoherent.isFinitePresentation Ok
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (PSpace(K, e)) :=
    ⟨Ok, ⟨inferInstance, hfp⟩⟩
  have hOkiso : Ok ≅ SheafOfModules.unit (PSpace(K, e)).ringCatSheaf := by
    rw [_hOk]
    exact (Proj.unitIsoTwistingSheafZero (Poly(K, e))).symm
  have hEunit : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
        j.ker.subschemeι).obj E).obj ≅
      SheafOfModules.unit j.ker.subscheme.ringCatSheaf := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (Scheme.Modules.pullback j.ker.subschemeι).mapIso hOkiso ≪≫
      Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjUnitIso j.ker.subschemeι
  have key : ∀ {Y Y' : Scheme.{u}} (e : Y ≅ Y') (q : ℕ),
      Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit Y'.ringCatSheaf) q) →
        Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) := by
    intro Y Y' e q hY'
    have htop : e.hom.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso e.hom
    have h1 : Subsingleton (Scheme.Modules.cohomologyOn
        (SheafOfModules.unit Y'.ringCatSheaf) q e.hom.opensRange) := by
      rw [htop]
      let i := Scheme.Modules.cohomologyOnTopIso (SheafOfModules.unit Y'.ringCatSheaf) q
      exact i.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hY'
    let i2 := Scheme.Modules.cohomologyOnOpensRangeIso e.hom
      (SheafOfModules.unit Y'.ringCatSheaf) q
    have h2 : Subsingleton (Scheme.Modules.Cohomology
        (Scheme.Modules.restrict (SheafOfModules.unit Y'.ringCatSheaf) e.hom) q) :=
      i2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h1
    let i3 := (Scheme.Modules.cohomologyFunctor Y q).mapIso
      (Scheme.Modules.restrictUnitIso e.hom)
    exact i3.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h2
  obtain ⟨e1, -⟩ := Stacks.AlgebraicGeometry.exists_iso_subscheme_ker j j.ker rfl
  have hgen : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (pullback P.toBase (𝟙 (Spec (.of K)))).ringCatSheaf) 1) :=
    _hgenus K (𝟙 _)
  refine (j.ker.subsingleton_cohomology_tensor_pushforwardSubscheme_iff E 1).mpr ?_
  rw [Scheme.Modules.subsingleton_cohomology_congr hEunit 1]
  exact key ((asIso (pullback.fst P.toBase (𝟙 (Spec (.of K))))) ≪≫ e1).symm 1 hgen

/-- Curve support: `H^q(O(k) ⊗ ι_* O_C)=0` for all `q ≥ 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.genus_zero_image_ideal_regular.pushforward_high"]
theorem genusZeroCompleteSeries_pushforward_high
    {K : Type u} [Field K] {n e : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n}
    (j : P.total ⟶ PSpace(K, e)) (_hj : IsClosedImmersion j)
    (Ok : (PSpace(K, e)).Modules)
    [Ok.IsLocallyFree] [Ok.IsFiniteType]
    (q : ℕ) (_hq : 2 ≤ q) :
    Subsingleton
      (Scheme.Modules.Cohomology (Ok ⊗ j.ker.pushforwardSubscheme) q) := by
  haveI := _hj
  haveI hloc : IsLocallyNoetherian (PSpace(K, e)) := projective_space_locally_noetherian K e
  have hsyn : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 P.toBase :=
    P.prestableFamily.atWorstNodalOfRelativeDimensionOne.syntomic
  haveI := hsyn
  have hdimT : topologicalKrullDim P.total ≤ 1 := by
    haveI := hsyn
    haveI : Scheme.Hom.IsOver P.toBase (Spec (.of K)) := ⟨by
      have e1 : ((Spec (.of K)) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
        simp [AlgebraicGeometry.specOverSpec_over]
      have e2 : (P.total ↘ Spec (.of K)) = P.toBase := rfl
      rw [e1, e2, CategoryTheory.Category.comp_id]⟩
    have h := AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_eq_iSup_height_add_fiber
      K P.toBase
    rw [h]
    apply iSup_le
    intro y
    have hy : Order.height y = 0 :=
      Order.height_eq_zero.mpr (fun z _ => le_of_eq (Subsingleton.elim y z))
    rw [hy]
    have hf := TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_fiber_le
      (d := 1) (f := P.toBase) y
    simpa using hf
  obtain ⟨ic, -⟩ := Stacks.AlgebraicGeometry.exists_iso_subscheme_ker j j.ker rfl
  have hdimV : topologicalKrullDim j.ker.subscheme ≤ 1 := by
    have h2 := IsHomeomorph.topologicalKrullDim_eq ⇑(Iso.schemeIsoToHomeo ic)
      (Iso.schemeIsoToHomeo ic).isHomeomorph
    rw [← h2]
    exact hdimT
  haveI : AlgebraicGeometry.IsNoetherian P.total :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType P.toBase
  haveI : TopologicalSpace.NoetherianSpace P.total := inferInstance
  haveI : TopologicalSpace.NoetherianSpace j.ker.subscheme :=
    (TopologicalSpace.noetherianSpace_iff_of_homeomorph
      (Iso.schemeIsoToHomeo ic)).mp inferInstance
  haveI : Ok.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsLocallyFree Ok
  haveI : SheafOfModules.IsCoherent Ok := HodgeAtoms.qc_finite_type_is_coherent_module Ok
  have hfp : Ok.IsFinitePresentation := SheafOfModules.IsCoherent.isFinitePresentation Ok
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (PSpace(K, e)) :=
    ⟨Ok, ⟨inferInstance, hfp⟩⟩
  have hqV : topologicalKrullDim j.ker.subscheme < q :=
    lt_of_le_of_lt hdimV (by exact_mod_cast (by omega : 1 < q))
  have hvan : Subsingleton (Scheme.Modules.Cohomology
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback
        j.ker.subschemeι).obj E).obj q) :=
    j.ker.subschemeι.subsingleton_cohomology_of_topologicalKrullDim_lt_of_isAffineHom_to_proj
      _ hqV
  exact (j.ker.subsingleton_cohomology_tensor_pushforwardSubscheme_iff E q).mpr hvan

/-- A complete linear-series embedding of a genus-zero prestable curve has a 2-regular image
ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.genus_zero_image_ideal_regular"]
theorem genusZeroCompleteSeries_imageIdeal_twoRegular
    {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (hgenus : Stack.GenusZero P.toBase)
    (L : InvertibleSheaf P.total) (e : ℕ)
    (hRank : Module.finrank K Γ(L.obj, ⊤) = e + 1)
    (hVery : IsVeryAmple K P.total L)
    (b : Module.Basis (Fin (e + 1)) K Γ(L.obj, ⊤))
    (j : P.total ⟶ PSpace(K, e)) (hj : IsClosedImmersion j)
    (hBase : j ≫ Proj.toSpecZero (Poly(K, e)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (Poly(K, e) 0))) = P.toBase)
    (hCoordinates : ∃ α : (Scheme.Modules.pullback j).obj
      (Proj.twistingSheaf (Poly(K, e)) 1) ≅ L.obj,
        ∀ a : Fin (e + 1), α.hom.app ⊤
          (j.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = b a) :
    ∃ I : FinitelyPresentedSheaf (PSpace(K, e)),
      I.obj = j.ker.sheaf ∧ castelnuovoMumfordRegularIdealSheaf K e 2 I := by
  have : IsLocallyNoetherian (PSpace(K, e)) := projective_space_locally_noetherian K e
  have hFP_to : SheafOfModules.IsFinitePresentation (R := (PSpace(K, e)).ringCatSheaf)
      j.ker.toModules :=
    j.ker.isFinitePresentation_toModules
  have hFP : SheafOfModules.IsFinitePresentation (R := (PSpace(K, e)).ringCatSheaf)
      j.ker.sheaf :=
    Stacks.StrictTransform.isFinitePresentation_of_iso (sheafToModulesIso j.ker).symm hFP_to
  refine ⟨⟨j.ker.sheaf, hFP⟩, rfl, ?_⟩
  rw [castelnuovoMumfordRegularIdealSheaf_iff]
  intro i hi
  let k : ℤ := 2 - (i : ℤ)
  let Ok := Proj.twistingSheaf (Poly(K, e)) k
  have htop : ⨆ a : Fin (e + 1), Proj.basicOpen (Poly(K, e)) (MvPolynomial.X a) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (Poly(K, e)) MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin (e + 1)) K).le
  have hcoverU : ⨆ a : ULift.{u} (Fin (e + 1)),
      Proj.basicOpen (Poly(K, e)) (MvPolynomial.X a.down) = ⊤ := by
    rw [iSup_ulift]
    exact htop
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (PSpace(K, e)) Ok :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (fun a : ULift.{u} (Fin (e + 1)) ↦ MvPolynomial.X a.down)
      (fun a ↦ MvPolynomial.X_mem_homogeneousSubmodule a.down) hcoverU k
  have : Ok.IsFiniteType :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isFiniteType_of_isInvertible
  have : Ok.IsLocallyFree := TauCeti.SheafOfModules.IsInvertible.isLocallyFree Ok
  let S := (ShortComplex.mk _ _ j.ker.sheafι_toPushforwardSubscheme).map
      (tensorLeft (C := (PSpace(K, e)).Modules) Ok)
  have hSES : S.ShortExact := j.ker.shortExact_tensor_toPushforwardSubscheme Ok
  let hTP (M N : (PSpace(K, e)).Modules) :
      TauCeti.SheafOfModules.tensorProduct (PSpace(K, e)).sheaf M N ≅ M ⊗ N :=
    TauCeti.SheafOfModules.tensorProductIso (PSpace(K, e)).sheaf M N ≪≫
      (SheafOfModules.tensorUnderlyingIso M N).symm
  let eGoal : Ok ⊗ j.ker.sheaf ≅
      TauCeti.SheafOfModules.tensorProduct (PSpace(K, e)).sheaf j.ker.sheaf Ok :=
    (β_ Ok j.ker.sheaf) ≪≫ (hTP j.ker.sheaf Ok).symm
  apply (Scheme.Modules.subsingleton_cohomology_congr eGoal i).mp
  have eMid : Ok ⊗ 𝟙_ (PSpace(K, e)).Modules ≅ Ok := ρ_ Ok
  cases i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ i0 =>
    have hX2 : Subsingleton (Scheme.Modules.Cohomology S.X₂ (i0 + 1)) := by
      change Subsingleton (Scheme.Modules.Cohomology (Ok ⊗ 𝟙_ (PSpace(K, e)).Modules) (i0 + 1))
      rw [Scheme.Modules.subsingleton_cohomology_congr eMid (i0 + 1)]
      by_cases hdim : e < i0 + 1
      · have : Ok.IsQuasicoherent := inferInstance
        exact projMvPolynomial_subsingleton_cohomology (k := K) (n := e) Ok (i0 + 1) hdim
      · have hm : -(e + 1 : ℤ) < k := by
          change -(e + 1 : ℤ) < 2 - ((i0 + 1 : ℕ) : ℤ)
          omega
        exact genusZeroCompleteSeries_twisting_pos_cohomology K e k hm (i0 + 1) (Nat.succ_pos _)
    if h0 : i0 = 0 then
      subst h0
      -- i=1, k=1: complete-series surjectivity + H^1(O(1))=0.
      have hk : k = 1 := by simp [k]
      have hOk : Ok = Proj.twistingSheaf (Poly(K, e)) 1 := by simp [Ok, hk]
      have hsurj :=
        genusZeroCompleteSeries_sections_surjective (e := e) P hgenus L hRank hVery b j hj
          hBase hCoordinates Ok hOk
      have hδ0 (x : Scheme.Modules.Cohomology S.X₃ 0) :
          Scheme.Modules.cohomologyδ hSES 0 1 rfl x = 0 := by
        obtain ⟨y, hy⟩ := hsurj x
        exact (Scheme.Modules.exact_cohomologyMap_cohomologyδ hSES 0 1 rfl x).mpr ⟨y, hy⟩
      refine Subsingleton.intro fun x y => ?_
      obtain ⟨zx, rfl⟩ := Scheme.Modules.cohomologyδ_surjective hSES 0 1 rfl hX2 x
      obtain ⟨zy, rfl⟩ := Scheme.Modules.cohomologyδ_surjective hSES 0 1 rfl hX2 y
      simp only [hδ0]
    else if h1 : i0 = 1 then
      subst h1
      -- i=2, k=0: genus-zero H^1(O_C)=0 + H^2(O)=0.
      have hk : k = 0 := by simp [k]
      have hOk : Ok = Proj.twistingSheaf (Poly(K, e)) 0 := by simp [Ok, hk]
      have hX3 : Subsingleton (Scheme.Modules.Cohomology S.X₃ 1) := by
        have h := genusZeroCompleteSeries_pushforward_h1 (e := e) P hgenus j hj Ok hOk
        -- S.X₃ is Ok ⊗ ι_* O_C by definition of tensorLeft.
        simpa [S] using h
      exact Scheme.Modules.subsingleton_cohomology_X₁ hSES 1 2 rfl hX3 hX2
    else
      have hi0 : 2 ≤ i0 := by omega
      have hX3 : Subsingleton (Scheme.Modules.Cohomology S.X₃ i0) := by
        have h := genusZeroCompleteSeries_pushforward_high (P := P) j hj Ok i0 hi0
        simpa [S] using h
      exact Scheme.Modules.subsingleton_cohomology_X₁ hSES i0 (i0 + 1) rfl hX3 hX2

end HodgeAtoms

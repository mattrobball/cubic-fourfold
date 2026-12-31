module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_scheme_iso
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.restricted_fiber_iso
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq
import Mathlib.Algebra.Category.ModuleCat.Algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import Mathlib.CategoryTheory.Sites.Adjunction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff TensorProduct

set_option maxRecDepth 4096

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- A rational degree-4 class whose complexification lies in the de Rham (2,2) component
lies in the image of the rational cohomological surface cycle-class map
`projectiveCohomologicalClass X 4 2 : CH₂(X)_ℚ → H⁴(X(ℂ), ℚ)`. This is the Poincaré dual of
the rational homological cycle-class map to `H₄(X(ℂ), ℚ)`, and it is the same map as in
`rationalFourfoldDegreeFourAlgebraicity`. -/
private theorem rationalFourfold_deRhamHodge_le_cycleImage
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [Smooth X.hom] [SmoothOfRelativeDimension 4 X.hom]
    [CompactSpace (ComplexPoint X)]
    [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X)]
    [IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint X)]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    (hXbir : Scheme.BirationalOver X.hom
      (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ))))
    (x : ↥((TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 + 2)))
    (hx : HodgeAtoms.rationalToComplexCohomology (TopCat.of (ComplexPoint X)) (2 + 2) x ∈
        (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 2 2) :
    x ∈ LinearMap.range (projectiveCohomologicalClass X 4 2) := by
  let T := TopCat.of (ComplexPoint X)
  have hx' : rationalToComplexCohomology T 4 x ∈
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 2 2 := hx
  have halg := rationalFourfoldDegreeFourAlgebraicity X hXbir
  let cochainComparison := Classical.choose (betti_hc_cochain_comparison ℚ)
  let cohomologyComparison :=
    (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
      (cochainComparison T)
  let e := (AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X 4).trans
    cohomologyComparison.toLinearEquiv.symm
  let eCanon :=
    (AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X 4).trans
      (cochainModelComparison ℚ T 4).toLinearEquiv
  have hsymm : e.symm x = eCanon.symm x := by
    simp only [e, eCanon, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
    congr 1
    exact chosenWitnessTransportEq T 4 x
  have hcmp : AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X 4 (eCanon.symm x) =
      singularToDeRhamComparison X 4 (rationalToComplexCohomology T 4 x) := by
    let d := TopologicalSpace.dim X.left
    have : SmoothOfRelativeDimension d X.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
    have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X))
    let hfinite : ∀ m : ℕ,
        FiniteDimensional ℚ
          ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
            (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology m) := fun m =>
      finiteDimensional_singularHomology_of_compactManifold (𝓘(ℝ, Fin d → ℂ)) m (ComplexPoint X)
    let eULiftC :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 4).mapIso
        (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
    let eBeta :=
      LinearEquiv.ofBijective
        (LinearMap.liftBaseChange ℂ
          (ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).1.2.1 4)))
        (by
          obtain ⟨eB, heB⟩ :=
            (finiteComparison_rationalToComplexCoefficients (ComplexPoint X) hfinite 4).1
          have hcoe : (⇑(LinearMap.liftBaseChange ℂ
              (ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).1.2.1 4)))) = ⇑eB := by
            funext t
            exact (LinearMap.congr_fun heB t).symm
          rw [hcoe]
          exact eB.bijective)
    let eULiftQ :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
        (singularCochainULiftIso ℚ T).1).toLinearEquiv
    let eHC :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
        (bettiHcCochainIso ℚ T)).toLinearEquiv
    let eSheaf :=
      (AlgebraicGeometry.ComplexPoint.rationalCohomologyLinearEquivSingularCohomology X 4).symm
    let eTensor := (eULiftQ.trans (eHC.trans eSheaf)).baseChange ℚ ℂ _ _
    let eDeRham :=
      LinearEquiv.ofBijective
        (LinearMap.liftBaseChange ℂ
          (AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X 4))
        (HodgeAtoms.TwistInvariance.betti_deRham_complexification_bijective X 4)
    let betaTarget :=
      (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).obj
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) 4).obj (Opposite.op T))
    have hBeta : eBeta.symm (eULiftC (rationalToComplexCohomology T 4 x)) =
        (1 : ℂ) ⊗ₜ[ℚ] eULiftQ.symm x := by
      apply eBeta.symm_apply_eq.mpr
      change (eULiftC (rationalToComplexCohomology T 4 x) : betaTarget) = _
      have hcoeff : eULiftC (rationalToComplexCohomology T 4 x) =
          ((rationalToComplexBettiCoefficients T).1.2.1 4).hom (eULiftQ.symm x) := by
        dsimp [rationalToComplexCohomology]
        change eULiftC (eULiftC.symm
          (((rationalToComplexBettiCoefficients T).1.2.1 4).hom (eULiftQ.symm x))) = _
        exact eULiftC.apply_symm_apply _
      rw [hcoeff]
      change ((rationalToComplexBettiCoefficients T).1.2.1 4).hom (eULiftQ.symm x) =
        (LinearMap.liftBaseChange ℂ
          (ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).1.2.1 4)))
          (1 ⊗ₜ[ℚ] eULiftQ.symm x)
      exact (LinearMap.liftBaseChange_one_tmul (A := ℂ)
        (ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).1.2.1 4))
        (eULiftQ.symm x)).symm
    have hTensor : eTensor ((1 : ℂ) ⊗ₜ[ℚ] eULiftQ.symm x) =
        (1 : ℂ) ⊗ₜ[ℚ] eCanon.symm x := by
      dsimp only [eTensor]
      rw [LinearEquiv.baseChange_tmul]
      simp only [LinearEquiv.trans_apply, eCanon, LinearEquiv.symm_trans_apply]
      rw [eULiftQ.apply_symm_apply]
      rfl
    rw [singularToDeRhamComparison_eq X 4]
    change AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X 4 (eCanon.symm x) =
      eDeRham (eTensor (eBeta.symm (eULiftC (rationalToComplexCohomology T 4 x))))
    rw [hBeta, hTensor]
    simp [eDeRham]
  have hfilter : singularToDeRhamComparison X 4 (rationalToComplexCohomology T 4 x) ∈
      AlgebraicGeometry.ComplexPoint.hodgeFiltrationComplexSubmodule X 2 4 := by
    have hsm : ((deRhamClass (E := Fin 4 → ℂ) (ComplexPoint X)).2 2 2).map
        (singularToDeRhamComparison X 4).toLinearMap ≤
        AlgebraicGeometry.ComplexPoint.hodgeFiltrationComplexSubmodule X 2 4 := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
        HodgeAtoms.smoothType_maps_to_hodgeFiltration X 4 2 2
    exact hsm (Submodule.mem_map_of_mem hx')
  have hx_hodge : e.symm x ∈ AlgebraicGeometry.ComplexPoint.hodgeClasses ℚ X 2 := by
    rw [hsymm, AlgebraicGeometry.ComplexPoint.hodgeClasses_rat_eq_comap_hodgeFiltrationComplexSubmodule]
    change AlgebraicGeometry.ComplexPoint.fieldToDeRhamCohomologyLinear ℚ X 4 (eCanon.symm x) ∈
      AlgebraicGeometry.ComplexPoint.hodgeFiltrationComplexSubmodule X 2 4
    rw [hcmp]
    exact hfilter
  exact halg ⟨e.symm x, hx_hodge, e.apply_symm_apply x⟩

/-- For a smooth cubic fourfold `Y = V(F)` whose parameter point is birational to `P^4`,
the rational degree-four Hodge classes of `Y` (taken in the de Rham `(2,2)` sense) lie in the
image of the rational surface cycle-class map of `Y`. -/
@[blueprint "cubic_hodge_le_cycle_image"]
theorem cubicHodge_le_cycle_image
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (hb : IsCubicFormPoint F hhom (b.left ≫ «def.parameter_space_of_cubics».2.1.ι))
    (hbir : Scheme.BirationalOver (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left)
      (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ)))) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : Smooth Y.hom := hsmooth
    letI : SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : IsLocallyNoetherian Y.left := (isNoetherian_of_isProjective Y).toIsLocallyNoetherian
    letI : LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.hom)
    let M := ComplexPoint Y
    let Xtop := TopCat.of M
    let hgeo := analytic_manifold_orientation_fundamental_class 4 Y
    letI : CompactSpace M := hgeo.1.1
    letI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω M := hgeo.1.2.2.2.2
    let realTan := underlyingRealTangent (E := Fin 4 → ℂ) 4 (by norm_num) M
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ M := realTan.property.1
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Xtop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Xtop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass Y i
    let pow : ∀ a : ℕ, HQ (a + a) := fun a ↦ Nat.two_mul a ▸ (singularCohomologyCupPower Xtop P).1 a
    let j : ∀ n : ℕ, HQ n →ₗ[ℚ] HC n := fun n ↦
      (HodgeAtoms.rationalToComplexCohomology Xtop n).toRatLinearMap
    let hodge : ∀ a : ℕ, Submodule ℂ (HC (a + a)) :=
      fun a ↦ (deRhamClass (E := Fin 4 → ℂ) M).2 a a
    Submodule.comap (j (2 + 2)) ((hodge 2).restrictScalars ℚ) ≤
      LinearMap.range (projectiveCohomologicalClass Y 4 2) := by
  intro Y M Xtop hgeo realTan HQ HC i P pow j hodge
  have : Smooth Y.hom := hsmooth
  have : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  have : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  have : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  have : IsLocallyNoetherian Y.left := (isNoetherian_of_isProjective Y).toIsLocallyNoetherian
  have : LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.hom)
  have : CompactSpace M := hgeo.1.1
  have : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω M := hgeo.1.2.2.2.2
  have : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ M := realTan.property.1
  have : T2Space M := hgeo.1.2.2.1
  have : ∀ U : TopologicalSpace.Opens M, ParacompactSpace U :=
    fun U => AlgebraicGeometry.ComplexPoint.openParacompactSpace Y U
  have hsub := («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom _ hb).2
  obtain ⟨eX, -, -, -, -⟩ := HodgeAtoms.restricted_fiber_iso
    «def.parameter_space_of_cubics.universal_hypersurface».hom
    «def.parameter_space_of_cubics».2.1 b.left
    HodgeAtoms.universalAmbientProjection Y (cubicHypersurfaceInclusion F hF hhom)
    («def.cubic_fourfold.fiber_identification.fiber_scheme_iso» F hF hhom _ hb).1 hsub.1
  have : IsIso eX.inv.left := inferInstanceAs (IsIso ((Over.forget _).mapIso eX).inv)
  have hYbir : Scheme.BirationalOver Y.hom
      (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ))) :=
    (AlgebraicGeometry.Scheme.Hom.birationalOver eX.inv.left
      (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left) Y.hom (Over.w eX.inv)).trans hbir
  intro x hx
  have hx' : HodgeAtoms.rationalToComplexCohomology Xtop (2 + 2) x ∈
      (deRhamClass (E := Fin 4 → ℂ) M).2 2 2 := hx
  have hres := rationalFourfold_deRhamHodge_le_cycleImage Y hYbir x hx'
  convert hres

end HodgeAtoms

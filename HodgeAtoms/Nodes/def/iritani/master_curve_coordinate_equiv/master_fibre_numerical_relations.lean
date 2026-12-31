module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import Mathlib.CategoryTheory.Monoidal.Ring
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_evaluation_ordinary_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_evaluation_chern_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.kernel_torsion_uct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_difference_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.compact_integral_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.numerical_classes_torsion_free
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.scheme_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GenericQuotientFlat
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Integral cohomology on the ordinary space lifts to the finite Borel model.
Consequently the fibre test detects ordinary homology modulo torsion. -/
private theorem masterFibreTorsionTest
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    letI : ModObj (Grp.X T) W := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
    let H := borelGeneratedCurveSubgroup W
    let K := equivariantDivisorPairingKernel (ComplexPoint W) H
    ∀ [Module.Finite ℤ (Singular.Homology ℤ (TopCat.of (ComplexPoint W)) 2)]
      (x : ↑(Singular.Homology ℤ (TopCat.of (ComplexPoint W)) 2)) (β : H),
      β.1 = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (borelFibreInclusion (ComplexPoint W) 2)).hom x →
      (β ∈ K ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x = 0) := by
  intro W H K hfin x β hpush
  let : ModObj (Grp.X T) W := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  let B := borelApproximation (ComplexPoint W) 2
  constructor
  · intro hβ
    apply masterNumericalPairingKernel_kernelTorsionUCT (X := TopCat.of (ComplexPoint W))
    intro a
    let A := TopCat.of (ComplexPoint W)
    have hgen := masterNumericalPairingKernel_kernelTorsionEvaluation_ordinaryGeneration
      X I r hr hcodim g (A.integralCohomologyEquiv 2 a)
    have hex : ∃ b : B.integralCohomology 2,
        A.integralCohomologyEquiv 2
          (TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 b) =
          A.integralCohomologyEquiv 2 a := by
      refine AddSubgroup.closure_induction
        (p := fun y _ => ∃ b : B.integralCohomology 2,
          A.integralCohomologyEquiv 2
            (TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint W) 2) 2 b) = y)
          ?_ ?_ ?_ ?_ hgen
      · intro y hy
        obtain ⟨L, h1, h2, h3, h4, h5, h6, ρ, hρ1, hρ2, hρ3, hyeq⟩ := hy
        obtain ⟨b, hb, _⟩ :=
          @masterNumericalPairingKernel_kernelTorsionEvaluation_chernComparison
            (ComplexPoint W) _ _ _ L h1 h2 h3 h4 h5 h6 ρ hρ1 hρ2 hρ3
        exact ⟨b, hb.trans hyeq.symm⟩
      · exact ⟨0, by simp⟩
      · rintro y z _ _ ⟨b, hb⟩ ⟨c, hc⟩
        exact ⟨b + c, by rw [map_add, map_add, hb, hc]⟩
      · rintro y _ ⟨b, hb⟩
        exact ⟨-b, by rw [map_neg, map_neg, hb]⟩
    obtain ⟨b, hb⟩ := hex
    have h := masterNumericalPairingKernel_kernelTorsionEvaluation X I r hr hcodim g β hβ b
    rw [hpush] at h
    rw [← (A.integralCohomologyEquiv 2).injective hb]
    exact (TopCat.integralKronecker_naturality (borelFibreInclusion (ComplexPoint W) 2)
      2 b x).trans h
  · rintro ⟨n, hn, hx⟩
    have ht : n • β = 0 := by
      apply Subtype.ext
      rw [AddSubgroup.coe_nsmul, hpush, ← map_nsmul, hx, map_zero]
      rfl
    apply AddSubgroup.mem_sInf.mpr
    intro P hP
    obtain ⟨L, h1, h2, h3, h4, h5, h6, ρ, ho, hm, hc, rfl⟩ := hP
    rw [AddMonoidHom.mem_ker]
    apply ((AddCommute.all _ _).nsmul_right_inj hn).mp
    rw [← map_nsmul, ht, map_zero, smul_zero]

private theorem ordinaryFibreRelations (Y : Over S) [AlgebraicGeometry.IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] [MulAction ℂˣ (ComplexPoint Y)]
    [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (htest : ∀ (x : ↑(Singular.Homology ℤ (TopCat.of (ComplexPoint Y)) 2))
      (β : borelGeneratedCurveSubgroup Y),
      β.1 = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (borelFibreInclusion (ComplexPoint Y) 2)).hom x →
      (β ∈ equivariantDivisorPairingKernel (ComplexPoint Y) (borelGeneratedCurveSubgroup Y) ↔
        ∃ n : ℕ, n ≠ 0 ∧ n • x = 0))
    (Z : Scheme) (w : Z ⟶ S) [IsProper w] (e : Y.left = Z)
    (he : eqToHom e ≫ w = Y.hom) :
    let NW := oneCycleGroup Z ⧸ (⨅ L : InvertibleSheaf Z, (oneCyclePairing w L).ker)
    let G := EquivariantNumericalCurveGroup Y
    let R : AddSubgroup (NW × G) := AddSubgroup.closure
      { p | ∃ (C : Over S) (_ : SmoothOfRelativeDimension 1 C.hom) (_ : IsProjective C.hom)
          (_ : ConnectedSpace C.left) (_ : AlgebraicGeometry.IsNoetherian C.left)
          (f : C ⟶ Y),
          p = (numericalCurveClassOfMap w (f.left ≫ eqToHom e), masterFibreCurveClass Y C f) }
    ∀ d β, (d, β) ∈ R → (d = 0 ↔ β = 0) := by
  subst Z
  rw [eqToHom_refl, Category.id_comp] at he
  subst w
  intro NW G R d β hd
  let V : SmoothProjectiveComplexVariety :=
    { scheme := Y.left
      structureMap := Y.hom
      isIntegral := inferInstance
      smooth := inferInstance
      projective := inferInstance }
  let H := borelGeneratedCurveSubgroup Y
  let Q := QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint Y) H)
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  let B := (F.map (borelFibreInclusion (ComplexPoint Y) 2)).hom
  let A := IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y)) 2
  let N := integralToNumericalCurveClass Y
  have repr : ∀ p ∈ R, ∃ (a b : ↥(projectiveEffectiveCurveHomology Y)) (h : H),
      p.1 = N a - N b ∧ p.2 = Q h ∧ h.1 = B (A (a.1 - b.1)) := by
    intro p hp
    induction hp using AddSubgroup.closure_induction with
    | mem p hp =>
      obtain ⟨C, hsm, hproj, hconn, hno, f, rfl⟩ := hp
      let c := Classical.choose (integral_complex_fundamental_class 1 C)
      have hc := (Classical.choose_spec (integral_complex_fundamental_class 1 C)).1
      let a : ↥(projectiveEffectiveCurveHomology Y) :=
        ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
          isOrientedProjectiveCurveImage_mem
            (isOrientedProjectiveCurveImage_mk Y C hconn hsm hproj f c hc)⟩
      let x := (F.map (TopCat.ofHom (Point.continuousMap f) ≫
        borelFibreInclusion (ComplexPoint Y) 2)).hom c
      have hx : x ∈ H := by
        apply AddSubgroup.subset_closure
        exact Or.inl ⟨C, hsm, hproj, hconn, f, rfl⟩
      refine ⟨a, 0, ⟨x, hx⟩, ?_, rfl, ?_⟩
      · simp only [eqToHom_refl, Category.comp_id, map_zero, sub_zero]
        exact (integralToNumericalCurveClass_apply_generator Y C f c hc).symm
      · rw [AddSubmonoid.coe_zero, sub_zero]
        dsimp only [x, a, A]
        rw [IntegralKronecker.homologyComparison_naturality, AddEquiv.apply_symm_apply,
          Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
        rfl
    | zero => exact ⟨0, 0, 0, by simp, by simp, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨a, b, h, hd, hg, hh⟩ := hp
      obtain ⟨a', b', h', hd', hg', hh'⟩ := hq
      refine ⟨a + a', b + b', h + h', ?_, ?_, ?_⟩
      · rw [Prod.fst_add, hd, hd', map_add, map_add]; abel
      · rw [Prod.snd_add, hg, hg', map_add]
      · rw [AddSubgroup.coe_add, hh, hh', AddSubmonoid.coe_add, AddSubmonoid.coe_add,
          add_sub_add_comm, map_add, map_add]
    | neg p _ hp =>
      obtain ⟨a, b, h, hd, hg, hh⟩ := hp
      refine ⟨b, a, -h, ?_, ?_, ?_⟩
      · rw [Prod.fst_neg, hd, neg_sub]
      · rw [Prod.snd_neg, hg, map_neg]
      · rw [AddSubgroup.coe_neg, hh, ← map_neg, ← map_neg, neg_sub]
  obtain ⟨a, b, h, ha, hb, hh⟩ := repr (d, β) hd
  change d = N a - N b at ha
  change β = Q h at hb
  rw [ha, hb, sub_eq_zero]
  change N a = N b ↔ QuotientAddGroup.mk h = (0 : G)
  rw [QuotientAddGroup.eq_zero_iff, htest _ h hh]
  constructor
  · intro heq
    obtain ⟨n, hn, hzero⟩ := integralToNumericalCurveClass_difference_torsion V a b heq
    exact ⟨n, hn, by rw [← map_nsmul, hzero, map_zero]⟩
  · rintro ⟨n, hn, hz⟩
    have heq : n • a = n • b := by
      apply Subtype.ext
      rw [← map_nsmul, smul_sub] at hz
      exact sub_eq_zero.mp (A.injective (hz.trans (map_zero A).symm))
    have : IsAddTorsionFree NW :=
      Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.numericalCurveClasses_torsionFree V
    apply ((AddCommute.all _ _).nsmul_right_inj hn).mp
    rw [← map_nsmul, ← map_nsmul, heq]

/-- Equality of the ordinary and equivariant zero relations among fibre curves. -/
@[blueprint "master_fibre_numerical_relations"]
theorem masterFibreNumericalRelations
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let XP1 : Over S := X ⊗ Pline
    let hpr1 : IsProper (fst X Pline).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline)]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    let NW := oneCycleGroup C[X,I].blowUp ⧸
      (⨅ L : InvertibleSheaf C[X,I].blowUp, (oneCyclePairing w L).ker)
    let G := EquivariantNumericalCurveGroup W[X,I]
    let R : AddSubgroup (NW × G) := AddSubgroup.closure
      { p | ∃ (C : Over S) (_ : SmoothOfRelativeDimension 1 C.hom) (_ : IsProjective C.hom)
          (_ : ConnectedSpace C.left) (_ : AlgebraicGeometry.IsNoetherian C.left)
          (f : C ⟶ W[X,I]),
          p = (numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I)),
            masterFibreCurveClass W[X,I] C f) }
    ∀ d β, (d, β) ∈ R → (d = 0 ↔ β = 0) := by
  intro XP1 hpr1 hXP1 phiHat hphiHat w hw
  let W : Over S := masterBlowup X I
  let : ModObj (Grp.X T) W := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  let hXvar : «def.projective_variety» X.left X.hom :=
    ⟨inferInstance, inferInstance⟩
  obtain ⟨n, _, hWdim, _, hWproj⟩ :=
    HodgeAtoms.degenerationExceptionalAndBlowupProjectiveSmooth X hXvar I r hr hcodim
  let : SmoothOfRelativeDimension (n + 1) W.hom := hWdim
  let : IsProjective W.hom := hWproj
  have hP1Int : AlgebraicGeometry.IsIntegral (ProjectiveSpace (Fin 2) S) :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  let Xline : Over S := X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  have hXlineLeft : Xline.left = pullback X.hom (ProjectiveSpace.toBase (Fin 2) S) := by
    simp [Xline, Over.mk_hom, Over.tensorObj_left]
  have hXlineInt : AlgebraicGeometry.IsIntegral Xline.left := by
    rw [hXlineLeft]
    let : AlgebraicGeometry.IsIntegral (ProjectiveSpace (Fin 2) S) := hP1Int
    exact Stacks.AlgebraicGeometry.GenericQuotientFlat.isIntegral_pullback_of_isAlgClosed
      X.hom (ProjectiveSpace.toBase (Fin 2) S)
  let : AlgebraicGeometry.IsIntegral Xline.left := hXlineInt
  have hWemptyOr : IsEmpty W.left ∨ IrreducibleSpace W.left := by
    rw [show W.left = (masterBlowupCentre X I).blowUp by
      exact HodgeAtoms.masterBlowup_left X I]
    exact HodgeAtoms.hironakaIntegralSchemeBlowUpEmptyOrIrreducible Xline.left
      (masterBlowupCentre X I)
  have hWne : Nonempty W.left := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
    exact ⟨g.infinityComponent.left x⟩
  have hWirr : IrreducibleSpace W.left := by
    rcases hWemptyOr with hEmpty | hIrr
    · rcases hWne with ⟨w⟩
      exact False.elim (hEmpty.false w)
    · exact hIrr
  let : IrreducibleSpace W.left := hWirr
  have : Smooth W.hom := SmoothOfRelativeDimension.smooth (n := n+1) W.hom
  have : AlgebraicGeometry.IsReduced W.left := isReduced_of_smooth W.hom
  have : AlgebraicGeometry.IsIntegral W.left :=
    AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced W.left
  have : T2Space (ComplexPoint W) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen W (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice
          (AlgebraicGeometry.IsProjective.nonempty_presentation
            (f := W.hom))) z w)
  have : SecondCountableTopology (ComplexPoint W) := ComplexPoint.secondCountableTopology W
  have : AlgebraicGeometry.IsNoetherian W.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective W
  have : IsLocallyNoetherian W.left := AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
  have : LocallyOfFiniteType (W.left ↘ S) := inferInstanceAs (LocallyOfFiniteType W.hom)
  have : CompactSpace (ComplexPoint W) := proper_analytic_points_compact W
  have : Module.Finite ℤ (Singular.Homology ℤ (TopCat.of (ComplexPoint W)) 2) :=
    compact_integral_homology_finite (d := n+1) (ComplexPoint W) 2
  have he : eqToHom (masterBlowup_left X I) ≫ w = W.hom := by
    rw [← masterBlowupIso_hom_left]
    exact Over.w (masterBlowupIso X I).hom
  exact ordinaryFibreRelations W (masterFibreTorsionTest X I r hr hcodim g)
    C[X,I].blowUp w (masterBlowup_left X I) he

end HodgeAtoms

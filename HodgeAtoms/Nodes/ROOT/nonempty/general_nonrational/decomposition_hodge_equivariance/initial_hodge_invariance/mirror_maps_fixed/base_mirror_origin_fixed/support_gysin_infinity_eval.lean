module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.master_borel_pushforward_lambda.transverse_base_change
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_charts
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.def.iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_comm_exact
import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.hfactor
import HodgeAtoms.Nodes.def.iritani_z_times_p1_strict_transform_closed_immersion.api
import HodgeAtoms.Nodes.def.iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.def.iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.api
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_affine_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_helpers

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.stage_retractions

import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Evaluate a single homogeneous Borel class by pulling it back to the fibre. -/
theorem eval_zero_coeff_lof (F : Type) [TopologicalSpace F] [Nonempty F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (ht : ∀ (t : ℂˣ) (x : F), t • x = x)
    (e : Polynomial (OrdinaryCohomologyRing F ℂ) ≃+* BorelCohomologyRing F ℂ)
    (he : ∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology F ht a)
    (hx : e Polynomial.X = borelLambda F ℂ)
    (k : ℕ) (α : borelCohomology (ModuleCat.of ℂ ℂ) F k) :
    (e.symm (DirectSum.lof ℂ ℕ _ k α)).coeff 0 =
      DirectSum.of (fun i => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i : Type)) k
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F k) k).hom α) := by
  rw [eval_zero_coeff_eq_fibreInclusion F ht e he hx _ k, DirectSum.lof_apply]
  intro j hj
  rw [DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne (β := fun i => (borelCohomology (ModuleCat.of ℂ ℂ) F i : Type)) k j α hj

/-- At zero master degree and bulk, the transverse restriction to the center gives the
ordinary Gysin pushforward along the center inclusion. -/
theorem masterBorelSupportGysin_snd_snd_eval_zero_infinity
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X Torus)
        (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint YZ) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint YZ))
    letI := trivialTorusAction_continuousSMul (ComplexPoint YZ)
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr codimension g
    let cn := masterCenterNormalData X I r hr codimension
    let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
      TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
    letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
      change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
      infer_instance
    letI := complexChartRealCharts n (ComplexPoint X.over)
    letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
    let oX := complexChartTauOrientationData n (ComplexPoint X.over)
    let oZ := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
    let gysOrd : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ →ₗ[ℂ]
        OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ (k + 2 * r)).comp
          (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop k (k + 2 * r) (by omega))
    ∀ (eX : Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) ≃+*
        BorelCohomologyRing (ComplexPoint X.over) ℂ),
      (∀ a, eX (Polynomial.C a) =
        ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl) a) →
      (eX Polynomial.X = borelLambda (ComplexPoint X.over) ℂ) →
    ∀ (eZ : Polynomial (OrdinaryCohomologyRing
        (ComplexPoint YZ) ℂ) ≃+*
        BorelCohomologyRing (ComplexPoint YZ) ℂ),
      (∀ a, eZ (Polynomial.C a) =
        ordinaryToBorelCohomology (ComplexPoint YZ) (fun _ _ => rfl) a) →
      (eZ Polynomial.X = borelLambda (ComplexPoint YZ) ℂ) →
    let eval0X (w : BorelCohomologyRing (ComplexPoint (masterBlowup X.over I)) ℂ) :
        OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
      (eX.symm (ρ w).1).coeff 0
    let eval0Z (c : BorelCohomologyRing (ComplexPoint YZ) ℂ) :
        OrdinaryCohomologyRing (ComplexPoint YZ) ℂ :=
      (eZ.symm c).coeff 0
    ∀ c : BorelCohomologyRing (ComplexPoint YZ) ℂ,
      eval0X (push.2.2 c) =
        gysOrd (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) (eval0Z c)) := by
  dsimp only
  intro eX heX_C heX_X eZ heZ_C heZ_X c
  haveI : IsIntegral X.over.left := X.isIntegral
  haveI : IsGrothendieckProjective X.over.hom :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective X
  haveI : LocallyOfFiniteType X.over.hom := IsProper.toLocallyOfFiniteType
  haveI : Nonempty (ComplexPoint X.over) :=
    AlgebraicGeometry.ComplexPoint.instNonemptyComplexPoint X.over
  haveI : LocallyOfFiniteType (Over.mk (I.subschemeι ≫ X.over.hom)).hom := by
    change LocallyOfFiniteType (I.subschemeι ≫ X.over.hom)
    exact inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ X.over.hom))
  haveI : AlgebraicGeometry.IsIntegral (Over.mk (I.subschemeι ≫ X.over.hom)).left := by
    change AlgebraicGeometry.IsIntegral I.subscheme
    infer_instance
  haveI : Nonempty (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    inferInstance
  let W := masterBlowup X.over I
  let Xt := Over.mk (I.blowUpπ ≫ X.over.hom)
  let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
  let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let ZP := YZ ⊗ Pline
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X Torus) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI := projectiveLineScalingProductAction YZ
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X Torus) (ComplexPoint ZP) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint ZP) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul ZP
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint YZ) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint YZ))
  letI := trivialTorusAction_continuousSMul (ComplexPoint YZ)
  let H := masterBorelSupportCharts X.over I r hr codimension g
  let d := H.choose
  have hC := H.choose_spec.choose
  have hiw := H.choose_spec.choose_spec.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  have hj := hData.1
  have hproj := hData.2.1
  let smooth := hData.2.2
  let smoothX := smooth.choose
  let smoothXt := smooth.choose_spec.choose
  let smoothZP := smooth.choose_spec.choose_spec.choose
  let smoothW := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hstageZP := hCharts.2.2.1
  have hstageW := hCharts.2.2.2
  letI : SmoothOfRelativeDimension (d + 1) ZP.hom := smoothZP
  letI : SmoothOfRelativeDimension (d + r + 1) W.hom := smoothW
  have hd : d + r = n := by
    have h1 : Order.krullDim X.over.left = (d + r : ℕ) := by
      haveI : SmoothOfRelativeDimension (d + r) X.over.hom := smoothX
      exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.over.hom) (d := d + r)
    have h2 : Order.krullDim X.over.left = (n : ℕ) :=
      SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.over.hom) (d := n)
    have h1' : (Order.krullDim X.over.left : WithBot ℕ∞) = (d + r : ℕ) := h1
    have h2' : (Order.krullDim X.over.left : WithBot ℕ∞) = (n : ℕ) := h2
    exact_mod_cast h1'.symm.trans h2'
  have hnr : n - r = d := by omega
  let p0 := ProjectiveSpace.toBase (Fin 2) S
  let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hzero : zero ≫ p0 = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  letI : IsClosedImmersion zero :=
    isClosedImmersion_of_comp_eq_id p0 zero hzero
  let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    X.over.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.over.hom) rfl r hr codimension zero hzero
  let sliceXbig : X.over.left ⟶ pullback X.over.hom p0 :=
    pullback.lift (𝟙 X.over.left) (X.over.hom ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  let Cprov : (X.over ⊗ Pline).left.IdealSheafData :=
    I.comap (pullback.fst X.over.hom p0) ⊔ sliceXbig.ker
  let aOver : YZ ⟶ X.over := Over.homMk I.subschemeι rfl
  let pr1 : ZP ⟶ YZ := Over.homMk maps.2 (fst YZ Pline).w
  let jW : ZP ⟶ W :=
    Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X.over I).symm)) hiw
  let sliceInfYZ : YZ ⟶ ZP :=
    CartesianMonoidalCategory.lift (𝟙 YZ)
      (toUnit YZ ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
  let sliceInfX : X.over ⟶ X.over ⊗ Pline :=
    CartesianMonoidalCategory.lift (𝟙 X.over)
      (toUnit X.over ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
  have hjW : jW ≫ masterBlowupBlowdown X.over I = aOver ⊗ₘ 𝟙 Pline :=
    supportGysin_jW_blowdown X I n r hr hrn codimension g
  haveI hjClosed : IsClosedImmersion jW.left :=
    supportGysin_jW_closed X I n r hr hrn codimension g
  have hslice_j : sliceInfYZ ≫ jW = aOver ≫ g.infinityComponent :=
    sliceInfinity_comp_eq_infinityComponent X.over I g jW hjW
  let cn := masterCenterNormalData X I r hr codimension
  letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
    infer_instance
  let ρ := masterBorelRestriction (R := ℂ) X.over I g
  let push := masterBorelSupportGysin (R := ℂ) X.over I r hr codimension g
  let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
    TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
  letI := complexChartRealCharts n (ComplexPoint X.over)
  letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
  let oX := complexChartTauOrientationData n (ComplexPoint X.over)
  let oZ := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
  let gysOrd : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
    DirectSum.toModule ℂ ℕ _ fun k =>
      (DirectSum.lof ℂ ℕ _ (k + 2 * r)).comp
        (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
          (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop k (k + 2 * r) (by omega))
  let eval0X (w : BorelCohomologyRing (ComplexPoint W) ℂ) :
      OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
    (eX.symm (ρ w).1).coeff 0
  let eval0Z (z : BorelCohomologyRing (ComplexPoint YZ) ℂ) :
      OrdinaryCohomologyRing (ComplexPoint YZ) ℂ :=
    (eZ.symm z).coeff 0
  letI : MulAction ℂˣ (ComplexPoint cn.1.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint cn.1.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint cn.1.over)
  haveI hsliceClosed : IsClosedImmersion sliceInfYZ.left :=
    supportGysin_sliceInfinity_closed X I n r hr hrn codimension g
  haveI hInfClosed : IsClosedImmersion g.infinityComponent.left :=
    supportGysin_infinityComponent_closed X I n r hr hrn codimension g
  have hsliceEquiv : ∀ (t : ℂˣ) (z : ComplexPoint YZ),
      Point.continuousMap sliceInfYZ (t • z) = t • Point.continuousMap sliceInfYZ z :=
    sliceInfinity_point_equivariant YZ
  have hInfEquiv : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have htrivX : ∀ (t : ℂˣ) (x : ComplexPoint X.over), t • x = x := fun _ _ => rfl
  have htrivYZ : ∀ (t : ℂˣ) (x : ComplexPoint YZ), t • x = x := fun _ _ => rfl
  have hHom : ∀ (k : ℕ) (α : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint YZ) k),
      eval0X (push.2.2 (DirectSum.lof ℂ ℕ _ k α)) =
        gysOrd (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (eval0Z (DirectSum.lof ℂ ℕ _ k α))) := by
    intro k α
    let s := k + 2 * r
    have hks : k ≤ s := by omega
    let gamma : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint ZP) k :=
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap pr1) hproj k).hom α
    let aC : C(ComplexPoint cn.1.over, ComplexPoint X.over) :=
      Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl)
    let jInf : C(ComplexPoint X.over, borelApproximation (ComplexPoint W) s) :=
      (borelApproximationMap (Point.continuousMap g.infinityComponent) hInfEquiv s).hom.comp
        (borelFibreInclusion (ComplexPoint X.over) s).hom
    have hcn_map : ∀ w : ComplexPoint cn.1.over, Point.map cn.2.1.hom w = w := by
      intro w
      have hf := (HodgeAtoms.masterCenterNormalData_inducedTopCat_id X I r hr codimension).2
      have hw := congrArg (fun f : TopCat.of (ComplexPoint cn.1.over) ⟶
          TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) => f w) hf
      rw [TopCat.ofHom_apply] at hw
      have hw' : (Point.continuousMap cn.2.1.hom) w = w := hw.trans (by rfl)
      exact (show (Point.continuousMap cn.2.1.hom) w = Point.map cn.2.1.hom w from rfl).symm.trans hw'
    have haC : ∀ z : ComplexPoint YZ, aC z = Point.map aOver z := by
      intro z
      exact (Point.map_comp_apply cn.2.1.hom aOver z).trans
        (congrArg (Point.map aOver) (hcn_map z))
    letI := (hstageZP s).choose
    letI := (hstageZP s).choose_spec.choose
    letI := (hstageZP s).choose_spec.choose_spec.choose
    letI := (hstageZP s).choose_spec.choose_spec.choose_spec.1
    letI := (hstageW s).choose
    letI := (hstageW s).choose_spec.choose
    letI := (hstageW s).choose_spec.choose_spec.choose
    letI := (hstageW s).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation ((d + 1) + s)
      (borelApproximation (ComplexPoint ZP) s)).choose
    letI := (complexChartTauOrientation ((d + r + 1) + s)
      (borelApproximation (ComplexPoint W) s)).choose
    let oZPs := (complexChartTauOrientation ((d + 1) + s)
      (borelApproximation (ComplexPoint ZP) s)).choose_spec.choose
    let oWs := (complexChartTauOrientation ((d + r + 1) + s)
      (borelApproximation (ComplexPoint W) s)).choose_spec.choose
    let xi : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) s :=
      bettiOrientedGysinPushforward ℂ (2 * ((d + 1) + s)) (2 * ((d + r + 1) + s))
        (borelApproximation (ComplexPoint ZP) s) (borelApproximation (ComplexPoint W) s)
        oZPs oWs
        (borelApproximationMap (Point.continuousMap jW) hj s) k s (by omega)
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) (ComplexPoint ZP) k s (by omega)).symm gamma)
    have hpushExpr : push.2.2 (DirectSum.lof ℂ ℕ _ k α) =
        DirectSum.lof ℂ ℕ _ s xi := by
      rw [masterBorelSupportGysin_snd_snd_apply X.over I r hr codimension g
        (DirectSum.lof ℂ ℕ _ k α)]
      change finiteBorelComplexGysin (R := ℂ) (d + 1) (d + r + 1) (by omega)
        (Point.continuousMap jW) hj hstageZP hstageW
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj
          (DirectSum.lof (ModuleCat.of ℂ ℂ) ℕ _ k α)) = _
      rw [borelCohomologyRingPullback_apply_of (Point.continuousMap pr1) hproj k α]
      change finiteBorelComplexGysin (R := ℂ) (d + 1) (d + r + 1) (by omega)
        (Point.continuousMap jW) hj hstageZP hstageW
        (DirectSum.lof (ModuleCat.of ℂ ℂ) ℕ _ k gamma) = _
      rw [finiteBorelComplexGysin_apply_of_stage_general (d + 1) (d + r + 1) (by omega)
        (Point.continuousMap jW) hj hstageZP hstageW k gamma s (by omega)]
    have hX_eval : eval0X (push.2.2 (DirectSum.lof ℂ ℕ _ k α)) =
        DirectSum.of (fun d => ((TopCat.of (ComplexPoint X.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) s
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom jInf) s).hom xi) := by
      rw [hpushExpr]
      have hρ1 : (ρ (DirectSum.lof ℂ ℕ _ s xi)).1 =
          borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent)
            hInfEquiv (DirectSum.lof ℂ ℕ _ s xi) := by
        have h := HodgeAtoms.masterBorelRestriction_apply (R := ℂ) X.over I g
          (DirectSum.lof ℂ ℕ _ s xi)
        exact congrArg Prod.fst h
      change (eX.symm (ρ (DirectSum.lof ℂ ℕ _ s xi)).1).coeff 0 = _
      rw [hρ1, borelCohomologyRingPullback_apply_of (R := ℂ)
        (Point.continuousMap g.infinityComponent) hInfEquiv s xi,
        eval_zero_coeff_lof (ComplexPoint X.over) htrivX eX heX_C heX_X,
        borelRestriction_eq_singularCohomologyMap]
      exact congrArg (DirectSum.of (fun i => ((TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i : Type)) s)
        (TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion (ComplexPoint X.over) s)
          (borelApproximationMap (Point.continuousMap g.infinityComponent) hInfEquiv s) s xi).symm
    have hZ_eval := eval_zero_coeff_lof (ComplexPoint YZ) htrivYZ eZ heZ_C heZ_X k α
    have hCN_id : (TopCat.ofHom (Point.continuousMap cn.2.1.hom) :
        TopCat.of (ComplexPoint YZ) ⟶ TopCat.of (ComplexPoint YZ)) =
        𝟙 (TopCat.of (ComplexPoint YZ)) :=
      (HodgeAtoms.masterCenterNormalData_inducedTopCat_id X I r hr codimension).2
    have hCNpull : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of (fun d => ((TopCat.of (ComplexPoint YZ)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) k
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion (ComplexPoint YZ) k) k).hom α)) =
        DirectSum.of (fun d => ((TopCat.of (ComplexPoint cn.1.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) k
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion (ComplexPoint YZ) k) k).hom α) := by
      have hid := congrArg (fun f : TopCat.of (ComplexPoint YZ) ⟶ TopCat.of (ComplexPoint YZ) =>
        ordinaryCohomologyPullback ℂ f.hom) hCN_id
      rw [show ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) =
          ordinaryCohomologyPullback ℂ (𝟙 (TopCat.of (ComplexPoint YZ)) : TopCat.of (ComplexPoint YZ) ⟶ TopCat.of (ComplexPoint YZ)).hom from hid]
      exact ordinaryCohomologyPullback_id_apply _
    have hRHS_eval : gysOrd (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (eval0Z (DirectSum.lof ℂ ℕ _ k α))) =
        DirectSum.of (fun d => ((TopCat.of (ComplexPoint X.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) s
          ((bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop k s
            (by omega)) ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion (ComplexPoint YZ) k) k).hom α)) := by
      dsimp only [eval0Z]
      rw [hZ_eval, hCNpull]
      exact DirectSum.toModule_lof ℂ
        (M := fun i => ((TopCat.of (ComplexPoint cn.1.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i : Type))
        (N := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (φ := fun i => (DirectSum.lof ℂ ℕ _ (i + 2 * r)).comp
          (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop i (i + 2 * r) (by omega)))
        k ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion (ComplexPoint YZ) k) k).hom α)
    haveI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension (n - r) YZ.hom := by
      change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
      infer_instance
    rw [hX_eval, hRHS_eval]
    by_cases hk : k ≤ 2 * d
    · have hpr1 : pr1 = fst YZ Pline := by
        apply Over.OverMorphism.ext
        rfl
      have hslice_fst : sliceInfYZ ≫ fst YZ Pline = 𝟙 YZ :=
        CartesianMonoidalCategory.lift_fst (𝟙 YZ)
          (toUnit YZ ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
      have hbd_fst_equiv : ∀ (t : ℂˣ) (w : ComplexPoint W),
          Point.continuousMap (masterBlowupBlowdown X.over I ≫ fst X.over Pline) (t • w) =
            t • Point.continuousMap (masterBlowupBlowdown X.over I ≫ fst X.over Pline) w := by
        letI : ModObj (Grp.X Torus) (X.over ⊗ Pline) :=
          projectiveLineScalingProductAction X.over
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))
        letI : MulAction (𝟙_ (Over S) ⟶ Grp.X Torus) (ComplexPoint (X.over ⊗ Pline)) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over S))
        letI : MulAction ℂˣ (ComplexPoint (X.over ⊗ Pline)) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        haveI : IsModHom (Grp.X Torus) (masterBlowupBlowdown X.over I) := g.blowdown_equivariant
        have hfst_smul : ∀ (t : ℂˣ) (y : ComplexPoint (X.over ⊗ Pline)),
            Point.map (fst X.over Pline) (t • y) = Point.map (fst X.over Pline) y := by
          intro t y
          let m : 𝟙_ (Over S) ⟶ Grp.X Torus := ClosedPointAction.pointsEquiv.symm t
          change (m • y) ≫ fst X.over Pline = y ≫ fst X.over Pline
          rw [Hom.smul_def, Category.assoc, projectiveLineScalingProductAction_smul,
            projectiveLineScalingProductMorphism_def, lift_fst, ← Category.assoc, lift_snd]
        intro t w
        have hsmul : Point.map (masterBlowupBlowdown X.over I) (t • w) =
            t • Point.map (masterBlowupBlowdown X.over I) w := by
          let m : 𝟙_ (Over S) ⟶ Grp.X Torus := ClosedPointAction.pointsEquiv.symm t
          change Point.map (masterBlowupBlowdown X.over I) (m • w) =
            m • Point.map (masterBlowupBlowdown X.over I) w
          exact IsModHom.map_smul (masterBlowupBlowdown X.over I) m w
        change Point.map (masterBlowupBlowdown X.over I ≫ fst X.over Pline) (t • w) =
          t • Point.map (masterBlowupBlowdown X.over I ≫ fst X.over Pline) w
        calc
          Point.map (masterBlowupBlowdown X.over I ≫ fst X.over Pline) (t • w)
              = Point.map (fst X.over Pline)
                  (Point.map (masterBlowupBlowdown X.over I) (t • w)) := rfl
          _ = Point.map (fst X.over Pline)
                (t • Point.map (masterBlowupBlowdown X.over I) w) := by rw [hsmul]
          _ = Point.map (fst X.over Pline)
                (Point.map (masterBlowupBlowdown X.over I) w) := hfst_smul t _
          _ = t • Point.map (fst X.over Pline)
                (Point.map (masterBlowupBlowdown X.over I) w) := rfl
      let bd := masterBlowupBlowdown X.over I ≫ fst X.over Pline
      have hsec : sliceInfYZ ≫ pr1 = 𝟙 YZ := by rw [hpr1, hslice_fst]
      have hsec' : g.infinityComponent ≫ bd = 𝟙 X.over := by
        dsimp only [bd]
        rw [← Category.assoc, g.infinity_over]
        exact CartesianMonoidalCategory.lift_fst _ _
      have hpr : jW ≫ bd = pr1 ≫ aOver := by
        dsimp only [bd]
        rw [← Category.assoc, hjW, tensorHom_fst, hpr1]
      have hbc := @borelStage_gysin_of_retractions (n - r) n (d + 1) (d + r + 1)
        (ComplexPoint YZ) (ComplexPoint X.over) (ComplexPoint ZP) (ComplexPoint W)
        inferInstance (inferInstanceAs (T2Space (ComplexPoint cn.1.over)))
        (inferInstanceAs (CompactSpace (ComplexPoint cn.1.over))) inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        htrivYZ htrivX hstageZP hstageW aC
        (Point.continuousMap sliceInfYZ) (Point.continuousMap g.infinityComponent)
        (Point.continuousMap jW) (Point.continuousMap pr1) (Point.continuousMap bd)
        hsliceEquiv hInfEquiv hj hproj hbd_fst_equiv
        (closedImmersion_complexPoint_isSmoothEmbedding sliceInfYZ (d + 1) (n - r))
        (closedImmersion_complexPoint_isSmoothEmbedding g.infinityComponent (d + r + 1) n)
        (closedImmersion_complexPoint_isSmoothEmbedding jW (d + r + 1) (d + 1))
        (complexPoint_map_contMDiff ZP YZ pr1 (d + 1) (n - r))
        (complexPoint_map_contMDiff W X.over bd (d + r + 1) n)
        (fun x => (Point.map_comp_apply sliceInfYZ jW x).symm.trans
          ((congrArg (fun m : YZ ⟶ W => Point.map m x) hslice_j).trans
          ((Point.map_comp_apply aOver g.infinityComponent x).trans
            (congrArg (Point.map g.infinityComponent) (haC x).symm))))
        (fun x => (Point.map_comp_apply sliceInfYZ pr1 x).symm.trans
          ((congrArg (fun m : YZ ⟶ YZ => Point.map m x) hsec).trans (by simp)))
        (fun x => (Point.map_comp_apply g.infinityComponent bd x).symm.trans
          ((congrArg (fun m : X.over ⟶ X.over => Point.map m x) hsec').trans (by simp)))
        (fun x => (Point.map_comp_apply jW bd x).symm.trans
          ((congrArg (fun m : ZP ⟶ X.over => Point.map m x) hpr).trans
          ((Point.map_comp_apply pr1 aOver x).trans (haC _).symm)))
        k s hks (by omega) (by omega) (by omega) (by omega) α
      exact congrArg (DirectSum.of
        (fun i => ((TopCat.of (ComplexPoint X.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i : Type)) s) hbc
    · apply congrArg (DirectSum.of (fun i => ((TopCat.of (ComplexPoint X.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i : Type)) s)
      have hzero := HodgeAtoms.cohomology_eq_zero_of_gt (K := ℂ) (B := ComplexPoint X.over)
        (2 * n) (k := s) (by omega)
      exact (hzero _).trans (hzero _).symm
  have heval0X_add : ∀ a b : BorelCohomologyRing (ComplexPoint W) ℂ,
      eval0X (a + b) = eval0X a + eval0X b := by
    intro a b
    simp only [eval0X]
    rw [map_add ρ a b, Prod.fst_add, map_add eX.symm, Polynomial.coeff_add]
  have heval0X_zero : eval0X 0 = 0 := by
    simp only [eval0X]
    rw [map_zero ρ, Prod.fst_zero, map_zero eX.symm, Polynomial.coeff_zero]
  have heval0Z_add : ∀ a b : BorelCohomologyRing (ComplexPoint YZ) ℂ,
      eval0Z (a + b) = eval0Z a + eval0Z b := by
    intro a b
    simp only [eval0Z]
    rw [map_add eZ.symm, Polynomial.coeff_add]
  have heval0Z_zero : eval0Z 0 = 0 := by
    simp only [eval0Z]
    rw [map_zero eZ.symm, Polynomial.coeff_zero]
  change eval0X (push.2.2 c) =
    gysOrd (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) (eval0Z c))
  induction c using DirectSum.induction_on with
  | zero =>
    rw [map_zero, heval0X_zero, heval0Z_zero,
      map_zero (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)),
      map_zero gysOrd]
  | add x y hx hy =>
    rw [map_add (push.2.2), heval0X_add, heval0Z_add,
      map_add (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)),
      map_add gysOrd, hx, hy]
  | of k α =>
    simpa only [DirectSum.lof_eq_of] using hHom k α

end HodgeAtoms

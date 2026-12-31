module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_aux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.support_gysin_infinity_eval_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
public import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.master_borel_pushforward_lambda.transverse_base_change
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api.api
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_charts
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.def.iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_comm_exact
import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.hfactor
import HodgeAtoms.Nodes.def.iritani_z_times_p1_strict_transform_closed_immersion.api
import HodgeAtoms.Nodes.def.iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.def.iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
public import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.api
public import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
public import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_affine_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.api
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology.Singular
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The induced stage map on fibre inclusions commutes with the stage maps of an
equivariant square that commutes pointwise. -/
theorem borelStage_fibre_comm
    {A B C D : Type}
    [TopologicalSpace A] [MulAction ℂˣ A]
    [TopologicalSpace B] [MulAction ℂˣ B]
    [TopologicalSpace C] [MulAction ℂˣ C]
    [TopologicalSpace D] [MulAction ℂˣ D]
    (f : C(B, D)) (hf : ∀ (t : ℂˣ) (y : B), f (t • y) = t • f y)
    (g : C(A, B)) (hg : ∀ (t : ℂˣ) (x : A), g (t • x) = t • g x)
    (h : C(C, D)) (hh : ∀ (t : ℂˣ) (x : C), h (t • x) = t • h x)
    (a : C(A, C)) (hcomm : ∀ x : A, f (g x) = h (a x)) (s : ℕ) (x : A) :
    borelApproximationMap f hf s
        (borelApproximationMap g hg s (borelFibreInclusion A s x)) =
      borelApproximationMap h hh s
        (borelFibreInclusion C s (a x)) := by
  let e0 : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (s + 1) → ℂ); simp⟩
  rw [borelFibreInclusion_apply (Y := A) s x,
    borelApproximationMap_mk g hg s e0 x,
    borelApproximationMap_mk f hf s e0 (g x),
    borelFibreInclusion_apply (Y := C) s (a x),
    borelApproximationMap_mk h hh s e0 (a x)]
  exact congrArg (fun y => TauCeti.BalancedProduct.mk ℂˣ e0 y) (hcomm x)

/-- The infinity slice is equivariant for the scaled projective-line action on
complex points. -/
theorem sliceInfinity_point_equivariant (YZ : Over S) :
    let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let ZP := YZ ⊗ Pline
    letI : ModObj (Grp.X T) ZP :=
      projectiveLineScalingProductAction YZ
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint ZP) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint ZP) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : MulAction ℂˣ (ComplexPoint YZ) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint YZ))
    let sliceInfYZ : YZ ⟶ ZP :=
      CartesianMonoidalCategory.lift (𝟙 YZ)
        (toUnit YZ ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
    ∀ (t : ℂˣ) (z : ComplexPoint YZ),
      Point.continuousMap sliceInfYZ (t • z) =
        t • Point.continuousMap sliceInfYZ z := by
  dsimp only
  let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let ZP := YZ ⊗ Pline
  letI : ModObj (Grp.X T) ZP :=
    projectiveLineScalingProductAction YZ
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint ZP) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint ZP) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : MulAction ℂˣ (ComplexPoint YZ) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint YZ))
  let sliceInfYZ : YZ ⟶ ZP :=
    CartesianMonoidalCategory.lift (𝟙 YZ)
      (toUnit YZ ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
  intro t z
  have htz : t • z = z := rfl
  rw [htz]
  let t₀ := ClosedPointAction.pointsEquiv.symm t
  have hzu : z ≫ toUnit YZ = 𝟙 (𝟙_ (Over S)) := toUnit_unique _ _
  have hLHS : z ≫ CartesianMonoidalCategory.lift (𝟙 YZ)
      (toUnit YZ ≫ scalingActionEndpoint (B := S) (1 : Fin 2)) =
      lift z (scalingActionEndpoint (B := S) (1 : Fin 2)) := by
    rw [comp_lift, Category.comp_id, ← Category.assoc, hzu]
    exact congrArg (fun f => lift z f) (Category.id_comp _)
  have hd : lift t₀ (lift z (scalingActionEndpoint (B := S) (1 : Fin 2))) ≫
      (snd (Grp.X T) ZP ≫ snd YZ Pline) =
      scalingActionEndpoint (B := S) (1 : Fin 2) := by
    rw [← Category.assoc, lift_snd, lift_snd]
  have hc1 : lift t₀ (lift z (scalingActionEndpoint (B := S) (1 : Fin 2))) ≫
      (snd (Grp.X T) ZP ≫ fst YZ Pline) = z := by
    rw [← Category.assoc, lift_snd, lift_fst]
  have hlem : lift t₀ (𝟙 (𝟙_ (Over S))) ≫
      (Grp.X T ◁ scalingActionEndpoint (B := S) (1 : Fin 2)) =
      lift t₀ (scalingActionEndpoint (B := S) (1 : Fin 2)) := by
    rw [lift_whiskerLeft, Category.id_comp]
  have hfixed : scalingActionEndpoint (B := S) (1 : Fin 2) =
      lift t₀ (scalingActionEndpoint (B := S) (1 : Fin 2)) ≫
        projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
    calc scalingActionEndpoint (B := S) (1 : Fin 2)
        = 𝟙 (𝟙_ (Over S)) ≫ scalingActionEndpoint (B := S) (1 : Fin 2) :=
          (Category.id_comp _).symm
      _ = (lift t₀ (𝟙 (𝟙_ (Over S))) ≫ snd (Grp.X T) (𝟙_ (Over S))) ≫
            scalingActionEndpoint (B := S) (1 : Fin 2) := by rw [lift_snd]
      _ = lift t₀ (𝟙 (𝟙_ (Over S))) ≫
            (snd (Grp.X T) (𝟙_ (Over S)) ≫
              scalingActionEndpoint (B := S) (1 : Fin 2)) :=
          Category.assoc _ _ _
      _ = lift t₀ (𝟙 (𝟙_ (Over S))) ≫
            ((Grp.X T ◁ scalingActionEndpoint (B := S) (1 : Fin 2)) ≫
              projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)) := by
          rw [← scalingActionEndpoint_fixed (1 : Fin 2)]
      _ = (lift t₀ (𝟙 (𝟙_ (Over S))) ≫
            (Grp.X T ◁ scalingActionEndpoint (B := S) (1 : Fin 2))) ≫
              projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) :=
          (Category.assoc _ _ _).symm
      _ = lift t₀ (scalingActionEndpoint (B := S) (1 : Fin 2)) ≫
            projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
          rw [hlem]
  have hc2 : lift t₀ (lift z (scalingActionEndpoint (B := S) (1 : Fin 2))) ≫
      (lift (fst (Grp.X T) ZP) (snd (Grp.X T) ZP ≫ snd YZ Pline) ≫
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul) =
      lift t₀ (scalingActionEndpoint (B := S) (1 : Fin 2)) ≫
        projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
    rw [← Category.assoc, comp_lift, lift_fst, hd, projectiveLineChartAction_smul]
  rw [show Point.continuousMap sliceInfYZ z =
      lift z (scalingActionEndpoint (B := S) (1 : Fin 2)) from hLHS]
  change lift z (scalingActionEndpoint (B := S) (1 : Fin 2)) =
    t₀ • lift z (scalingActionEndpoint (B := S) (1 : Fin 2))
  rw [Hom.smul_def, projectiveLineScalingProductAction_smul,
    projectiveLineScalingProductMorphism_def, comp_lift, hc1, hc2, ← hfixed]

/-- The strict transform inclusion into the master blowup followed by the blowdown is the
product inclusion of the center times the trivialisation of the projective line. -/
theorem supportGysin_jW_blowdown
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let ZP := YZ ⊗ Pline
    let H := masterBorelSupportCharts X.over I r hr codimension g
    let hC := H.choose_spec.choose
    let hiw := H.choose_spec.choose_spec.choose
    let p0 := ProjectiveSpace.toBase (Fin 2) S
    let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left
    let hzero : zero ≫ p0 = 𝟙 S :=
      (scalingActionEndpoint (B := S) (0 : Fin 2)).w
    letI : IsClosedImmersion zero :=
      isClosedImmersion_of_comp_eq_id p0 zero hzero
    let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
      X.over.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.over.hom) rfl r hr
      codimension zero hzero
    let aOver : YZ ⟶ X.over := Over.homMk I.subschemeι rfl
    let jW : ZP ⟶ masterBlowup X.over I :=
      Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X.over I).symm)) hiw
    jW ≫ masterBlowupBlowdown X.over I = aOver ⊗ₘ 𝟙 Pline := by
  dsimp only
  let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
  let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let ZP := YZ ⊗ Pline
  let H := masterBorelSupportCharts X.over I r hr codimension g
  let hC := H.choose_spec.choose
  let hiw := H.choose_spec.choose_spec.choose
  let p0 := ProjectiveSpace.toBase (Fin 2) S
  let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  let hzero : zero ≫ p0 = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  letI : IsClosedImmersion zero :=
    isClosedImmersion_of_comp_eq_id p0 zero hzero
  let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    X.over.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.over.hom) rfl r hr
    codimension zero hzero
  let sliceXbig : X.over.left ⟶ pullback X.over.hom p0 :=
    pullback.lift (𝟙 X.over.left) (X.over.hom ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  let Cprov : (X.over ⊗ Pline).left.IdealSheafData :=
    I.comap (pullback.fst X.over.hom p0) ⊔ sliceXbig.ker
  let aOver : YZ ⟶ X.over := Over.homMk I.subschemeι rfl
  let jW : ZP ⟶ masterBlowup X.over I :=
    Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X.over I).symm)) hiw
  apply Over.OverMorphism.ext
  let C := masterBlowupCentre X.over I
  let Y := X.over ⊗ Pline
  have tr (J K : Y.left.IdealSheafData) (e : J = K) :
      eqToHom (congrArg Scheme.IdealSheafData.blowUp e) ≫ K.blowUpπ = J.blowUpπ := by
    subst K
    simp
  have hCπ : eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) ≫ C.blowUpπ =
      Cprov.blowUpπ := tr Cprov C hC
  have heq :
      eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X.over I).symm) ≫ eqToHom (masterBlowup_left X.over I) =
        eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) := by
    rw [eqToHom_trans]
  have hmaps : maps.1 ≫ Cprov.blowUpπ =
      pullback.map (I.subschemeι ≫ X.over.hom) p0 X.over.hom p0 I.subschemeι
        (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp) :=
    (HodgeAtoms.iritaniZTimesP1StrictTransformClosedImmersion_api
      X.over.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.over.hom) rfl r hr
      codimension zero hzero).1
  rw [Over.comp_left, masterBlowupBlowdown_left]
  change (maps.1 ≫ eqToHom _) ≫ (eqToHom (masterBlowup_left X.over I) ≫ C.blowUpπ) =
    (aOver ⊗ₘ 𝟙 Pline).left
  calc
    (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X.over I).symm)) ≫
        (eqToHom (masterBlowup_left X.over I) ≫ C.blowUpπ)
        = maps.1 ≫ (eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
            (masterBlowup_left X.over I).symm) ≫ eqToHom (masterBlowup_left X.over I) ≫
            C.blowUpπ) := by simp only [Category.assoc]
    _ = maps.1 ≫ (eqToHom (congrArg Scheme.IdealSheafData.blowUp hC) ≫ C.blowUpπ) := by
      refine congrArg (fun f => maps.1 ≫ f) ?_
      exact congrArg (fun f => f ≫ C.blowUpπ) heq
    _ = maps.1 ≫ Cprov.blowUpπ := congrArg (fun f => maps.1 ≫ f) hCπ
    _ = pullback.map (I.subschemeι ≫ X.over.hom) p0 X.over.hom p0 I.subschemeι
        (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp) := hmaps
    _ = (aOver ⊗ₘ 𝟙 Pline).left := by
      rw [Over.tensorHom_left]
      rfl

/-- The strict transform inclusion into the master blowup is a closed immersion. -/
theorem supportGysin_jW_closed
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let ZP := YZ ⊗ Pline
    let H := masterBorelSupportCharts X.over I r hr codimension g
    let hC := H.choose_spec.choose
    let hiw := H.choose_spec.choose_spec.choose
    let p0 := ProjectiveSpace.toBase (Fin 2) S
    let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left
    let hzero : zero ≫ p0 = 𝟙 S :=
      (scalingActionEndpoint (B := S) (0 : Fin 2)).w
    letI : IsClosedImmersion zero :=
      isClosedImmersion_of_comp_eq_id p0 zero hzero
    let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
      X.over.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.over.hom) rfl r hr
      codimension zero hzero
    let jW : ZP ⟶ masterBlowup X.over I :=
      Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X.over I).symm)) hiw
    IsClosedImmersion jW.left := by
  dsimp only
  let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
  let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let ZP := YZ ⊗ Pline
  let H := masterBorelSupportCharts X.over I r hr codimension g
  let hC := H.choose_spec.choose
  let hiw := H.choose_spec.choose_spec.choose
  let p0 := ProjectiveSpace.toBase (Fin 2) S
  let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  let hzero : zero ≫ p0 = 𝟙 S :=
    (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  letI : IsClosedImmersion zero :=
    isClosedImmersion_of_comp_eq_id p0 zero hzero
  let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    X.over.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.over.hom) rfl r hr
    codimension zero hzero
  let sliceXbig : X.over.left ⟶ pullback X.over.hom p0 :=
    pullback.lift (𝟙 X.over.left) (X.over.hom ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  let Cprov : (X.over ⊗ Pline).left.IdealSheafData :=
    I.comap (pullback.fst X.over.hom p0) ⊔ sliceXbig.ker
  let jW : ZP ⟶ masterBlowup X.over I :=
    Over.homMk (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X.over I).symm)) hiw
  haveI : IsProjective X.over.hom := X.projective
  haveI : ConnectedSpace X.over.left := inferInstance
  let jC : ZP.left ⟶ (X.over ⊗ Pline).left :=
    pullback.map (I.subschemeι ≫ X.over.hom) p0 X.over.hom p0 I.subschemeι
      (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S) (by simp) (by simp)
  let D := Cprov.comap jC
  have hD : D.IsEffectiveCartierIdeal :=
    HodgeAtoms.iritani_z_times_p1_center_cartier X.over.hom I
      (I.subschemeι ≫ X.over.hom) rfl r hr codimension zero hzero
  haveI : IsIso D.blowUpπ :=
    Scheme.IdealSheafData.blowUp.isIso_π_of_isInvertible D
      ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mp hD)
  have hCclosed : IsClosedImmersion jC := by
    have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      (inferInstance : MorphismProperty.IsMultiplicative @IsClosedImmersion).toIsStableUnderComposition
    exact CategoryTheory.MorphismProperty.pullbackMap (P := @IsClosedImmersion)
      (inferInstance : IsClosedImmersion I.subschemeι)
      (inferInstance : IsClosedImmersion (𝟙 (ProjectiveSpace (Fin 2) S)))
      (by rfl) (by simp)
  have hblow : IsClosedImmersion (Scheme.Hom.blowUpMap jC Cprov) :=
    AlgebraicGeometry.isClosedImmersion_blowUpMap_of_isClosedImmersion jC Cprov
  change IsClosedImmersion (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
    (masterBlowup_left X.over I).symm))
  change IsClosedImmersion ((inv D.blowUpπ ≫ Scheme.Hom.blowUpMap jC Cprov) ≫
    eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans (masterBlowup_left X.over I).symm))
  haveI : IsIso (inv D.blowUpπ) := inferInstance
  have h1 : IsClosedImmersion (inv D.blowUpπ ≫ Scheme.Hom.blowUpMap jC Cprov) :=
    CategoryTheory.MorphismProperty.RespectsIso.precomp @IsClosedImmersion
      (inv D.blowUpπ) (Scheme.Hom.blowUpMap jC Cprov) hblow
  haveI : IsIso (eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X.over I).symm)) := inferInstance
  exact CategoryTheory.MorphismProperty.RespectsIso.postcomp @IsClosedImmersion
    (eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
      (masterBlowup_left X.over I).symm))
    (inv D.blowUpπ ≫ Scheme.Hom.blowUpMap jC Cprov) h1

/-- The section at infinity `Z -> Z x P^1` is a closed immersion on underlying schemes. -/
theorem supportGysin_sliceInfinity_closed
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let ZP := YZ ⊗ Pline
    let sliceInfYZ : YZ ⟶ ZP :=
      CartesianMonoidalCategory.lift (𝟙 YZ)
        (toUnit YZ ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
    IsClosedImmersion sliceInfYZ.left := by
  dsimp only
  let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
  let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let ZP := YZ ⊗ Pline
  let sliceInfYZ : YZ ⟶ ZP :=
    CartesianMonoidalCategory.lift (𝟙 YZ)
      (toUnit YZ ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
  haveI : SmoothOfRelativeDimension 1 (Pline).hom :=
    projective_space_smooth_relative_dimension 1
  haveI : IsProper (Pline).hom := ProjectiveSpace.toBaseProper (Fin 2) S
  haveI : IsProper (fst YZ Pline).left :=
    inferInstanceAs (IsProper (pullback.fst YZ.hom (Pline).hom))
  apply Scheme.Hom.isClosedImmersion_of_comp_eq_id _
    (f := (fst YZ Pline).left)
  have hlift : sliceInfYZ ≫ fst YZ Pline = 𝟙 YZ :=
    CartesianMonoidalCategory.lift_fst (𝟙 YZ)
      (toUnit YZ ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
  exact congrArg CommaMorphism.left hlift

/-- The infinity component inclusion `X -> W` is a closed immersion on underlying schemes. -/
theorem supportGysin_infinityComponent_closed
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let sliceInfX : X.over ⟶ X.over ⊗ Pline :=
      CartesianMonoidalCategory.lift (𝟙 X.over)
        (toUnit X.over ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
    IsClosedImmersion g.infinityComponent.left := by
  dsimp only
  let Pline := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  let sliceInfX : X.over ⟶ X.over ⊗ Pline :=
    CartesianMonoidalCategory.lift (𝟙 X.over)
      (toUnit X.over ≫ scalingActionEndpoint (B := S) (1 : Fin 2))
  have hcomp : g.infinityComponent.left ≫
      ((masterBlowupBlowdown X.over I).left ≫ (fst X.over Pline).left) =
      𝟙 X.over.left := by
    have hg := congrArg CommaMorphism.left g.infinity_over
    change g.infinityComponent.left ≫ (masterBlowupBlowdown X.over I).left = sliceInfX.left at hg
    rw [← Category.assoc, hg]
    exact congrArg CommaMorphism.left
      (CartesianMonoidalCategory.lift_fst (𝟙 X.over)
        (toUnit X.over ≫ scalingActionEndpoint (B := S) (1 : Fin 2)))
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsSeparated ((masterBlowupCentre X.over I).blowUpπ) := by
    have hproj : IsProjective ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Pline).hom) := (HodgeAtoms.masterBlowup_exists_ample X.over I).1
    haveI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Pline).hom) := inferInstance
    haveI : IsSeparated ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Pline).hom) := (inferInstance : IsProper _).toIsSeparated
    exact IsSeparated.of_comp (masterBlowupCentre X.over I).blowUpπ
      (X.over ⊗ Pline).hom
  haveI : IsSeparated ((masterBlowupBlowdown X.over I).left) := by
    rw [masterBlowupBlowdown_left]
    infer_instance
  haveI : IsProper (Pline).hom := ProjectiveSpace.toBaseProper (Fin 2) S
  haveI : IsProper (fst X.over Pline).left :=
    inferInstanceAs (IsProper (pullback.fst X.over.hom (Pline).hom))
  exact Scheme.Hom.isClosedImmersion_of_comp_eq_id g.infinityComponent.left hcomp

end HodgeAtoms

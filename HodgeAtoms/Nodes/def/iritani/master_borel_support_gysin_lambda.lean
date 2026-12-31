module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.def.iritani_z_times_p1_strict_transform_closed_immersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_borel_fixed_detection
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.projection_formula
import HodgeAtoms.Nodes.def.iritani_z_times_p1_strict_transform_closed_immersion.api
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import Hironaka.Scheme.BlowUp.ClosedImmersionLift
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The two Gysin components of `masterBorelSupportGysin` are linear over the equivariant
parameter: multiplication by the parameter on the source corresponds to multiplication by the
parameter on the master blowup. -/
theorem masterBorelSupportGysin_mul_lambda
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let push := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
    (∀ a : BorelCohomologyRing (ComplexPoint X) ℂ,
      push.2.1 (borelLambda (ComplexPoint X) ℂ * a) =
        borelLambda (ComplexPoint W) ℂ * push.2.1 a) ∧
    (∀ c : BorelCohomologyRing (ComplexPoint Z) ℂ,
      push.2.2 (borelLambda (ComplexPoint Z) ℂ * c) =
        borelLambda (ComplexPoint W) ℂ * push.2.2 c) := by
  dsimp only
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let push := masterBorelSupportGysin (R := ℂ) X I r hr hcodim g
  let ρ := masterBorelRestriction (R := ℂ) X I g
  have hs := masterBorelSupportRestrictions X I r hr hcodim g
  constructor
  · intro a
    apply masterBorelFixedDetection X I r hr hcodim g
    have hlamX : (ρ (borelLambda (ComplexPoint W) ℂ)).1 =
        borelLambda (ComplexPoint X) ℂ := by
      rw [masterBorelRestriction_apply X I g]
      exact borelCohomologyRingPullback_lambda _ _
    have hInfX := hs.2.2.2.2.2.1
    have hInfZ := hs.2.2.2.1
    have hInfXt := hs.2.1
    refine Prod.ext ?_ ?_
    · have hρmul : ρ (borelLambda (ComplexPoint W) ℂ * push.2.1 a) =
          ρ (borelLambda (ComplexPoint W) ℂ) * ρ (push.2.1 a) :=
        map_mul ρ _ _
      change (ρ (push.2.1 (borelLambda (ComplexPoint X) ℂ * a))).1 =
        (ρ (borelLambda (ComplexPoint W) ℂ * push.2.1 a)).1
      rw [hρmul]
      change (ρ (push.2.1 (borelLambda (ComplexPoint X) ℂ * a))).1 =
        (ρ (borelLambda (ComplexPoint W) ℂ) * ρ (push.2.1 a)).1
      rw [show (ρ (borelLambda (ComplexPoint W) ℂ) * ρ (push.2.1 a)).1 =
          (ρ (borelLambda (ComplexPoint W) ℂ)).1 * (ρ (push.2.1 a)).1 from rfl,
        hlamX, hInfX a, hInfX (borelLambda (ComplexPoint X) ℂ * a)]
      calc
        (-borelLambda (ComplexPoint X) ℂ) * (borelLambda (ComplexPoint X) ℂ * a) =
            -((borelLambda (ComplexPoint X) ℂ) *
              (borelLambda (ComplexPoint X) ℂ * a)) := neg_mul _ _
        _ = (borelLambda (ComplexPoint X) ℂ) *
              (-((borelLambda (ComplexPoint X) ℂ) * a)) := (mul_neg _ _).symm
        _ = (borelLambda (ComplexPoint X) ℂ) *
              ((-borelLambda (ComplexPoint X) ℂ) * a) := by rw [neg_mul]
    · refine Prod.ext ?_ ?_
      · have hρmul : ρ (borelLambda (ComplexPoint W) ℂ * push.2.1 a) =
            ρ (borelLambda (ComplexPoint W) ℂ) * ρ (push.2.1 a) :=
          map_mul ρ _ _
        change (ρ (push.2.1 (borelLambda (ComplexPoint X) ℂ * a))).2.1 =
          (ρ (borelLambda (ComplexPoint W) ℂ * push.2.1 a)).2.1
        rw [hρmul]
        change (ρ (push.2.1 (borelLambda (ComplexPoint X) ℂ * a))).2.1 =
          (ρ (borelLambda (ComplexPoint W) ℂ) * ρ (push.2.1 a)).2.1
        rw [show (ρ (borelLambda (ComplexPoint W) ℂ) * ρ (push.2.1 a)).2.1 =
          (ρ (borelLambda (ComplexPoint W) ℂ)).2.1 * (ρ (push.2.1 a)).2.1 from rfl,
          hInfZ a, mul_zero, hInfZ]
      · have hρmul : ρ (borelLambda (ComplexPoint W) ℂ * push.2.1 a) =
            ρ (borelLambda (ComplexPoint W) ℂ) * ρ (push.2.1 a) :=
          map_mul ρ _ _
        change (ρ (push.2.1 (borelLambda (ComplexPoint X) ℂ * a))).2.2 =
          (ρ (borelLambda (ComplexPoint W) ℂ * push.2.1 a)).2.2
        rw [hρmul]
        change (ρ (push.2.1 (borelLambda (ComplexPoint X) ℂ * a))).2.2 =
          (ρ (borelLambda (ComplexPoint W) ℂ) * ρ (push.2.1 a)).2.2
        rw [show (ρ (borelLambda (ComplexPoint W) ℂ) * ρ (push.2.1 a)).2.2 =
          (ρ (borelLambda (ComplexPoint W) ℂ)).2.2 * (ρ (push.2.1 a)).2.2 from rfl,
          hInfXt a, mul_zero, hInfXt]
  · intro c
    -- set up the strict-transform map and the finite Borel Gysin description
    letI := projectiveLineScalingProductAction Z
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (Z ⊗ Pline)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Z ⊗ Pline)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (Z ⊗ Pline)
    let p := ProjectiveSpace.toBase (Fin 2) S
    let zero : S ⟶ ProjectiveSpace (Fin 2) S :=
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left
    have hzero : zero ≫ p = 𝟙 S :=
      (scalingActionEndpoint (B := S) (0 : Fin 2)).w
    letI : IsClosedImmersion zero :=
      isClosedImmersion_of_comp_eq_id p zero hzero
    let maps := HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
      X.hom ⟨inferInstance, inferInstance⟩ I (I.subschemeι ≫ X.hom) rfl r hr hcodim zero hzero
    let pr1 : (Z ⊗ Pline) ⟶ Z := Over.homMk maps.2 (fst Z Pline).w
    let H := masterBorelSupportCharts X I r hr hcodim g
    let d := H.choose
    let hC := H.choose_spec.choose
    let hiw := H.choose_spec.choose_spec.choose
    let hData := H.choose_spec.choose_spec.choose_spec
    let j : (Z ⊗ Pline) ⟶ W := Over.homMk
      (maps.1 ≫ eqToHom ((congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm)) hiw
    let smooth := hData.2.2
    letI := smooth.choose
    letI := smooth.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose_spec.choose
    let hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
    let hj := hData.1
    let hproj := hData.2.1
    have hmaps : IsClosedImmersion maps.1 := by
      classical
      let p' := ProjectiveSpace.toBase (Fin 2) S
      let Y := pullback X.hom p'
      let sliceX : X.left ⟶ Y := pullback.lift (𝟙 X.left) (X.hom ≫ zero)
        (by rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
      let C : Y.IdealSheafData :=
        I.comap (pullback.fst X.hom p') ⊔ Scheme.Hom.ker sliceX
      let jP : pullback (I.subschemeι ≫ X.hom) p' ⟶ Y :=
        pullback.map (I.subschemeι ≫ X.hom) p' X.hom p' I.subschemeι
          (𝟙 (ProjectiveSpace (Fin 2) S)) (𝟙 S)
          (by simp) (by simp)
      have hD : (C.comap jP).IsEffectiveCartierIdeal :=
        HodgeAtoms.iritani_z_times_p1_center_cartier X.hom I (I.subschemeι ≫ X.hom) rfl
          r hr hcodim zero hzero
      letI : IsIso (C.comap jP).blowUpπ :=
        Scheme.IdealSheafData.blowUp.isIso_π_of_isInvertible _
          ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible _).mp hD)
      haveI hmapFst : IsClosedImmersion
          (Stacks.CategoryTheory.Limits.pullback.mapFst I.subschemeι X.hom p') :=
        CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (Stacks.CategoryTheory.Limits.pullback.isPullback_mapFst I.subschemeι X.hom p')
          inferInstance
      haveI hjP : IsClosedImmersion jP := by
        dsimp only [jP]
        rw [Stacks.CategoryTheory.Limits.pullback.map_id_eq_mapFst I.subschemeι X.hom p'
          (by simp) (by simp)]
        exact hmapFst
      dsimp only [maps]
      unfold HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
      dsimp only
      change IsClosedImmersion (inv (C.comap jP).blowUpπ ≫ Scheme.Hom.blowUpMap jP C)
      haveI : IsClosedImmersion (Scheme.Hom.blowUpMap jP C) :=
        AlgebraicGeometry.isClosedImmersion_blowUpMap_of_isClosedImmersion jP C
      haveI : IsClosedImmersion (inv (C.comap jP).blowUpπ) := by
        haveI : IsIso (inv (C.comap jP).blowUpπ) := IsIso.inv_isIso
        infer_instance
      exact IsClosedImmersion.comp _ _
    haveI hclosed_j : IsClosedImmersion j.left := by
      dsimp only [j]
      let hEq := (congrArg Scheme.IdealSheafData.blowUp hC).trans
        (masterBlowup_left X I).symm
      let hE := eqToHom hEq
      haveI hEiso : IsIso hE := (eqToIso hEq).isIso_hom
      change IsClosedImmersion (maps.1 ≫ hE)
      haveI : IsClosedImmersion maps.1 := hmaps
      exact CategoryTheory.MorphismProperty.RespectsIso.postcomp
        (P := @IsClosedImmersion) hE maps.1 hmaps
    have hfemb_j : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (d + 1) → ℂ)
        𝓘(ℂ, Fin (d + r + 1) → ℂ) ω (Point.continuousMap j) := by
      have h := closedImmersion_complexPoint_isSmoothEmbedding j (d + r + 1) (d + 1)
      simpa [Point.continuousMap] using h
    have hpush22 := masterBorelSupportGysin_snd_snd_apply X I r hr hcodim g
    have hG := hpush22 c
    have hGmul := hpush22 (borelLambda (ComplexPoint Z) ℂ * c)
    rw [hGmul, hG]
    change finiteBorelComplexGysin (R := ℂ) (d + 1) (d + r + 1) (by omega)
        (Point.continuousMap j) hj hCharts.2.2.1 hCharts.2.2.2
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj
          (borelLambda (ComplexPoint Z) ℂ * c)) =
      borelLambda (ComplexPoint W) ℂ *
        finiteBorelComplexGysin (R := ℂ) (d + 1) (d + r + 1) (by omega)
          (Point.continuousMap j) hj hCharts.2.2.1 hCharts.2.2.2
          (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj c)
    -- pull the parameter through pr1 and apply the projection formula for j
    rw [map_mul (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj),
      borelCohomologyRingPullback_lambda (R := ℂ) (Point.continuousMap pr1) hproj]
    exact finiteBorelComplexGysin_lambda_mul (F := ComplexPoint (Z ⊗ Pline))
      (W := ComplexPoint W) (d + 1) (d + r + 1) (by omega) (by omega)
      (Point.continuousMap j) hj hfemb_j hCharts.2.2.1 hCharts.2.2.2
      (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap pr1) hproj c)

end HodgeAtoms

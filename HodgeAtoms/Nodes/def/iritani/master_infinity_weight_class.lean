module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_projective_line_degree_two_class
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The torus fixes the two endpoints of the projective line. -/
private theorem endpoint_fixed (i : Fin 2) :
    letI : ModObj (Grp.X T) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let p : ComplexPoint Pline := scalingActionEndpoint (B := S) i
    ∀ t : ℂˣ, t • p = p := by
  letI : ModObj (Grp.X T) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro p t
  show (ClosedPointAction.pointsEquiv.symm t) • p = p
  have h := congrArg
    (fun m => lift (ClosedPointAction.pointsEquiv.symm t) (𝟙 (𝟙_ (Over S))) ≫ m)
    (scalingActionEndpoint_fixed (k := ℂ) (index := Fin 1) i)
  rw [Hom.smul_def]
  change lift (ClosedPointAction.pointsEquiv.symm t) _ ≫
      projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) = _
  simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc,
    Category.id_comp, Category.comp_id] using h

/-- Some equivariant class of degree two on the projective line restricts to the equivariant
parameter along every equivariant map which is constant at the origin, and to zero along every
equivariant map which is constant at infinity. -/
@[blueprint "projective_line_borel_weight_class"]
theorem exists_projectiveLine_borel_weight_class :
    letI : ModObj (Grp.X T) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul Pline
    ∃ u : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Pline) 2,
      (∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
        (f : C(F, ComplexPoint Pline)) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y),
        (∀ y, f y = scalingActionEndpoint (B := S) (0 : Fin 2)) →
          (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom u = borelLambda F ℂ 2) ∧
      ∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
        (f : C(F, ComplexPoint Pline)) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y),
        (∀ y, f y = scalingActionEndpoint (B := S) (1 : Fin 2)) →
          (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom u = 0 := by
  letI : ModObj (Grp.X T) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Pline
  let q : Projectivization ℂ (Fin 2 → ℂ) → ComplexPoint Pline :=
    ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1)
  have hq : Continuous q := ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 1)
  let h : Projectivization ℂ (Fin 2 → ℂ) ≃ₜ ComplexPoint Pline :=
    hq.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q
      ⟨projectivization_injective 1,
        ComplexProjectiveSpace.surjective_projectivizationToComplexPoint (n := 1)⟩)
  have hact : ∀ (t : ℂˣ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
      (hv' : (![v 0, t * v 1] : Fin 2 → ℂ) ≠ 0),
      t • h (Projectivization.mk ℂ v hv) = h (Projectivization.mk ℂ ![v 0, t * v 1] hv') :=
    fun t v hv hv' => projectiveLineChartAction_vector (endpoint_fixed 1) t v hv hv'
  obtain ⟨u, h0, h1⟩ := exists_borelLine_degree_two_class h hact
    (fun i => Pi.single_ne_zero_iff.mpr one_ne_zero)
  exact ⟨u, fun F _ _ _ f hf hy => h0 F f hf fun y =>
      (hy y).trans (scalingActionEndpoint_eq_vector 0),
    fun F _ _ _ f hf hy => h1 F f hf fun y =>
      (hy y).trans (scalingActionEndpoint_eq_vector 1)⟩

/-- Let `pr : W → ℙ¹` be the projection of the master space. Some equivariant class of degree two
on `ℙ¹` has a pullback to `W` which restricts to zero on the fixed component at infinity and to
the equivariant parameter on the two other fixed components. -/
@[blueprint "master_infinity_weight_class"]
theorem exists_master_infinity_weight_class (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    letI : ModObj (Grp.X T) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul Pline
    ∃ (hpr : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
        Point.continuousMap (masterBlowupBlowdown X I ≫ snd X Pline) (t • w) =
          t • Point.continuousMap (masterBlowupBlowdown X I ≫ snd X Pline) w)
      (u : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Pline) 2),
      masterBorelRestriction (R := ℂ) X I g
          (borelCohomologyRingPullback (R := ℂ)
            (Point.continuousMap (masterBlowupBlowdown X I ≫ snd X Pline)) hpr
            (DirectSum.lof ℂ ℕ _ 2 u)) =
        (0, borelLambda _ ℂ, borelLambda _ ℂ) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  letI : ModObj (Grp.X T) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Pline
  have hpr : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap (masterBlowupBlowdown X I ≫ snd X Pline) (t • w) =
        t • Point.continuousMap (masterBlowupBlowdown X I ≫ snd X Pline) w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        masterBlowupBlowdown X I ≫ snd X Pline =
      lift (ClosedPointAction.pointsEquiv.symm t)
        (w ≫ masterBlowupBlowdown X I ≫ snd X Pline) ≫ lineAction.smul
    have he : g.action.smul ≫ masterBlowupBlowdown X I =
        ((T).X ◁ masterBlowupBlowdown X I) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ snd X Pline = ((T).X ◁ snd X Pline) ≫ lineAction.smul := by
      change projectiveLineScalingProductMorphism X lineAction ≫ snd X Pline = _
      rw [projectiveLineScalingProductMorphism_def, lift_snd]
      refine congrArg (· ≫ lineAction.smul) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ masterBlowupBlowdown X I) ≫ snd X Pline := by
        simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, lift_whiskerLeft_assoc]
  obtain ⟨u, h0, h1⟩ := exists_projectiveLine_borel_weight_class
  refine ⟨hpr, u, ?_⟩
  -- a slice followed by the second projection is constant
  have hslice : ∀ {Y : Over S} (y : ComplexPoint Y) (f : Y ⟶ X)
      (e : 𝟙_ (Over S) ⟶ Pline), y ≫ (f ≫ lift (𝟙 X) (toUnit X ≫ e)) ≫ snd X Pline = e := by
    intro Y y f e
    rw [Category.assoc, lift_snd, ← Category.assoc, ← Category.assoc,
      toUnit_unique ((y ≫ f) ≫ toUnit X) (𝟙 _), Category.id_comp]
  have hlam : ∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F],
      DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
        (borelLambda F ℂ 2) = borelLambda F ℂ := by
    intro F _ _ _
    obtain ⟨x, hx⟩ := borelLambda_pow_eq_of F 1
    rw [pow_one] at hx
    have hx' : borelLambda F ℂ =
        DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2 x := hx
    rw [hx', DirectSum.lof_eq_of, DirectSum.of_eq_same]
  have key : ∀ {Y : Over S} (j : Y ⟶ W[X,I]) [MulAction ℂˣ (ComplexPoint Y)]
      [ContinuousSMul ℂˣ (ComplexPoint Y)]
      (hj : ∀ (t : ℂˣ) (y : ComplexPoint Y),
        Point.continuousMap j (t • y) = t • Point.continuousMap j y),
      borelCohomologyRingPullback (R := ℂ) (Point.continuousMap j) hj
        (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap (masterBlowupBlowdown X I ≫ snd X Pline)) hpr
          (DirectSum.lof ℂ ℕ _ 2 u)) =
      DirectSum.lof ℂ ℕ _ 2 ((borelRestriction (ModuleCat.of ℂ ℂ)
        ((Point.continuousMap (masterBlowupBlowdown X I ≫ snd X Pline)).comp
          (Point.continuousMap j)) (fun t y =>
            (congrArg _ (hj t y)).trans (hpr t _)) 2).hom u) := by
    intro Y j _ _ hj
    exact (borelCohomologyRingPullback_comp _ hpr _ hj _ _).symm.trans
      (borelCohomologyRingPullback_apply_of _ _ 2 u)
  refine (masterBorelRestriction_apply (R := ℂ) X I g _).trans ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine (key g.infinityComponent _).trans ?_
    rw [h1 (ComplexPoint X) _ _ fun x => ?_, map_zero]
    change (x ≫ g.infinityComponent) ≫ masterBlowupBlowdown X I ≫ snd X Pline = _
    have h := hslice x (𝟙 X) (scalingActionEndpoint (B := S) (1 : Fin 2))
    rw [Category.id_comp] at h
    rw [Category.assoc, ← Category.assoc g.infinityComponent, g.infinity_over]
    exact h
  · refine (key g.centerComponent _).trans ?_
    rw [h0 (ComplexPoint Z[X,I]) _ _ fun x => ?_, hlam]
    change (x ≫ g.centerComponent) ≫ masterBlowupBlowdown X I ≫ snd X Pline = _
    have hc : g.centerComponent ≫ masterBlowupBlowdown X I =
        (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫
          lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) :=
      Over.OverMorphism.ext g.center_over
    rw [Category.assoc, ← Category.assoc g.centerComponent, hc]
    exact hslice x _ _
  · refine (key g.special _).trans ?_
    rw [h0 (ComplexPoint Bl[X,I]) _ _ fun x => ?_, hlam]
    change (x ≫ g.special) ≫ masterBlowupBlowdown X I ≫ snd X Pline = _
    rw [Category.assoc, ← Category.assoc g.special, g.special_over]
    exact hslice x _ _

end HodgeAtoms

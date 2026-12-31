module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_pullback_id
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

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

/-- Clause 1 of the Borel blowup coordinates: restriction at infinity to `X` is
surjective, with right inverse pullback along the projection `W → X`. -/
theorem masterBorelBlowupCoordinatesOntoX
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
    let ρ := masterBorelRestriction (R := ℂ) X I g
    Function.Surjective (fun f => (ρ f).1) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  have hφ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
        t • Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
      Point.map (masterBlowupBlowdown X I ≫ fst X Pline) w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        masterBlowupBlowdown X I ≫ fst X Pline =
      w ≫ masterBlowupBlowdown X I ≫ fst X Pline
    have he : g.action.smul ≫ masterBlowupBlowdown X I =
        ((Grp.X T) ◁ masterBlowupBlowdown X I) ≫ a.smul :=
      g.blowdown_equivariant.smul_hom
    have ha : a.smul ≫ fst X Pline = snd (Grp.X T) (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ masterBlowupBlowdown X I) ≫ fst X Pline := by
        simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hX : ∀ (t : ℂˣ) (x : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  dsimp only
  intro a
  refine ⟨borelCohomologyRingPullback (R := ℂ)
    (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hφ a, ?_⟩
  have hcomp : ∀ (t : ℂˣ) (x : ComplexPoint X),
      ((Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)).comp
        (Point.continuousMap g.infinityComponent)) (t • x) =
        t • ((Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)).comp
          (Point.continuousMap g.infinityComponent)) x := by
    intro t x
    change Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
        (Point.continuousMap g.infinityComponent (t • x)) =
      t • Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
        (Point.continuousMap g.infinityComponent x)
    rw [hX, hφ]
  have hmapid : (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)).comp
        (Point.continuousMap g.infinityComponent) =
      ContinuousMap.id (ComplexPoint X) := by
    have hcompφ : g.infinityComponent ≫ (masterBlowupBlowdown X I ≫ fst X Pline) = 𝟙 X := by
      rw [← Category.assoc, g.infinity_over]
      exact lift_fst _ _
    apply ContinuousMap.ext
    intro x
    change Point.map (masterBlowupBlowdown X I ≫ fst X Pline)
        (Point.map g.infinityComponent x) = x
    rw [← Point.map_comp_apply, hcompφ]
    simp
  have hid : ∀ (t : ℂˣ) (y : ComplexPoint X),
      (ContinuousMap.id (ComplexPoint X)) (t • y) =
        t • (ContinuousMap.id (ComplexPoint X)) y := fun t y => rfl
  have hρ := congrArg Prod.fst (masterBorelRestriction_apply X I g
    (borelCohomologyRingPullback (R := ℂ)
      (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hφ a))
  dsimp only
  rw [hρ, ← borelCohomologyRingPullback_comp _ hφ _ hX hcomp]
  exact borelCohomologyRingPullback_eq_id_apply _ _ hid hmapid a

end HodgeAtoms

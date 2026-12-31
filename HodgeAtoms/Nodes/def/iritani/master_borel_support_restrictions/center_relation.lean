module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_clause
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ambient_purity
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_hyperplane
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.exceptional_equivariance
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.exceptional_atlas
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ambient_relation
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.point_continuous_map_comp
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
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

local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (I).blowUpπ ≫ (X).hom)

/-- The coefficients of the centre restriction of the supported unit satisfy
the ordinary projective bundle relation on the exceptional divisor. -/
theorem masterBorelSupportGysin_center_relation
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
    let U := (masterBorelRestriction (R := ℂ) X I g
      ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2
        (1 : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ))).2.1
    ∀ (u : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ),
      U = ∑ i : Fin (r + 1),
        ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl) (u i) *
          (-borelLambda (ComplexPoint Z[X,I]) ℂ) ^ (r - i.val) →
      (∑ i : Fin (r + 1),
        ordinaryCohomologyPullback ℂ (Point.continuousMap (masterExceptionalProj X I)) (u i) *
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint
            (Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)))).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (masterExceptionalHyperplaneClass X I g)) ^ (r - i.val) = 0) := by
  intro W Xt Z U u hu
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
  let C := masterBlowupCentre X I
  let E := D[X ⊗ Pline,C]
  let D := D[X,I]
  let i := masterBlowupExceptionalι X I
  let k : D ⟶ Xt := Over.homMk I.exceptionalDivisor.subschemeι rfl
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint E) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint E) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul E
  letI : ModObj (Grp.X T) (Z[Bl[X ⊗ Pline, C], C.exceptionalDivisor]) := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T)
      (ComplexPoint (Z[Bl[X ⊗ Pline, C], C.exceptionalDivisor])) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Z[Bl[X ⊗ Pline, C], C.exceptionalDivisor])) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint
      (Z[Bl[X ⊗ Pline, C], C.exceptionalDivisor])) :=
    complexPoint_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint D) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint D))
  letI := trivialTorusAction_continuousSMul (ComplexPoint D)
  obtain ⟨hi, e, s, j, hsi, hji, hsf, hjf, hf, hs, hj⟩ :=
    masterExceptionalDiagram_equivariant X I g
  let f := masterExceptionalProj (X ⊗ Pline) C ≫ e.hom
  obtain ⟨m, V, ho, hc, ht⟩ := masterExceptionalAtlas X I r hr hcodim e
  obtain ⟨hq, hp⟩ := masterExceptionalHyperplane_restriction X I r hr hcodim g
  obtain ⟨⟨c, hgen⟩, ⟨a, htop⟩⟩ := masterBorelSupportGysin_ambient_purity X I r hr hcodim g
  let q : OrdinaryCohomologyRing (ComplexPoint Xt) ℂ :=
    DirectSum.of _ 2 (masterExceptionalDivisorClass X I g)
  have hb : ∀ (t : ℂˣ) (x : ComplexPoint Xt), Point.continuousMap g.special (t • x) =
      t • Point.continuousMap g.special x :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl) (iF := g.special) (by simp)
  have hz : ∀ (t : ℂˣ) (x : ComplexPoint Z), Point.continuousMap g.centerComponent (t • x) =
      t • Point.continuousMap g.centerComponent x :=
    masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
  have eqs : (Point.continuousMap f).comp (Point.continuousMap s) =
      ContinuousMap.id (ComplexPoint Z) := by
    rw [← Point_continuousMap_comp, hsf]
    apply ContinuousMap.ext
    exact fun x => Category.comp_id x
  have eqj : (Point.continuousMap f).comp (Point.continuousMap j) =
      Point.continuousMap (masterExceptionalProj X I) := by
    rw [← Point_continuousMap_comp, hjf]
  have eqc : (Point.continuousMap i).comp (Point.continuousMap s) =
      Point.continuousMap g.centerComponent := by
    rw [← Point_continuousMap_comp, hsi]
  have eqb : (Point.continuousMap i).comp (Point.continuousMap j) =
      (Point.continuousMap g.special).comp (Point.continuousMap k) := by
    rw [← Point_continuousMap_comp, ← Point_continuousMap_comp, hji]
  refine borel_projective_ambient_relation (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (Point.continuousMap f) hf (Point.continuousMap j) hj (Point.continuousMap s) hs
    (Point.continuousMap i) hi (Point.continuousMap k) (fun _ _ => rfl)
    (Point.continuousMap g.special) hb (Point.continuousMap g.centerComponent) hz
    (Point.continuousMap (masterExceptionalProj X I)) eqs eqj eqc eqb r hr c a q
    (masterExceptionalHyperplaneClass X I g) u hp ?_ ?_ ?_ ?_ ?_ m V ho hc ht
  · dsimp only [q]
    rw [masterBorelSupportGysin_ordinaryCohomologyPullback_of, hq, map_neg]
  · have h := (masterBorelSupportGysin_fst_restriction_eq_zero X I r hr hcodim g 1).2
    rw [masterBorelRestriction_apply, hgen] at h
    exact h
  · have h := masterBorelSupportGysin_fst_restriction_eq_lambda_sub_mul X I r hr hcodim g 1
    rw [masterBorelRestriction_apply, hgen, mul_one] at h
    exact h
  · dsimp only [U] at hu
    rw [masterBorelRestriction_apply, htop] at hu
    exact hu
  · have h := masterBorelSupportGysin_snd_snd_restriction_eq_zero X I r hr hcodim g 1
    rw [masterBorelRestriction_apply, htop] at h
    exact h

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_cycle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

public section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)

/-- The evaluation pairing on a proper pushforward from a projective scheme
can be calculated on that scheme with the pulled-back insertion. -/
theorem bigJFixed_generator_push (Z P : Over S)
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [LocallyOfFiniteType (Z.left ↘ S)]
    [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left] [IsProjective P.hom]
    [LocallyOfFiniteType (P.left ↘ S)]
    (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (hZ : IsSeparatedDMFiniteType Rep(Z)) (hP : IsSeparatedDMFiniteType Rep(P))
    (u : StackOver.Hom Rep(Z) M) (hu : IsProperMorphismDMStacks hZ hM u)
    (ev : StackOver.Hom M Rep(P)) (hev : IsProperMorphismDMStacks hM hP ev)
    (c : Z ⟶ P)
    (he : ∀ (U : Scheme.{0}) (x : Rep(Z).X.toSchPseudofunctor.obj ⟨op U⟩),
      ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj x =
        (ev.left.app ⟨op U⟩).toFunctor.obj ((u.left.app ⟨op U⟩).toFunctor.obj x))
    (t : ℕ) (a : rationalChowGroup Rep(Z).X (t : ℤ))
    (w : OrdinaryCohomologyRing (ComplexPoint P) ℂ) :
    let cZ := (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ
    let cP := (exists_addEquiv_chowGroup_schemeStack ℂ P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) (2*t) (w (2*t))
      (projectiveCycleClass P (t : ℤ) (cP
        (chowProperPushforward ℂ t hM hP ev hev (chowProperPushforward ℂ t hZ hM u hu a)))) =
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Z)) (2*t)
      ((ordinaryCohomologyPullback ℂ (complexAnalytification.map c).hom w) (2*t))
      (projectiveCycleClass Z (t : ℤ) (cZ a)) := by
  intro cZ cP
  have hp := dmStackProperComposition hZ hM hP u ev hu hev
  have hmap := homologyMap_evaluationCycle_of_map Z P c Rep(Z) hZ hZ hP
    (𝟙 Rep(Z).toOver) (dmStackProperIdentity _ hZ) _ hp he t a
  have hpush := LinearMap.congr_fun (chowProperPushforward_comp ℂ (t : ℤ)
    hZ hM hP u ev hu hev).2 a
  have hn := mixedKroneckerPairing_naturality ℂ (complexAnalytification.map c)
    (2*t) (w (2*t)) (projectiveCycleClass Z (t : ℤ) (cZ a))
  have hc := congrArg (fun v => mixedKroneckerPairing ℂ (complexAnalytification.obj Z) (2*t) v
    (projectiveCycleClass Z (t : ℤ) (cZ a)))
    (ordinaryCohomologyPullback_apply ℂ (complexAnalytification.map c) w (2*t))
  refine Eq.trans ?_ (hc.trans hn).symm
  apply congrArg (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) (2*t) (w (2*t)))
  have hid := LinearMap.congr_fun (chowProperPushforward_id ℂ (t : ℤ) hZ).2 a
  let clZ := fun y => projectiveCycleClass Z (t : ℤ) (cZ y)
  let clP := fun y => projectiveCycleClass P (t : ℤ) (cP y)
  exact (congrArg clP hpush).symm.trans (hmap.symm.trans
    (congrArg (fun y => homologyMap ℚ (2*t) (complexAnalytification.map c) (clZ y)) hid))

end HodgeAtoms

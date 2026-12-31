module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {S₀ : Scheme.{0}}

variable {Y : Over S₀} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S₀),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)
/-- Base change of the polarizing direct image along a morphism of marked families. -/
def polarFrameTransition {x y : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)} (f : x ⟶ y) :
    (Scheme.Modules.pullback f.base.left).obj ((Scheme.Modules.pushforward y.fiber.of.obj.curve.toBase).obj (pol.sheaf y.base y.fiber).obj) ⟶ ((Scheme.Modules.pushforward x.fiber.of.obj.curve.toBase).obj (pol.sheaf x.base x.fiber).obj) :=
  (Scheme.Modules.pushforwardBaseChange (markedMapCurveMap_cartesian f).1.toCommSq).app
      (pol.sheaf y.base y.fiber).obj ≫
    (Scheme.Modules.pushforward x.fiber.of.obj.curve.toBase).map
      (pol.pullbackIso f.base x.fiber y.fiber (markedMapCurveMap f)
        (markedMapCurveMap_cartesian f).1 (markedMapCurveMap_cartesian f).2.1
        (markedMapCurveMap_cartesian f).2.2).hom.hom

/-- The polarizing transition is the composite of base change and transport of the polarization. -/
theorem polarFrameTransition_eq {x y : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)} (f : x ⟶ y) :
    polarFrameTransition pol f =
  (Scheme.Modules.pushforwardBaseChange (markedMapCurveMap_cartesian f).1.toCommSq).app
      (pol.sheaf y.base y.fiber).obj ≫
    (Scheme.Modules.pushforward x.fiber.of.obj.curve.toBase).map
      (pol.pullbackIso f.base x.fiber y.fiber (markedMapCurveMap f)
        (markedMapCurveMap_cartesian f).1 (markedMapCurveMap_cartesian f).2.1
        (markedMapCurveMap_cartesian f).2.2).hom.hom := by rfl

/-- The transition for the identity is the canonical identification. -/
theorem polarFrameTransition_id (x : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)) :
    polarFrameTransition pol (𝟙 x) = (Scheme.Modules.pullbackId x.base.left).hom.app ((Scheme.Modules.pushforward x.fiber.of.obj.curve.toBase).obj (pol.sheaf x.base x.fiber).obj) := by
  unfold polarFrameTransition
  generalize_proofs
  generalize hc : markedMapCurveMap (𝟙 x) = c at *
  rw [markedMapCurveMap_id] at hc
  subst c
  exact polBaseChange_id pol x.base x.fiber _ _ _

/-- Polarizing transitions commute with composition of morphisms of marked families. -/
theorem polarFrameTransition_comp {x y z : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom n)} (f : x ⟶ y) (g : y ⟶ z) :
    (Scheme.Modules.pullback f.base.left).map (polarFrameTransition pol g) ≫
        polarFrameTransition pol f =
      (Scheme.Modules.pullbackComp f.base.left g.base.left).hom.app ((Scheme.Modules.pushforward z.fiber.of.obj.curve.toBase).obj (pol.sheaf z.base z.fiber).obj) ≫
        polarFrameTransition pol (f ≫ g) := by
  apply ((Scheme.Modules.pullbackComp f.base.left g.base.left).app ((Scheme.Modules.pushforward z.fiber.of.obj.curve.toBase).obj (pol.sheaf z.base z.fiber).obj)).inv_comp_eq.mp
  symm
  unfold polarFrameTransition
  generalize_proofs
  generalize hc : markedMapCurveMap (f ≫ g) = c at *
  rw [markedMapCurveMap_comp] at hc
  subst c
  exact polBaseChange_comp pol f.base g.base x.fiber y.fiber z.fiber
    (markedMapCurveMap f) (markedMapCurveMap g) _ _ _ _ _ _ _ _ _

end HodgeAtoms.Stack

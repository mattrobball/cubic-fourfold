module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_contraction_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso

public section
universe u
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Rigidity over the original target holds on every base change of the source. -/
theorem forgettingContraction_pullback_rigid {S T V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n+1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (g : T ⟶ S) :
    let A := (MarkedCurveFamily.ofPointed F.curve).pullback g
    let p := pullback.fst (yoneda.map F.curve.toBase) (yoneda.map g) ≫ yoneda.map r
    ∀ e : A ≅ A, e.hom.1.left.hom ≫ p = p → e = Iso.refl _ := by
  intro A p e he
  let a := (MarkedCurveFamily.ofPointedPullbackIso g F.curve).symm
  let c := pullback.map F.curve.toBase g G.curve.toBase g r (𝟙 T) (𝟙 S)
    (by simpa using hr.symm) (by simp)
  have h : a.hom.1.left.hom ≫ yoneda.map c ≫ yoneda.map (pullback.fst G.curve.toBase g) = p := by
    change (PreservesPullback.iso yoneda F.curve.toBase g).inv ≫ _ = _
    have hc : c ≫ pullback.fst G.curve.toBase g = pullback.fst F.curve.toBase g ≫ r :=
      pullback.lift_fst _ _ _
    erw [← yoneda.map_comp, hc, yoneda.map_comp, ← Category.assoc,
      PreservesPullback.iso_inv_fst]
  refine forgettingContraction_rigid (isForgottenMarkFiberContraction_pullback hfib g)
    (GenusZero.of_isPullback (IsPullback.of_hasPullback F.curve.toBase g) hF)
    (GenusZero.of_isPullback (IsPullback.of_hasPullback G.curve.toBase g) hG) a
    ((IsPullback.of_hasPullback G.curve.toBase g).map yoneda) e ?_
  erw [h]
  exact he

end HodgeAtoms.Stack

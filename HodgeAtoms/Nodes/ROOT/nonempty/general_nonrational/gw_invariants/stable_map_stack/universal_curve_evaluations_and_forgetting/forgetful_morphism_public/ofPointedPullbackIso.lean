module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack




set_option backward.isDefEq.respectTransparency false in
/-- Yoneda identifies representable base change with base change of the functor of points. -/
def MarkedCurveFamily.ofPointedPullbackIso {T T' : Scheme.{u}} {n : ℕ}
    (a : T' ⟶ T) (F : PointedPrestableFamily T n) :
    MarkedCurveFamily.ofPointed (F.pullback a) ≅ (MarkedCurveFamily.ofPointed F).pullback a := by
  let e := PreservesPullback.iso yoneda F.toBase a
  have hBase : e.hom ≫ pullback.snd (yoneda.map F.toBase) (yoneda.map a) =
      yoneda.map (pullback.snd F.toBase a) := PreservesPullback.iso_hom_snd _ _ _
  have hMark (i : Fin n) :
      yoneda.map ((F.pullback a).marking i) ≫ e.hom =
        (((MarkedCurveFamily.ofPointed F).pullback a).marking i).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, PreservesPullback.iso_hom_fst, ← yoneda.map_comp,
        PointedPrestableFamily.pullback_marking_fst, yoneda.map_comp]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, hBase, ← yoneda.map_comp,
        PointedPrestableFamily.pullback_marking_snd, yoneda.map_id]
      exact (pullback.lift_snd _ _ _).symm
  refine {
    hom := MarkedCurveFamily.homMk e.hom hBase hMark
    inv := MarkedCurveFamily.homMk e.inv ?_ ?_
    hom_inv_id := MarkedCurveFamily.hom_ext e.hom_inv_id
    inv_hom_id := MarkedCurveFamily.hom_ext e.inv_hom_id }
  · exact (Iso.inv_comp_eq e).2 hBase.symm
  · intro i
    exact (Iso.comp_inv_eq e).2 (hMark i).symm





end HodgeAtoms.Stack

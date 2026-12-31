module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_family
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.def.stack_layer.representation_projection
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.base_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property.cancel_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_open_aux

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

/-- The structure map of the test point is determined by its values on the curve. -/
theorem sliceExtension_g_of_curveSpaceRep
    {S T : Scheme.{0}} {n : ℕ} {C : SchPseudofunctor.{0}}
    {B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (q : C ⟶ sliceExtension B) (h : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension B)
    (R : SpaceRep q h) (D : MarkedCurveFamily T n)
    (e : R.space ≅ D.space.left.obj) (he : e.hom ≫ D.space.hom.hom = R.toBase)
    (v : T ⟶ S)
    (hv : ∀ (W : Scheme.{0}) (x : CategoricalPullback (q.app ⟨op W⟩).toFunctor
        (h.app ⟨op W⟩).toFunctor),
      SliceExtension.g ((q.app ⟨op W⟩).toFunctor.obj x.fst) = x.snd.down.as ≫ v) :
    SliceExtension.g ((h.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) = v := by
  apply MarkedCurveFamily.cancel_toBase D
  apply (cancel_epi e.hom).mp
  have proj (u : T ⟶ S) :
      e.hom ≫ D.space.hom.hom ≫ yoneda.map u = R.toBase ≫ yoneda.map u :=
    (Category.assoc e.hom D.space.hom.hom (yoneda.map u)).symm.trans
      (congrArg (fun f => f ≫ yoneda.map u) he)
  refine (proj _).trans (Eq.trans ?_ (proj v).symm)
  apply presheaf_ext_yoneda
  intro W z
  let x := (R.equiv (op W)).obj (ULift.up (Discrete.mk z))
  exact (sliceExtension_g_schemePoint h x.snd.down.as).symm.trans
    ((SliceExtension.g_eq_of_hom x.iso.inv).trans (hv W x))

end HodgeAtoms.Stack

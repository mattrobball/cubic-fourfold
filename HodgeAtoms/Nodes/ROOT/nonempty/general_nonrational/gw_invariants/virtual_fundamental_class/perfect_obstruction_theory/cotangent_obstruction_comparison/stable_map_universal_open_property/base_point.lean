module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import Mathlib.CategoryTheory.Category.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- For a map from a scheme point into the slice extension, the map to the base of the value at
`a : W ⟶ T` is `a` composed with the map at `id_T`. -/
theorem sliceExtension_g_schemePoint {S W T : Scheme.{0}} {B₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (h' : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension B₀) (a : W ⟶ T) :
    SliceExtension.g ((h'.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk a))) =
      a ≫ SliceExtension.g ((h'.app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T)))) := by
  let x : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩ :=
    show ULift.{1} (Discrete (W ⟶ T)) from ⟨⟨a⟩⟩
  let x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
    show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
  have e : x ⟶ ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ :=
    homOfEq (yoneda.obj T) (Category.comp_id a).symm
  refine (SliceExtension.g_eq_of_hom ((h'.app ⟨op W⟩).toFunctor.map e)).trans ?_
  refine (SliceExtension.g_eq_of_hom
    ((Cat.Hom.toNatIso (h'.naturality a.op.toLoc)).hom.app x₀)).trans ?_
  exact (sliceExtension_g_map a ((h'.app ⟨op T⟩).toFunctor.obj x₀)).symm

end HodgeAtoms.Stack

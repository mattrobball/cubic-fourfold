module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

/-- A slice map whose extension to all schemes is a fibrewise equivalence is an equivalence over
every scheme of the slice. -/
theorem app_isEquivalence_of_ofSliceMap {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (h : (StackOver.ofSliceMap hFG hHG hFS hHS α).left.IsFiberwiseEquiv)
    (U : Over S) : (α.app ⟨op U⟩).toFunctor.IsEquivalence := by
  let T := U.left
  let g : T ⟶ S := U.hom
  let M := sliceMapFib α T
  have hM : M.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp h T
  let P := (α.app ⟨op (Over.mk g)⟩).toFunctor
  let I := inclFibre (F := F) T g
  let J := inclFibre (F := H) T g
  have e : I ⋙ M = P ⋙ J := sliceMap_inclFibre_eq α T g
  have h1 : (P ⋙ J).Faithful := by
    rw [← e]
    infer_instance
  have h2 : (P ⋙ J).Full := by
    rw [← e]
    infer_instance
  have h3 : P.Faithful := Functor.Faithful.of_comp P J
  have h4 : P.Full := Functor.Full.of_comp_faithful P J
  have key : ∀ (y : H.obj ⟨op (Over.mk g)⟩) (g' : T ⟶ S) (η : F.obj ⟨op (Over.mk g')⟩),
      Nonempty ((inclFibre (F := H) T g').obj ((α.app ⟨op (Over.mk g')⟩).toFunctor.obj η) ≅
        J.obj y) → ∃ ξ, Nonempty (P.obj ξ ≅ y) := by
    rintro y g' η ⟨t⟩
    obtain rfl := eq_of_inclFibre_iso t
    exact ⟨η, ⟨J.preimageIso t⟩⟩
  have h5 : P.EssSurj := ⟨fun y => by
    let x := M.objPreimage (J.obj y)
    let η : F.obj ⟨op (Over.mk (SliceExtension.g x))⟩ :=
      (SliceExtension.base_eq x).symm ▸ x.1.fiber
    have hx : (inclFibre (F := F) T (SliceExtension.g x)).obj η = x := SliceExtension.mk_eta x
    have hη := Functor.congr_obj (sliceMap_inclFibre_eq α T (SliceExtension.g x)) η
    refine key y (SliceExtension.g x) η ⟨eqToIso (hη.symm.trans (congrArg M.obj hx)) ≪≫
      M.objObjPreimageIso (J.obj y)⟩⟩
  change P.IsEquivalence
  exact ⟨h3, h4, h5⟩

end HodgeAtoms.Stack

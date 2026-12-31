module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.fibre_iso

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Reduce a property of objects in a fibre product of extensions
to the summand over one fixed structure map. -/
theorem twoFiberProduct_slice_ext {B : Scheme.{0}}
    {F G H : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {M : SchPseudofunctor.{0}} (Φ : M ⟶ sliceExtension F) (p : F ⟶ G) (q : H ⟶ G)
    (T : Scheme.{0})
    (P : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p)
      (sliceExtensionMap q)).obj ⟨op T⟩ → Prop)
    (h : ∀ (g : T ⟶ B) (ξ : F.obj ⟨op (Over.mk g)⟩) (m : M.obj ⟨op T⟩)
      (e : (Φ.app ⟨op T⟩).toFunctor.obj m ≅ (inclFibre T g).obj ξ)
      (c : H.obj ⟨op (Over.mk g)⟩)
      (α : (p.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅ (q.app ⟨op (Over.mk g)⟩).toFunctor.obj c),
      P ⟨m, (inclFibre T g).obj c,
        ((sliceExtensionMap p).app ⟨op T⟩).toFunctor.mapIso e ≪≫
        eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq p T g) ξ) ≪≫
        (inclFibre T g).mapIso α ≪≫
        eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq q T g) c).symm⟩) :
    ∀ x, P x := by
  rintro ⟨m, c', i⟩
  obtain ⟨g, c, rfl⟩ := exists_inclFibre_obj_eq (F := H) c'
  obtain ⟨g', ξ, hξ⟩ := exists_inclFibre_obj_eq (F := F) ((Φ.app ⟨op T⟩).toFunctor.obj m)
  let e := eqToIso hξ.symm
  let l := ((sliceExtensionMap p).app ⟨op T⟩).toFunctor.mapIso e ≪≫
    eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq p T g') ξ)
  let r := eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq q T g) c)
  have hg : g' = g := eq_of_inclFibre_iso (F := G) (l.symm ≪≫ i ≪≫ r)
  subst g'
  let a := (inclFibre (F := G) T g).preimageIso (l.symm ≪≫ i ≪≫ r)
  have ha : (inclFibre (F := G) T g).mapIso a = l.symm ≪≫ i ≪≫ r := by
    apply Iso.ext
    exact (inclFibre (F := G) T g).map_preimage _
  have h' := h g ξ m e c a
  rw [ha] at h'
  have hc : l ≪≫ (l.symm ≪≫ i ≪≫ r) ≪≫ r.symm = i := by simp
  rw [← Iso.trans_assoc] at h'
  change P ⟨m, (inclFibre T g).obj c, l ≪≫ (l.symm ≪≫ i ≪≫ r) ≪≫ r.symm⟩ at h'
  rwa [hc] at h'

end HodgeAtoms.Stack

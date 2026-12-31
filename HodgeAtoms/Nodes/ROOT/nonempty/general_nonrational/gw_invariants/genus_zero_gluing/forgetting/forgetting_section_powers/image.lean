module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.markedCotangent_base_square
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.fibre_iso
public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
/-- Membership in the image of a coherently presented section can be
tested in the single fibre given by the projected object's structure map. -/
theorem slicePresentation_essImage
    {S : Scheme.{0}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {X Y D : SchPseudofunctor.{0}}
    (hX : X = sliceExtension F) (hY : Y = sliceExtension G)
    (s : F ⟶ G) (A : X ⟶ Y) (π : D ⟶ Y) (δ : D ⟶ sliceExtension G)
    (hp : HEq δ π) (hc : IsCoherentSliceComparison hX hY s A)
    (T : Scheme.{0}) (g : T ⟶ S) (η : G.obj ⟨op (Over.mk g)⟩)
    (a b : D.obj ⟨op T⟩) (e : a ≅ b)
    (p : (δ.app ⟨op T⟩).toFunctor.obj a ≅ (inclFibre (F := G) T g).obj η) :
    (A.app ⟨op T⟩).toFunctor.essImage ((π.app ⟨op T⟩).toFunctor.obj b) ↔
      (s.app ⟨op (Over.mk g)⟩).toFunctor.essImage η := by
  subst X Y
  cases hp
  obtain ⟨c,-⟩ := hc
  let l := (δ.app ⟨op T⟩).toFunctor.mapIso e.symm ≪≫ p
  constructor
  · rintro ⟨x,⟨u⟩⟩
    obtain ⟨h,ξ,hx⟩ := exists_inclFibre_obj_eq (F := F) (V := T) x
    have hx' : (inclFibre (F := F) T h).obj ξ = x := hx
    subst x
    let v : (inclFibre (F := G) T h).obj ((s.app ⟨op (Over.mk h)⟩).toFunctor.obj ξ) ≅
        (inclFibre (F := G) T g).obj η := ((c T h).app ξ).symm ≪≫ u ≪≫ l
    have hh : h = g := eq_of_inclFibre_iso v
    subst h
    have : (inclFibre (F := G) T g).Full := inclFibre_full T g
    have : (inclFibre (F := G) T g).Faithful := inclFibre_faithful T g
    exact ⟨ξ,⟨(Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := G) T g)).preimageIso v⟩⟩
  · rintro ⟨ξ,⟨v⟩⟩
    exact ⟨(inclFibre (F := F) T g).obj ξ,
      ⟨(c T g).app ξ ≪≫ (inclFibre (F := G) T g).mapIso v ≪≫ l.symm⟩⟩

end HodgeAtoms.Stack

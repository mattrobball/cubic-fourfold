module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_connected_neighbourhood
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import TauCeti.AlgebraicGeometry.Stack.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- After lifting a family to the relative stack, refine its base to
a connected test admitting both a complex point and a principal coordinate. -/
theorem verticalPrincipalRefinement {B U : Over S}
    (π : U ⟶ B) [Surjective π.left] [Flat π.left] [LocallyOfFinitePresentation π.left]
    {F : LocallyDiscrete (Over B.left)ᵒᵖ ⥤ᵖ Cat.{0,1}} {G : SchPseudofunctor.{0}}
    (a : sliceExtension F ⟶ G)
    {A : Scheme.{0}} (s : A ⟶ S) [LocallyOfFiniteType s]
    (z : (sliceExtension F).obj ⟨op A⟩) (hs : SliceExtension.g z ≫ B.hom = s)
    (x : G.obj ⟨op A⟩) (e : (a.app ⟨op A⟩).toFunctor.obj z ≅ x) (t : A) :
    ∃ (V : Scheme.{0}) (f : V ⟶ A) (v : V)
      (w : (sliceExtension F).obj ⟨op V⟩)
      (u : (Over.map B.hom).obj w.val.base ⟶ U),
      f v = t ∧ Flat f ∧ LocallyOfFinitePresentation f ∧ ConnectedSpace V ∧
      w.val.base.hom = u.left ≫ π.left ∧
      Nonempty (ComplexPoint ((Over.map B.hom).obj w.val.base)) ∧
      Nonempty ((a.app ⟨op V⟩).toFunctor.obj w ≅ (G.map f.op.toLoc).toFunctor.obj x) := by
  obtain ⟨V,f,v,r,hv,fl,fp,hr,hV,⟨p⟩⟩ := connectedPrincipalNeighbourhood s (SliceExtension.g z) π.left t
  let w := ((sliceExtension F).map f.op.toLoc).toFunctor.obj z
  have hw : w.val.base.hom = (eqToHom w.property ≫ r) ≫ π.left := by
    rw [← eqToHom_comp_sliceExtension_g w,Category.assoc,← hr]
    exact congrArg (eqToHom w.property ≫ ·) (sliceExtension_g_map f z)
  let u : (Over.map B.hom).obj w.val.base ⟶ U := Over.homMk (eqToHom w.property ≫ r) (by
    change _ = w.val.base.hom ≫ B.hom
    rw [hw,Category.assoc _ π.left,π.w])
  refine ⟨V,f,v,w,u,hv,fl,fp,hV,hw,?_,⟨a.naturalityObjIso f.op.toLoc z ≪≫
    (G.map f.op.toLoc).toFunctor.mapIso e⟩⟩
  have h : (Over.map B.hom).obj w.val.base = Over.mk (f ≫ s) := by
    rw [SliceExtension.base_eq w,show SliceExtension.g w = _ from sliceExtension_g_map f z,← hs,
      ← Category.assoc]
    rfl
  exact ⟨h.symm ▸ p⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre

public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Natural opens on slice objects descend along a presentation of the
slice extension by a fibrewise equivalence. -/
theorem natural_opens_of_slice {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1,1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1,0,1,1} F i)
    (e : sliceExtension F ⟶ G)
    (he : ∀ T : Scheme.{0}, (e.app ⟨op T⟩).toFunctor.IsEquivalence)
    (U : ∀ T : Over S, F.obj ⟨op T⟩ → T.left.Opens)
    (inv : ∀ T x y, (x ≅ y) → U T x = U T y)
    (nat : ∀ {T V : Over S} (g : V ⟶ T) x,
      U V ((F.map g.op.toLoc).toFunctor.obj x) = g.left ⁻¹ᵁ U T x) :
    let J := i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft e
    ∃ O : ∀ T : Scheme.{0}, G.obj ⟨op T⟩ → T.Opens,
      (∀ T x y, (x ≅ y) → O T x = O T y) ∧
      (∀ (T V : Scheme.{0}) (g : V ⟶ T) x,
        O V ((G.map g.op.toLoc).toFunctor.obj x) = g ⁻¹ᵁ O T x) ∧
      ∀ (T : Scheme.{0}) (c : T ⟶ S) x,
        O T ((J.app ⟨op (Over.mk c)⟩).toFunctor.obj x) = U (Over.mk c) x := by
  intro J
  have cover (T : Scheme.{0}) (z : G.obj ⟨op T⟩) :
      ∃ (c : T ⟶ S) (x : F.obj ⟨op (Over.mk c)⟩),
        Nonempty ((J.app ⟨op (Over.mk c)⟩).toFunctor.obj x ≅ z) := by
    have := he T
    let E := (e.app ⟨op T⟩).toFunctor
    obtain ⟨c,x,⟨a⟩⟩ := exists_sliceLift_of_isSliceInclusion hi (E.objPreimage z)
    exact ⟨c,x,⟨E.mapIso a ≪≫ E.objObjPreimageIso z⟩⟩
  have agree (T : Scheme.{0}) (c d : T ⟶ S) (x : F.obj ⟨op (Over.mk c)⟩)
      (y : F.obj ⟨op (Over.mk d)⟩)
      (a : (J.app ⟨op (Over.mk c)⟩).toFunctor.obj x ≅
        (J.app ⟨op (Over.mk d)⟩).toFunctor.obj y) :
      U (Over.mk c) x = U (Over.mk d) y := by
    have := he T
    have b : (i.app ⟨op (Over.mk c)⟩).toFunctor.obj x ≅
        (i.app ⟨op (Over.mk d)⟩).toFunctor.obj y :=
      (Functor.FullyFaithful.ofFullyFaithful (e.app ⟨op T⟩).toFunctor).preimageIso a
    rw [hi.1 (Over.mk c),hi.1 (Over.mk d)] at b
    have h : c = d := SliceExtension.g_eq_of_hom b.hom
    subst d
    exact inv _ _ _ ((Functor.FullyFaithful.ofFullyFaithful
      (inclFibre (F := F) T c)).preimageIso b)
  choose c x hx using cover
  let O := fun T z => U (Over.mk (c T z)) (x T z)
  have spec (T : Scheme.{0}) (z : G.obj ⟨op T⟩) (d : T ⟶ S)
      (y : F.obj ⟨op (Over.mk d)⟩)
      (a : (J.app ⟨op (Over.mk d)⟩).toFunctor.obj y ≅ z) :
      O T z = U (Over.mk d) y :=
    agree T _ _ _ _ ((Classical.choice (hx T z)) ≪≫ a.symm)
  refine ⟨O,?_,?_,fun T d y => spec T _ d y (Iso.refl _)⟩
  · intro T z w a
    exact spec T z (c T w) (x T w) (Classical.choice (hx T w) ≪≫ a.symm)
  · intro T V g z
    let k : Over.mk (g ≫ c T z) ⟶ Over.mk (c T z) := Over.homMk g
    apply Eq.trans _ (nat k (x T z))
    apply spec
    exact (Cat.Hom.toNatIso (J.naturality k.op.toLoc)).app (x T z) ≪≫
      (G.map g.op.toLoc).toFunctor.mapIso (Classical.choice (hx T z))

end HodgeAtoms.Stack

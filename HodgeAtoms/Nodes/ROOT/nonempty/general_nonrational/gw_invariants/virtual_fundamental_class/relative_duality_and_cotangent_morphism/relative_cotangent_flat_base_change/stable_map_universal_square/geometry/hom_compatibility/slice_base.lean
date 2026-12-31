module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {M₀ B₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))

/-- The map to `S` of the object of the slice extension given by `u` over `k` is `k`. -/
theorem sliceExtension_g_mk {W : Scheme.{0}} (k : W ⟶ S) (u : M₀.obj ⟨op (Over.mk k)⟩) :
    SliceExtension.g (SliceExtension.mk k u) = k := by
  have h : Over.mk k = Over.mk (SliceExtension.g (SliceExtension.mk k u)) :=
    SliceExtension.base_eq (SliceExtension.mk k u)
  injection h with h2

/-- Every object of the slice extension lifts to the slice. -/
theorem exists_sliceLift (hM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM) {W : Scheme.{0}}
    (y : (sliceExtension M₀).obj ⟨op W⟩) :
    ∃ (k : W ⟶ S) (u : M₀.obj ⟨op (Over.mk k)⟩),
      Nonempty ((iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ y) :=
  ⟨SliceExtension.g y, (SliceExtension.base_eq y).symm ▸ y.1.fiber,
    ⟨eqToIso ((Functor.congr_obj (hM.1 (Over.mk (SliceExtension.g y)))
      ((SliceExtension.base_eq y).symm ▸ y.1.fiber)).trans (SliceExtension.mk_eta y))⟩⟩

/-- The inclusion of the slice is full. -/
theorem sliceInclusion_full (hM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM) {W : Scheme.{0}}
    (k : W ⟶ S) : (iM.app ⟨op (Over.mk k)⟩).toFunctor.Full := by
  have h : (inclFibre (F := M₀) W k).Full := inclFibre_full W k
  have e : (iM.app ⟨op (Over.mk k)⟩).toFunctor = inclFibre W k := hM.1 (Over.mk k)
  exact e.symm ▸ h

/-- The map to `S` of an object of the slice extension is the one of any of its lifts. -/
theorem sliceLift_base (hM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM) {W : Scheme.{0}}
    {y : (sliceExtension M₀).obj ⟨op W⟩} (k : W ⟶ S) (u : M₀.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ y) : SliceExtension.g y = k :=
  (SliceExtension.g_eq_of_hom
    ((eqToIso (Functor.congr_obj (hM.1 (Over.mk k)) u)).symm ≪≫ e).hom).symm.trans
    (sliceExtension_g_mk k u)

/-- The map to `S` of the restriction along `a` is the composite with `a`. -/
theorem sliceExtension_g_map {W T : Scheme.{0}} (a : W ⟶ T)
    (y : (sliceExtension B₀).obj ⟨op T⟩) :
    SliceExtension.g ((((sliceExtension B₀).map a.op.toLoc).toFunctor).obj y) =
      a ≫ SliceExtension.g y := by
  have h1 : (((sliceExtension B₀).map a.op.toLoc).toFunctor).obj y =
      (SliceExtension.pull a).obj (SliceExtension.mk (SliceExtension.g y)
        ((SliceExtension.base_eq y).symm ▸ y.1.fiber)) :=
    congrArg (SliceExtension.pull a).obj (SliceExtension.mk_eta y).symm
  rw [h1]
  exact (SliceExtension.g_eq_of_hom
    (isoP (Over.homMk (U := Over.mk (a ≫ SliceExtension.g y))
      (V := Over.mk (SliceExtension.g y)) a rfl) _).hom).symm.trans
    (sliceExtension_g_mk (a ≫ SliceExtension.g y) _)

/-- Let `z` be an object over `a : W ⟶ T` of the 2-fibre product of the extension `p` of a slice
transformation `p₀` and of `t`. Every lift of its first component lies over the composite of `a`
with the map `T ⟶ S` of `t`. -/
theorem sliceLift_base_of_fibre
    (iB : B₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B₀))
    (hB : IsSliceInclusion.{1, 0, 0, 1} B₀ iB) (p₀ : M₀ ⟶ B₀)
    (p : sliceExtension M₀ ⟶ sliceExtension B₀)
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    {T : Scheme.{0}} (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension B₀)
    (x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) {W : Scheme.{0}} (a : W ⟶ T)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (k : W ⟶ S) (u : M₀.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst) :
    a ≫ SliceExtension.g ((t.app ⟨op T⟩).toFunctor.obj x₀) = k := by
  have s1 : SliceExtension.g ((iB.app ⟨op (Over.mk k)⟩).toFunctor.obj
      ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)) = k :=
    sliceLift_base iB hB k _ (Iso.refl _)
  have s2 : SliceExtension.g ((p.app ⟨op W⟩).toFunctor.obj
        ((iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u)) =
      SliceExtension.g ((iB.app ⟨op (Over.mk k)⟩).toFunctor.obj
        ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)) :=
    SliceExtension.g_eq_of_hom ((ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app u)
  have s3 := SliceExtension.g_eq_of_hom ((p.app ⟨op W⟩).toFunctor.map e.hom)
  have s4 := SliceExtension.g_eq_of_hom z.iso.hom
  have s5 : SliceExtension.g ((t.app ⟨op W⟩).toFunctor.obj z.snd) =
      SliceExtension.g ((((sliceExtension B₀).map a.op.toLoc).toFunctor).obj
        ((t.app ⟨op T⟩).toFunctor.obj x₀)) := by
    rw [← h]
    exact SliceExtension.g_eq_of_hom ((t.naturality a.op.toLoc).hom.toNatTrans.app x₀)
  exact (sliceExtension_g_map a _).symm.trans
    (s5.symm.trans (s4.symm.trans (s3.symm.trans (s2.trans s1))))

variable {F G : SchPseudofunctor.{0}} {f : F ⟶ G} {T : Scheme.{0}}
  {t : (schemeStack T).toSchPseudofunctor ⟶ G}

/-- The second component of the object attached to a point of the representing space over
`V ⟶ T` is that map. -/
theorem spaceRep_test_snd (R : SpaceRep f t) (V : Over T)
    (x : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ Over.mk R.toBase) :
    ((schemeStack T).toSchPseudofunctor.map V.hom.op.toLoc).toFunctor.obj
        (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) =
      ((R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x.left⟩⟩).snd := by
  have hbase : R.toBase.app (op V.left) (yonedaEquiv x.left) = V.hom := by
    have h2 : (x.left ≫ R.toBase).app (op V.left) (𝟙 V.left) =
        (((Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V).hom).app (op V.left) (𝟙 V.left) :=
      congrArg (fun η => η.app (op V.left) (𝟙 V.left)) (Over.w x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
    rw [← yonedaEquiv_apply] at h2
    refine h2.trans ?_
    show (𝟙 V.left) ≫ V.hom = V.hom
    exact Category.id_comp _
  have hidT : (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) = schemePt (𝟙 T) :=
    (schemePt_eq_mk (𝟙 T)).symm
  have h1 : ((schemeStack T).toSchPseudofunctor.map V.hom.op.toLoc).toFunctor.obj
      (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) = schemePt V.hom := by
    rw [hidT]
    exact (schemePt_map V.hom.op (𝟙 T)).trans (congrArg schemePt (Category.comp_id V.hom))
  have hsnd := R.objOf_snd (yonedaEquiv x.left)
  rw [hbase] at hsnd
  exact h1.trans hsnd.symm

/-- The object attached to the restriction of a point is the restriction of the object. -/
theorem spaceRep_test_restrict (R : SpaceRep f t) {V V' : Over T} (φ : V' ⟶ V)
    (x : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V ⟶ Over.mk R.toBase)
    (x' : (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).obj V' ⟶ Over.mk R.toBase)
    (hx : x' = (Over.post (X := T) (yoneda : Scheme.{0} ⥤ _)).map φ ≫ x) :
    Nonempty ((R.equiv (op V'.left)).obj ⟨⟨yonedaEquiv x'.left⟩⟩ ≅
      (TauCeti.Stack.twoFiberProduct.map f t φ.left.op).obj
        ((R.equiv (op V.left)).obj ⟨⟨yonedaEquiv x.left⟩⟩)) := by
  have h : yonedaEquiv x'.left = R.space.map φ.left.op (yonedaEquiv x.left) := by
    subst hx
    change yonedaEquiv (yoneda.map φ.left ≫ x.left) = _
    exact (yonedaEquiv_naturality x.left φ.left).symm
  rw [h]
  exact ⟨(R.naturality φ.left.op).app ⟨⟨yonedaEquiv x.left⟩⟩⟩

end HodgeAtoms.Stack

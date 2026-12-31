module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Over an included base point a point of the absolute fibre product
is represented by a slice point, with the prescribed second leg. -/
theorem forgettingFibreRepresentative
    {S : Scheme.{0}}
    {F G B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (p : F ⟶ B) (q : G ⟶ B)
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    {iB : B ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B)}
    (hf : IsSliceInclusion.{1, 0, 0, 1} F iF)
    (hb : IsSliceInclusion.{1, 0, 0, 1} B iB)
    (P : sliceExtension F ⟶ sliceExtension B) (Q : sliceExtension G ⟶ sliceExtension B)
    (ip : iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft P ≅ p ≫ iB)
    (iq : iG ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft Q ≅ q ≫ iB) :
    ∀ (T : Over S) (y : G.obj ⟨op T⟩),
      let s := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
      let t := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
      ∀ (z : CategoricalPullback (P.app t).toFunctor (Q.app t).toFunctor)
        (r : z.snd ≅ (iG.app s).toFunctor.obj y),
      ∃ (x : F.obj s) (e : (p.app s).toFunctor.obj x ≅ (q.app s).toFunctor.obj y)
        (l : z.fst ≅ (iF.app s).toFunctor.obj x),
        (P.app t).toFunctor.map l.hom ≫ (ip.hom.as.app s).toNatTrans.app x ≫
          (iB.app s).toFunctor.map e.hom =
        z.iso.hom ≫ (Q.app t).toFunctor.map r.hom ≫ (iq.hom.as.app s).toNatTrans.app y := by
  intro T y s t z r
  obtain ⟨k, x, ⟨l⟩⟩ := exists_sliceLift iF hf z.fst
  let a := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip ⟨op (Over.mk k)⟩)).app x
  let b := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iq s)).app y
  let u := a.symm ≪≫ (P.app t).toFunctor.mapIso l ≪≫ z.iso ≪≫ (Q.app t).toFunctor.mapIso r ≪≫ b
  have hk : k = T.hom :=
    (sliceLift_base iB hb k _ u).symm.trans (sliceLift_base iB hb T.hom _ (Iso.refl _))
  subst k
  have ff : (iB.app s).toFunctor.Full := by
    change (iB.app ⟨op T⟩).toFunctor.Full
    rw [hb.choose T]
    exact inferInstanceAs ((inclFibre (F := B) T.left T.hom).Full)
  have fa : (iB.app s).toFunctor.Faithful := by
    change (iB.app ⟨op T⟩).toFunctor.Faithful
    rw [hb.choose T]
    exact inferInstanceAs ((inclFibre (F := B) T.left T.hom).Faithful)
  refine ⟨x, (iB.app s).toFunctor.preimageIso u, l.symm, ?_⟩
  rw [Functor.preimageIso_hom, Functor.map_preimage]
  have ha : a.hom = (ip.hom.as.app s).toNatTrans.app x := by
    simp only [a, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]; rfl
  have hbx27 : b.hom = (iq.hom.as.app s).toNatTrans.app y := by
    simp only [b, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  erw [← ha, ← hbx27]
  change (P.app t).toFunctor.map l.inv ≫ a.hom ≫ a.inv ≫
    (P.app t).toFunctor.map l.hom ≫ z.iso.hom ≫ (Q.app t).toFunctor.map r.hom ≫ b.hom = _
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Transfer the contraction equation from a displayed representative to
an arbitrary object, keeping the prescribed comparison on the base. -/
theorem forgettingProjectionTransfer
    {A C B D : Type 1} [Category.{0} A] [Category.{0} C] [Category.{0} B] [Category.{0} D]
    {P : A ⥤ B} {I : C ⥤ B} {Q : C ⥤ D}
    (R : CategoricalPullback P I ⥤ CategoricalPullback Q Q)
    (π : ∀ z, (R.obj z).fst ⟶ z.snd)
    (hn : ∀ {z z'} (a : z ⟶ z'), (R.map a).fst ≫ π z' = π z ≫ a.snd)
    (z z' : CategoricalPullback P I) (w : CategoricalPullback Q Q)
    (h : R.obj z' ≅ w)
    {u : A} {v v' : C} {b : B} {d : D}
    (l : z.fst ≅ u) (r : z.snd ≅ v) (l' : z'.fst ≅ u) (r' : z'.snd ≅ v)
    (a : P.obj u ≅ b) (i : I.obj v ≅ b)
    (hz : P.map l.hom ≫ a.hom = z.iso.hom ≫ I.map r.hom ≫ i.hom)
    (hz' : P.map l'.hom ≫ a.hom = z'.iso.hom ≫ I.map r'.hom ≫ i.hom)
    (f : w.fst ≅ v) (g : w.snd ≅ v') (j : Q.obj v ⟶ d) (k : Q.obj v' ⟶ d)
    (hw : Q.map f.hom ≫ j = w.iso.hom ≫ Q.map g.hom ≫ k)
    (hh : π z' ≫ r'.hom = h.hom.fst ≫ f.hom) :
    ∃ b : (R.obj z).snd ≅ v',
      Q.map (π z ≫ r.hom) ≫ j = (R.obj z).iso.hom ≫ Q.map b.hom ≫ k := by
  let e : z ≅ z' := CategoricalPullback.mkIso (l ≪≫ l'.symm) (r ≪≫ r'.symm) (by
    apply (cancel_mono (I.map r'.hom ≫ i.hom)).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
    rw [← hz', ← Category.assoc (P.map l'.inv), ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, hz, ← Category.assoc (I.map r'.inv), ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp])
  let t := R.mapIso e ≪≫ h
  have ht : t.hom.fst ≫ f.hom = π z ≫ r.hom := by
    change ((R.map e.hom).fst ≫ h.hom.fst) ≫ f.hom = _
    rw [Category.assoc, ← hh, ← Category.assoc, hn, Category.assoc]
    change π z ≫ (r.hom ≫ r'.inv) ≫ r'.hom = _
    simp
  let b : (R.obj z).snd ≅ w.snd :=
    ⟨t.hom.snd, t.inv.snd, congrArg (fun m => m.snd) t.hom_inv_id,
      congrArg (fun m => m.snd) t.inv_hom_id⟩
  refine ⟨b ≪≫ g, ?_⟩
  rw [← ht, Functor.map_comp, Category.assoc, hw, ← Category.assoc, t.hom.w]
  simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
  rfl

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import TauCeti.CategoryTheory.Sites.Descent.DescentData

public section
open CategoryTheory Opposite
namespace HodgeAtoms

universe v u w z t

theorem exists_glued_of_unique_overlap {C : Type u} [Category.{v} C]
    (K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,z})
    {J : GrothendieckTopology C} [K.IsStack J]
    {ι : Type t} {S : C} {U : ι → C} (f : ∀ i, U i ⟶ S)
    (hf : Sieve.ofArrows U f ∈ J S)
    (x : ∀ i, K.obj ⟨op (U i)⟩)
    (h : ∀ {Y : C} {i j : ι} (a : Y ⟶ U i) (b : Y ⟶ U j), a ≫ f i = b ≫ f j →
      let A := (K.map a.op.toLoc).toFunctor.obj (x i)
      let B := (K.map b.op.toLoc).toFunctor.obj (x j)
      Nonempty (A ⟶ B) ∧ Subsingleton (A ⟶ B)) :
    ∃ y : K.obj ⟨op S⟩, ∀ i, Nonempty ((K.map (f i).op.toLoc).toFunctor.obj y ≅ x i) := by
  let D : K.DescentData f :=
    { obj := x
      hom := fun _ _ _ _ a b ha hb => Classical.choice (h a b (ha.trans hb.symm)).1
      pullHom_hom := by
        intro Y' Y g q q' hq i j a b ha hb c d hc hd
        have e : c ≫ f i = d ≫ f j := by rw [← hc, ← hd, Category.assoc, Category.assoc, ha, hb]
        exact (h c d e).2.elim _ _
      hom_self := by
        intro Y q i a ha
        exact (h a a rfl).2.elim _ _
      hom_comp := by
        intro Y q i j k a b c ha hb hc
        exact (h a c (ha.trans hc.symm)).2.elim _ _ }
  letI := K.isEquivalence_toDescentData (J := J) f hf
  exact ⟨(K.toDescentData f).objPreimage D, fun i =>
    ⟨Pseudofunctor.DescentData.isoApp ((K.toDescentData f).objObjPreimageIso D) i⟩⟩

end HodgeAtoms

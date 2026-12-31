module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Category.Cat

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Vertical composition of strong transformations between pseudofunctors to `Cat` is
associative as an equality: for `Cat`-valued pseudofunctors the two composites have the same
components, so the associator of the bicategory is not needed. For a general target bicategory
the two composites are only isomorphic, via the associator. -/
@[blueprint "strongTrans_vcomp_assoc"]
lemma strongTrans_vcomp_assoc {𝔅 : Type*} [Bicategory 𝔅]
    {A B C D : Pseudofunctor 𝔅 Cat.{u, u + 1}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ D) :
    (f.vcomp g).vcomp h = f.vcomp (g.vcomp h) := by
  cases f with | mk app nat nn ni nc =>
  cases g with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
  cases h with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
  simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
    Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
    Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
  congr 1
  funext a b f
  apply Iso.ext
  ext X
  simp

end HodgeAtoms.Stack

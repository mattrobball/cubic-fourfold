module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound

/-!
# Points of two loci of different rank

If two points of stacks over `F` have isomorphic images under a map which is full on fibres, then a
bundle on `F` has the same rank at both.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An invertible modification gives an isomorphism of the values at every object. -/
theorem nonempty_iso_of_nonempty_cell {A D : StackInGroupoids.{u}} {f g : StackInGroupoids.Hom A D}
    (c : Nonempty (@Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f g)) (T : Scheme.{u})
    (y : A.toSchPseudofunctor.obj ⟨op T⟩) :
    Nonempty ((f.app ⟨op T⟩).toFunctor.obj y ≅ (g.app ⟨op T⟩).toFunctor.obj y) :=
  c.map fun c => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op T⟩)).app y

/-- Let `MA ⟶ MF ⟶ MX` lie over `A ⟶ F ⟶ X` and let `MB ⟶ MX` lie over `B ⟶ F ⟶ X`, with `F ⟶ X`
full on fibres. If points of `MA` and `MB` have isomorphic images in `MX`, then there is an arrow
between the images in `F` of the points of `A` and `B` below them. -/
theorem nonempty_hom_of_mixed_cells {A F X B MA MF MX MB : StackInGroupoids.{u}}
    (m₁ : StackInGroupoids.Hom MA MF) (m₂ : StackInGroupoids.Hom MF MX)
    (w : StackInGroupoids.Hom MB MX) (pA : StackInGroupoids.Hom MA A)
    (pF : StackInGroupoids.Hom MF F) (pX : StackInGroupoids.Hom MX X)
    (pB : StackInGroupoids.Hom MB B) (jA : StackInGroupoids.Hom A F)
    (j : StackInGroupoids.Hom F X) (jB : StackInGroupoids.Hom B F) (jX : StackInGroupoids.Hom B X)
    (c₁ : Nonempty (@Iso (MA.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (m₁.vcomp pF) (pA.vcomp jA)))
    (c₂ : Nonempty (@Iso (MF.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (m₂.vcomp pX) (pF.vcomp j)))
    (c₃ : Nonempty (@Iso (MB.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (w.vcomp pX) (pB.vcomp jX)))
    (c₄ : Nonempty (@Iso (B.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (jB.vcomp j) jX))
    (T : Scheme.{u}) (hj : (j.app ⟨op T⟩).toFunctor.Full)
    (y : MA.toSchPseudofunctor.obj ⟨op T⟩) (z : MB.toSchPseudofunctor.obj ⟨op T⟩)
    (e : Nonempty ((m₂.app ⟨op T⟩).toFunctor.obj ((m₁.app ⟨op T⟩).toFunctor.obj y) ≅
      (w.app ⟨op T⟩).toFunctor.obj z)) :
    Nonempty ((jA.app ⟨op T⟩).toFunctor.obj ((pA.app ⟨op T⟩).toFunctor.obj y) ⟶
      (jB.app ⟨op T⟩).toFunctor.obj ((pB.app ⟨op T⟩).toFunctor.obj z)) := by
  obtain ⟨a₁⟩ := nonempty_iso_of_nonempty_cell c₁ T y
  obtain ⟨a₂⟩ := nonempty_iso_of_nonempty_cell c₂ T ((m₁.app ⟨op T⟩).toFunctor.obj y)
  obtain ⟨a₃⟩ := nonempty_iso_of_nonempty_cell c₃ T z
  obtain ⟨a₄⟩ := nonempty_iso_of_nonempty_cell c₄ T ((pB.app ⟨op T⟩).toFunctor.obj z)
  obtain ⟨e⟩ := e
  exact ⟨(j.app ⟨op T⟩).toFunctor.preimage
    ((((j.app ⟨op T⟩).toFunctor.mapIso a₁).symm ≪≫ a₂.symm ≪≫
      (pX.app ⟨op T⟩).toFunctor.mapIso e ≪≫ a₃ ≪≫ a₄.symm).hom)⟩

/-- If a bundle on `F` has rank `s` on `A` and rank `t` on `B`, and a point of `A` and a point of `B`
have images in `F` joined by an arrow, then `s = t`. -/
theorem rank_eq_of_hom_of_images {A B F : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule F)
    (jA : StackInGroupoids.Hom A F) (jB : StackInGroupoids.Hom B F) {s t : ℕ}
    (hs : ∀ (x : A.toSchPseudofunctor.CoGrothendieck) (v : x.base),
      ((stackFiniteLocallyFree_pullback jA N).pullback x).rank v = s)
    (ht : ∀ (x : B.toSchPseudofunctor.CoGrothendieck) (v : x.base),
      ((stackFiniteLocallyFree_pullback jB N).pullback x).rank v = t)
    (T : Scheme.{u}) (v : T) (a : A.toSchPseudofunctor.obj ⟨op T⟩)
    (b : B.toSchPseudofunctor.obj ⟨op T⟩)
    (φ : (jA.app ⟨op T⟩).toFunctor.obj a ⟶ (jB.app ⟨op T⟩).toFunctor.obj b) : s = t := by
  have h := stackFiniteLocallyFree_rank_hom N
    ((Pseudofunctor.CoGrothendieck.ι F.toSchPseudofunctor T).map φ) v
  exact (hs ⟨T, a⟩ v).symm.trans (h.trans (ht ⟨T, b⟩ _))

end HodgeAtoms.Stack

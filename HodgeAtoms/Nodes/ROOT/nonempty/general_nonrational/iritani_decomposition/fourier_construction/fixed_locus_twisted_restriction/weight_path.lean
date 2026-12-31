module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_path
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.Fin.Rev
import TauCeti.Data.List.Forall2
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentBiproduct
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HodgeAtoms.BigJAssembly
namespace HodgeAtoms.Stack

/-- Change the fibres in an ordered path by isomorphisms without changing the map. -/
theorem bigJFixed_weight_path {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {L K : List C} {X Y : C} {d : X ⟶ Y}
    (h : TrianglePath L d) (e : List.Forall₂ (fun A B => Nonempty (A ≅ B)) L K) :
    TrianglePath K d := by
  induction h generalizing K with
  | nil i => cases e; exact .nil i
  | @cons A L X Y Z l s δ r h tail ih =>
    cases e with
    | @cons _ B _ K i is =>
      obtain ⟨a⟩ := i
      refine .cons (l := a.inv ≫ l) (s := s) (d := δ ≫ a.hom⟦(1 : ℤ)⟧') ?_ (ih is)
      refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ a.symm (Iso.refl _) (Iso.refl _)
        ?_ ?_ ?_)
      all_goals simp

/-- The backwards cut order gives the forward list of smoothing fibres. -/
theorem bigJFixed_weight_order {C : Type*} [Category* C] {n : ℕ} (L K : Fin n → C)
    (e : ∀ j, Nonempty (L (Fin.revPerm j) ≅ K j)) :
    List.Forall₂ (fun A B => Nonempty (A ≅ B)) (List.ofFn L).reverse (List.ofFn K) := by
  have h : (List.ofFn L).reverse = List.ofFn (fun j => L (Fin.revPerm j)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
      congr 1
      apply Fin.ext
      simp [Fin.rev]
      omega
  rw [h]
  exact List.forall₂_ofFn_left_iff.mpr ⟨K,e,rfl⟩

/-- Reindex the component sum by fixing the centre and reversing the arms. -/
theorem bigJFixed_weight_permute {C : Type*} [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C] {n : ℕ}
    (E : Fin (n+1) → C) (T : C) (R : Fin n → C)
    (h : Nonempty (E 0 ≅ T)) (k : ∀ j, Nonempty (E (Fin.revPerm j).succ ≅ R j)) :
    Nonempty (⨁ E ≅ ⨁ (Fin.cons (α := fun _ => C) T R)) := by
  let F := Fin.cons (α := fun _ => C) T R
  let e := Stacks.CategoryTheory.Limits.biproductFinSuccIso (C := C) n
  let b := biproduct.reindex (Fin.revPerm (n := n)) (fun j => E j.succ)
  have h₀ : Nonempty (E 0 ≅ F 0) := by simpa [F] using h
  have h₁ (j : Fin n) : Nonempty (E (Fin.revPerm j).succ ≅ F j.succ) := by
    simpa [F] using k j
  exact ⟨e E ≪≫ biprod.mapIso h₀.some (b.symm ≪≫ biproduct.mapIso (fun j => (h₁ j).some)) ≪≫
    (e F).symm⟩
end HodgeAtoms.Stack

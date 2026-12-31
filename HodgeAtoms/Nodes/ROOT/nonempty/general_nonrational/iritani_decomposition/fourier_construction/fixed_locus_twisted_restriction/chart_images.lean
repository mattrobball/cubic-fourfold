module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_reflection
import StacksFrontier.Algebra.Homology.MapTotalFiltration

public section
open CategoryTheory
namespace HodgeAtoms

/-- Compare an image on the stack with a scheme projector on a presentation.
Only the functor out of the stack has to be an equivalence. -/
theorem bigJFixed_chart_images {A D E : Type*} [Category* A] [Category* D] [Category* E]
    [Abelian A] [Abelian D] [Abelian E] (F : A ⥤ E) [F.IsEquivalence]
    (G : D ⥤ E) [G.PreservesZeroMorphisms]
    {U : A} {W : D} (p : U ⟶ U) (hp : p ≫ p = p)
    (q : W ⟶ W) (hq : q ≫ q = q)
    (e : F.obj U ≅ G.obj W) (he : F.map p ≫ e.hom = e.hom ≫ G.map q) :
    (∀ (V : A) (N : D), Nonempty (F.obj V ≅ G.obj N) →
      Nonempty (Limits.image q ≅ N) → Nonempty (Limits.image p ≅ V)) ∧
    (Limits.IsZero (Limits.image q) → Limits.IsZero (Limits.image p)) := by
  have hfp : F.map p ≫ F.map p = F.map p := by rw [← F.map_comp, hp]
  let k := (Limits.imageSubobjectIso (F.map p)).symm ≪≫
    Stacks.CategoryTheory.Limits.mapImageSubobjectIsoOfIdempotent G q hq (F.map p) hfp e he ≪≫
    G.mapIso (Limits.imageSubobjectIso q)
  have h (V : A) := bigJFixed_weight_reflection (V := V) F p (Iso.refl _) (F.map p)
    (by simp)
  constructor
  · rintro V N ⟨v⟩ ⟨a⟩
    exact (h V).1 ⟨k ≪≫ G.mapIso a ≪≫ v.symm⟩
  · intro hz
    exact (h U).2 ((G.map_isZero hz).of_iso k)

end HodgeAtoms

module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_inverse
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- If a scalar is separated from every eigenvalue of a direct sum
after transport by a left adjoint, its difference from the action is
invertible on the entire transported object. -/
theorem bigJFixed_point_absent {C D : Type*} [Category* C] [Category* D] [Preadditive D]
    {I : Type*} (L : C ⥤ D) [L.IsLeftAdjoint] {X : C} {Y : D} (e : L.obj X ≅ Y)
    (V : I → C) [HasCoproduct V] [HasCoproduct (fun i => L.obj (V i))]
    (P : ∀ i, Retract (V i) X)
    (h : IsIso (Sigma.desc (fun i => (P i).i)))
    (A B : Y ⟶ Y) (z : I → (Y ⟶ Y))
    (hp : ∀ i, bigJFixed_spectral_retract (A - z i) (((P i).map L).trans e.retract))
    (hi : ∀ i, IsIso (z i - B))
    (hc : ∀ i (f : Y ⟶ Y), f ≫ (z i - B) = (z i - B) ≫ f) :
    IsIso (A - B) := by
  let Q := fun i => ((P i).map L).trans e.retract
  refine isIsoSigmaDiagonalPoint (fun i => L.obj (V i)) (fun i => (Q i).i)
    (fun i => (Q i).r) ?_ (fun i => (Q i).retract) _ ?_
  · have eq : Sigma.desc (fun i => (Q i).i) =
        sigmaComparison L V ≫ L.map (Sigma.desc (fun i => (P i).i)) ≫ e.hom := by
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc, ι_comp_sigmaComparison_assoc, ← Category.assoc, ← L.map_comp, Sigma.ι_comp_desc]
      rfl
    rw [eq]
    infer_instance
  · intro i
    have hz : (Q i).i ≫ (A - z i) = 0 := ((bigJFixed_spectral_retract_iff ..).mp (hp i)).1
    have he : ((Q i).r ≫ (Q i).i) ≫ (A - B) = ((Q i).r ≫ (Q i).i) ≫ (z i - B) := by
      rw [← sub_add_sub_cancel A (z i) B, Preadditive.comp_add, Category.assoc, hz,
        comp_zero, zero_add]
    exact ⟨_,hi i,he.trans (hc i _),he⟩

end HodgeAtoms.Stack

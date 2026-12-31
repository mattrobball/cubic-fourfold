module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_miss
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public section
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject Classical
namespace HodgeAtoms

/-- Extension by zero of the central indices is still zero off the image
of the change of weights after any functor preserving zero morphisms. -/
theorem bigJFixed_central_off {W : Finset ℤ}
    {χ ζ : ULift.{0} (Fin 1) →₀ ℤ} {emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)}
    (he : ∀ n : ℤ, emb (Finsupp.embDomain Equiv.ulift.toEmbedding (-(n • χ))) =
      Finsupp.embDomain Equiv.ulift.toEmbedding (-(n • ζ)))
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroObject C] (F : C ⥤ D) [F.PreservesZeroMorphisms] (Z : W → C)
    (i : Fin 1 →₀ ℤ) (hi : i ∉ Set.range emb) :
    let κ := fun a : W => Finsupp.embDomain Equiv.ulift.toEmbedding (-(a.val • ζ))
    IsZero (F.obj (Function.extend κ Z (fun _ => 0) i)) := by
  intro κ
  have h : i ∉ Set.range κ := by
    rintro ⟨a,rfl⟩
    exact hi ⟨_,he a.val⟩
  rw [Function.extend_apply' _ _ _ h]
  exact F.map_isZero (isZero_zero C)

end HodgeAtoms

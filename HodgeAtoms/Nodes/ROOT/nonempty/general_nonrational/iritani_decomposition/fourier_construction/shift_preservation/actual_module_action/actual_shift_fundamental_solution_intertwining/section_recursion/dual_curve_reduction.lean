module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_projection

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- A reduced section, given in a parametrization of the closed fibre,
identifies the reduced projection. The original map on that fibre factors
through precisely this section. -/
theorem seidelDualCurveReduction {X D S P E : Scheme.{0}}
    (σ : D ⟶ S) (r : S ⟶ D) (hr : r ≫ σ = 𝟙 S)
    (p : P ⟶ S) (q : X ⟶ D) (m : X ⟶ E) (π : E ⟶ P)
    (f : X ⟶ pullback σ p) (hf : f ≫ pullback.fst σ p = q)
    (hf' : f ≫ pullback.snd σ p = m ≫ π)
    (u : P ≅ pullback q r) (c : P ⟶ E)
    (hc : c ≫ π = 𝟙 P) (hu : c = u.hom ≫ pullback.fst q r ≫ m) :
    IsIso (pullback.map q r (pullback.fst σ p) r f (𝟙 _) (𝟙 _)
      (by rw [hf, Category.comp_id]) (by simp)) ∧
    (∀ [IsIso f], pullback.lift (p ≫ r) (𝟙 P)
      (by rw [Category.assoc, hr, Category.comp_id, Category.id_comp] :
        (p ≫ r) ≫ σ = 𝟙 P ≫ p) ≫ inv f ≫ m = c) := by
  have ht : u.hom ≫ pullback.fst q r ≫ f ≫ pullback.snd σ p = 𝟙 P := by
    rw [hf']
    rw [hu] at hc
    simpa only [Category.assoc] using hc
  constructor
  · apply seidelRedProjection σ r hr p q f hf
    have he : pullback.fst q r ≫ f ≫ pullback.snd σ p = u.inv := by
      apply (cancel_epi u.hom).mp
      rw [ht, u.hom_inv_id]
    rw [he]
    infer_instance
  · intro _
    have hq : u.hom ≫ pullback.fst q r ≫ q = p ≫ r := by
      have h₁ : u.hom ≫ pullback.fst q r ≫ q ≫ σ = p := by
        have hcomp : q ≫ σ = f ≫ pullback.snd σ p ≫ p := by
          rw [← hf, Category.assoc, pullback.condition]
        rw [hcomp]
        simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ p) ht
      have h₂ : u.hom ≫ pullback.snd q r = p := by
        simpa only [pullback.condition_assoc, Category.assoc, hr, Category.comp_id] using h₁
      rw [pullback.condition, ← Category.assoc, h₂]
    have he : pullback.lift (p ≫ r) (𝟙 P)
        (by simp [hr] : (p ≫ r) ≫ σ = 𝟙 P ≫ p) = u.hom ≫ pullback.fst q r ≫ f := by
      apply pullback.hom_ext
      · simp only [pullback.lift_fst, Category.assoc, hf, hq]
      · simp only [pullback.lift_snd, Category.assoc, ht]
    rw [he]
    simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using hu.symm

end HodgeAtoms

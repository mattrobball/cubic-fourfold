module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.classical_fixed_truncGE_homology_transfer

public section

open CategoryTheory Limits

namespace HodgeAtoms

universe u v

/-- If `ρ.i : E ⟶ K` is the inclusion of a retract and `δ : K ⟶ L` is a morphism
of the derived category of an abelian category whose `H^0` is an epimorphism and
whose kernel is annihilated by `H^0 (ρ.r ≫ ρ.i)`, and `H^{−1} (δ)` is an epimorphism,
then `H^0 (ρ.i ≫ δ)` is an isomorphism and `H^{−1} (ρ.i ≫ δ)` is an epimorphism.
This is the module-wise content of a weight-zero projection absorbing a cotangent map. -/
theorem homology_isIso_epi_of_retract_projector {C : Type v} [Category.{u} C] [Abelian C]
    [HasDerivedCategory C] {K E L : DerivedCategory C} (ρ : Retract E K) (δ : K ⟶ L)
    (hδ : (ρ.r ≫ ρ.i) ≫ δ = δ)
    (h0 : Epi ((DerivedCategory.homologyFunctor C 0).map δ))
    (hm1 : Epi ((DerivedCategory.homologyFunctor C (-1)).map δ))
    (hker : kernel.ι ((DerivedCategory.homologyFunctor C 0).map δ) ≫
      (DerivedCategory.homologyFunctor C 0).map (ρ.r ≫ ρ.i) = 0) :
    IsIso ((DerivedCategory.homologyFunctor C 0).map (ρ.i ≫ δ)) ∧
      Epi ((DerivedCategory.homologyFunctor C (-1)).map (ρ.i ≫ δ)) := by
  have hepi : ∀ n : ℤ, Epi ((DerivedCategory.homologyFunctor C n).map δ) →
      Epi ((DerivedCategory.homologyFunctor C n).map (ρ.i ≫ δ)) := by
    intro n hn
    have h : (DerivedCategory.homologyFunctor C n).map ρ.r ≫
        (DerivedCategory.homologyFunctor C n).map (ρ.i ≫ δ) =
        (DerivedCategory.homologyFunctor C n).map δ := by
      rw [← Functor.map_comp, ← Category.assoc, hδ]
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ hn h
  refine ⟨?_, hepi _ hm1⟩
  have := hepi 0 h0
  have : Mono ((DerivedCategory.homologyFunctor C 0).map (ρ.i ≫ δ)) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg => ?_
    have h1 : (g ≫ (DerivedCategory.homologyFunctor C 0).map ρ.i) ≫
        (DerivedCategory.homologyFunctor C 0).map δ = 0 := by
      rw [Category.assoc, ← Functor.map_comp, hg]
    have h2 := congrArg (kernel.lift _ _ h1 ≫ ·) hker
    simp only [comp_zero, ← Category.assoc, kernel.lift_ι] at h2
    have h3 : ρ.i ≫ ρ.r ≫ ρ.i = ρ.i := by rw [← Category.assoc, ρ.retract, Category.id_comp]
    have h4 : g ≫ (DerivedCategory.homologyFunctor C 0).map ρ.i = 0 := by
      rw [Category.assoc, ← Functor.map_comp, h3] at h2
      exact h2
    have h5 := congrArg (· ≫ (DerivedCategory.homologyFunctor C 0).map ρ.r) h4
    simpa only [Category.assoc, ← Functor.map_comp, ρ.retract,
      CategoryTheory.Functor.map_id,
      Category.comp_id, zero_comp] using h5
  exact isIso_of_mono_of_epi _

end HodgeAtoms

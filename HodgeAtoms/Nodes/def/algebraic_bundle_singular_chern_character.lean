module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_chern_character
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
import HodgeAtoms.Nodes.«def».singular_chern_character.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass_congr

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The geometrically normalized Chern classes `c_i ∈ H^{2i}(Y(ℂ); k)` and Chern character
classes `ch_l ∈ H^{2l}(Y(ℂ); k)` of the topological complex vector bundle on `Y(ℂ)` associated
to a finite locally free `O_Y`-module `E₀` of constant rank `r`, for a commutative `ℚ`-algebra `k`.
Defined by choosing any atlas of frames for `E₀`; by `algebraicBundleSingularChernCharacter_eq`,
the result does not depend on the choice of atlas. -/
@[blueprint "algebraic_bundle_singular_chern_character"]
def algebraicBundleSingularChernCharacter
    (Y : Over (Spec ↧ℂ)) (r : ℕ)
    (E₀ : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (k : Type) [CommRing k] [Algebra ℚ k] :
    (∀ i : ℕ, (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i)) ×
    (∀ l : ℕ, (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) (2 * l)) :=
  singularChernCharacter (ComplexPoint Y) (Fin r → ℂ)
    (topologicalVectorBundleOnPoints Y r E₀
      (exists_topologicalVectorBundleOnPointsAtlas Y r E₀).some).Fiber k

/-- For any atlas of frames `a` for `E₀`, `algebraicBundleSingularChernCharacter Y r E₀ k` agrees
with `singularChernCharacter` of `topologicalVectorBundleOnPoints Y r E₀ a`. -/
theorem algebraicBundleSingularChernCharacter_eq
    (Y : Over (Spec ↧ℂ)) (r : ℕ)
    (E₀ : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj)
    (k : Type) [CommRing k] [Algebra ℚ k] :
    algebraicBundleSingularChernCharacter Y r E₀ k =
      singularChernCharacter (ComplexPoint Y) (Fin r → ℂ)
        (topologicalVectorBundleOnPoints Y r E₀ a).Fiber k := by
  let a₀ := (exists_topologicalVectorBundleOnPointsAtlas Y r E₀).some
  let E₁ := (topologicalVectorBundleOnPoints Y r E₀ a₀).Fiber
  let E₂ := (topologicalVectorBundleOnPoints Y r E₀ a).Fiber
  obtain ⟨φ, hφ⟩ := topologicalVectorBundleOnPoints_atlas_iso Y r E₀ a₀ a
  have hchern :
      masterNormalChernClass (ComplexPoint Y) (Fin r → ℂ) E₁ k =
        masterNormalChernClass (ComplexPoint Y) (Fin r → ℂ) E₂ k :=
    masterNormalChernClass_congr (ComplexPoint Y) (Fin r → ℂ) E₁ E₂ φ hφ k
  let H : ℕ → Type := fun n =>
    (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
  have hfst : (singularChernCharacter (ComplexPoint Y) (Fin r → ℂ) E₁ k).1 =
      (singularChernCharacter (ComplexPoint Y) (Fin r → ℂ) E₂ k).1 := by
    funext i
    by_cases hi : i < Module.finrank ℂ (Fin r → ℂ) + 1
    · have h1 := singularChernCharacter_fst_of_le (ComplexPoint Y) (Fin r → ℂ) E₁ k ⟨i, hi⟩
      have h2 := singularChernCharacter_fst_of_le (ComplexPoint Y) (Fin r → ℂ) E₂ k ⟨i, hi⟩
      have heq : DirectSum.of H (2 * i)
          ((singularChernCharacter (ComplexPoint Y) (Fin r → ℂ) E₁ k).1 i) =
        DirectSum.of H (2 * i)
          ((singularChernCharacter (ComplexPoint Y) (Fin r → ℂ) E₂ k).1 i) := by
        rw [h1, h2, hchern]
      exact DirectSum.of_injective (2 * i) heq
    · have hlt : Module.finrank ℂ (Fin r → ℂ) < i := by omega
      rw [singularChernCharacter_fst_of_lt (ComplexPoint Y) (Fin r → ℂ) E₁ k i hlt,
        singularChernCharacter_fst_of_lt (ComplexPoint Y) (Fin r → ℂ) E₂ k i hlt]
  have hsnd : (singularChernCharacter (ComplexPoint Y) (Fin r → ℂ) E₁ k).2 =
      (singularChernCharacter (ComplexPoint Y) (Fin r → ℂ) E₂ k).2 := by
    obtain ⟨ψ₁, hψ₁X, hψ₁ch⟩ := singularChernCharacter_snd (ComplexPoint Y) (Fin r → ℂ) E₁ k
    obtain ⟨ψ₂, hψ₂X, hψ₂ch⟩ := singularChernCharacter_snd (ComplexPoint Y) (Fin r → ℂ) E₂ k
    have hψ : ψ₁ = ψ₂ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [hψ₁X i, hψ₂X i, hfst]
    funext l
    have heq : DirectSum.of H (2 * l)
        ((singularChernCharacter (ComplexPoint Y) (Fin r → ℂ) E₁ k).2 l) =
      DirectSum.of H (2 * l)
        ((singularChernCharacter (ComplexPoint Y) (Fin r → ℂ) E₂ k).2 l) := by
      rw [hψ₁ch l, hψ₂ch l, hψ]
    exact DirectSum.of_injective (2 * l) heq
  exact Prod.ext hfst hsnd

end HodgeAtoms

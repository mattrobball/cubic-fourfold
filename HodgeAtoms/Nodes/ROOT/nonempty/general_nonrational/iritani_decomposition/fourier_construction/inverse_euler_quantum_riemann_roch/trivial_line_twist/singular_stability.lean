module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_chern_character
import HodgeAtoms.Nodes.«def».singular_chern_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.character_stability

public section
open CategoryTheory
namespace HodgeAtoms

/-- Bundles of possibly different ranks with identical Chern classes have identical
positive Chern characters, computed in the graded cohomology ring. -/
theorem singularChernCharacter_snd_eq_of_fst_eq
    (B : Type) [TopologicalSpace B]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (D : B → Type) [∀ b, AddCommGroup (D b)] [∀ b, Module ℂ (D b)]
    [∀ b, TopologicalSpace (D b)] [TopologicalSpace (Bundle.TotalSpace G D)]
    [FiberBundle G D] [VectorBundle ℂ G D]
    (k : Type) [CommRing k] [Algebra ℚ k]
    (h : (singularChernCharacter B F E k).1 = (singularChernCharacter B G D k).1)
    (l : ℕ) (hl : l ≠ 0) :
    (singularChernCharacter B F E k).2 l = (singularChernCharacter B G D k).2 l := by
  obtain ⟨f, hf, hfc⟩ := singularChernCharacter_snd B F E k
  obtain ⟨g, hg, hgc⟩ := singularChernCharacter_snd B G D k
  apply DirectSum.of_injective (β := fun d : ℕ => ((TopCat.of B).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) d : Type)) (2 * l)
  rw [hfc, hgc]
  let f' := f.toRingHom.comp (MvPolynomial.map (algebraMap ℚ k))
  let g' := g.toRingHom.comp (MvPolynomial.map (algebraMap ℚ k))
  rcases le_total (Module.finrank ℂ F) (Module.finrank ℂ G) with hn | hn
  · refine chernCharacterPolynomial_stable_of_le hn f' g' ?_ ?_ hl
    · intro i
      simp only [f', g', RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, hf, hg, h, Fin.val_castLE]
    · intro i hi
      simp only [g', RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, hg, ← h, singularChernCharacter_fst_of_lt B F E k (i.val + 1)
          (Nat.lt_succ_of_le hi), map_zero]
  · symm
    refine chernCharacterPolynomial_stable_of_le hn g' f' ?_ ?_ hl
    · intro i
      simp only [f', g', RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, hf, hg, h, Fin.val_castLE]
    · intro i hi
      simp only [f', RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, hf, h, singularChernCharacter_fst_of_lt B G D k (i.val + 1)
          (Nat.lt_succ_of_le hi), map_zero]

end HodgeAtoms

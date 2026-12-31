module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api
import HodgeAtoms.Nodes.«def».singular_chern_character.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
import Mathlib.Tactic

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped Classical TensorProduct DirectSum
namespace HodgeAtoms
open QRR

namespace QRR

/-- One evaluation map recovers both the geometrically normalized Chern
classes and the QRR Chern characters, using the generic rank. -/
theorem bundle_chern_evaluation (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) :
    let r := V.rank (genericPoint F.scheme)
    let E : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
      ⟨V, isConstantRank_rank_genericPoint V⟩
    ∃ f : MvPolynomial (Fin r) ℂ →ₐ[ℂ] CohomologyRing F,
      (∀ k, DirectSum.of (cohomologyPart F) (2*k)
        ((algebraicBundleSingularChernCharacter F.over r E ℂ).1 k) =
        f (PowerSeries.coeff k (TauCeti.chernSeries MvPolynomial.X))) ∧
      ∀ k, bundleChernCharacter F V k =
        f ((TauCeti.chernCharacterPolynomial r k).map (algebraMap ℚ ℂ)) := by
  intro r E
  have hr : (exists_isConstantRank F V).choose = r :=
    ((FiniteLocallyFreeSheaf.isConstantRank_iff V _).mp (exists_isConstantRank F V).choose_spec
      (genericPoint F.scheme)).symm
  have hch (k : ℕ) : bundleChernCharacter F V k = DirectSum.of (cohomologyPart F) (2*k)
      ((algebraicBundleSingularChernCharacter F.over r E ℂ).2 k) := by
    rw [bundleChernCharacter_def]
    have aux (s : ℕ) (hs : FiniteLocallyFreeSheaf.isConstantRank F.scheme s V) (he : s = r) :
        (algebraicBundleSingularChernCharacter F.over s ⟨V,hs⟩ ℂ).2 k =
        (algebraicBundleSingularChernCharacter F.over r E ℂ).2 k := by
      subst s
      rfl
    exact congrArg (DirectSum.of (cohomologyPart F) (2*k)) (aux _ (exists_isConstantRank F V).choose_spec hr)
  let a := (exists_topologicalVectorBundleOnPointsAtlas F.over r E).some
  let B := ComplexPoint F.over
  let T := (topologicalVectorBundleOnPoints F.over r E a).Fiber
  have htop : ∃ f : MvPolynomial (Fin (Module.finrank ℂ (Fin r → ℂ))) ℂ →ₐ[ℂ] CohomologyRing F,
      (∀ k, DirectSum.of (cohomologyPart F) (2*k)
        ((singularChernCharacter B (Fin r → ℂ) T ℂ).1 k) =
        f (PowerSeries.coeff k (TauCeti.chernSeries MvPolynomial.X))) ∧
      ∀ k, DirectSum.of (cohomologyPart F) (2*k)
        ((singularChernCharacter B (Fin r → ℂ) T ℂ).2 k) =
        f ((TauCeti.chernCharacterPolynomial (Module.finrank ℂ (Fin r → ℂ)) k).map
          (algebraMap ℚ ℂ)) := by
    obtain ⟨f,hX,hf⟩ := singularChernCharacter_snd B (Fin r → ℂ) T ℂ
    refine ⟨f, ?_, hf⟩
    intro k
    rw [TauCeti.coeff_chernSeries]
    cases k with
    | zero =>
      rw [ite_eq_left rfl, map_one]
      exact (singularChernCharacter_fst_of_le B (Fin r → ℂ) T ℂ 0).trans
        (masterNormalChernClass_spec B (Fin r → ℂ) T ℂ).1
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one]
      split
      · exact (hX ⟨k,by assumption⟩).symm
      · rw [singularChernCharacter_fst_of_lt B (Fin r → ℂ) T ℂ _ (by omega), map_zero, map_zero]
  rw [Module.finrank_fin_fun] at htop
  simp only [hch, algebraicBundleSingularChernCharacter_eq F.over r E a]
  exact htop

end QRR
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».singular_chern_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.singular_stability

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- The degree-zero character is the rank, embedded as a constant class. -/
theorem bundleChernCharacter_zero_eq_rank (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (x : F.scheme) :
    QRR.bundleChernCharacter F V 0 = (V.rank x : QRR.CohomologyRing F) := by
  let r := (QRR.exists_isConstantRank F V).choose
  let E : FiniteLocallyFreeSheaf.FixedRank F.scheme r :=
    ⟨V, (QRR.exists_isConstantRank F V).choose_spec⟩
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas F.over r E
  let C := topologicalVectorBundleOnPoints F.over r E a
  obtain ⟨φ, _, hφ⟩ := singularChernCharacter_snd (ComplexPoint F.over) (Fin r → ℂ) C.Fiber ℂ
  have hr : V.rank x = r := E.rank_apply x
  rw [QRR.bundleChernCharacter_def, hr]
  dsimp only
  rw [algebraicBundleSingularChernCharacter_eq F.over r E a ℂ, hφ 0,
    TauCeti.chernCharacterPolynomial_zero_right, map_natCast, map_natCast, Module.finrank_pi,
    Fintype.card_fin]

/-- The degree-zero component is additive on a biproduct of locally free sheaves. -/
theorem bundleChernCharacter_biprod_zero (F : SmoothProjectiveComplexVariety)
    (V A : FiniteLocallyFreeSheaf F.scheme) :
    QRR.bundleChernCharacter F (V ⊞ A) 0 =
      QRR.bundleChernCharacter F V 0 + QRR.bundleChernCharacter F A 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty F.scheme)
  simp only [bundleChernCharacter_zero_eq_rank F _ x, FiniteLocallyFreeSheaf.rank_biprod_apply,
    Nat.cast_add]

/-- Equality of Chern classes on complex points implies equality of positive characters. -/
theorem algebraicBundleSingularChernCharacter_snd_eq_of_fst_eq
    (Y : Over (Spec (CommRingCat.of ℂ))) (r s : ℕ)
    (E : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (D : FiniteLocallyFreeSheaf.FixedRank Y.left s)
    (k : Type) [CommRing k] [Algebra ℚ k]
    (h : (algebraicBundleSingularChernCharacter Y r E k).1 =
      (algebraicBundleSingularChernCharacter Y s D k).1) (l : ℕ) (hl : l ≠ 0) :
    (algebraicBundleSingularChernCharacter Y r E k).2 l =
      (algebraicBundleSingularChernCharacter Y s D k).2 l := by
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas Y r E
  obtain ⟨b⟩ := exists_topologicalVectorBundleOnPointsAtlas Y s D
  rw [algebraicBundleSingularChernCharacter_eq Y r E a k,
    algebraicBundleSingularChernCharacter_eq Y s D b k] at h ⊢
  exact singularChernCharacter_snd_eq_of_fst_eq (ComplexPoint Y)
    (Fin r → ℂ) (topologicalVectorBundleOnPoints Y r E a).Fiber
    (Fin s → ℂ) (topologicalVectorBundleOnPoints Y s D b).Fiber k h l hl

end HodgeAtoms

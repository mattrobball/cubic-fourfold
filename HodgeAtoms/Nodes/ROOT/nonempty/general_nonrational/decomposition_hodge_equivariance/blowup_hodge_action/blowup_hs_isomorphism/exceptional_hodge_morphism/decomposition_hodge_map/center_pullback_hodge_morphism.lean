module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphismChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphismChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Analysis.InnerProductSpace.Positive

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open TauCeti TauCeti.Hodge
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Pullback along a morphism of smooth projective integral complex schemes is `ℚ`-linear in each
nonnegative degree, preserves the canonical rational Hodge bidegree pieces on total singular
cohomology, and on the integer-indexed zero extension of the rational singular cochain complexes
has zero source and target with the unique `ℚ`-linear pullback in every negative degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism"]
theorem centerPullbackHodgeMorphism
    {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] :
    (∀ pq : ℤ × ℤ,
      Submodule.map
          ((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))).baseChange ℂ)
          ((canonicalRationalHodgeStructure Y).piece pq) ≤
        (canonicalRationalHodgeStructure X).piece pq) ∧
      (∀ n : ℤ, n < 0 →
        let HY := ((SingularCochainComplex ℚ (TopCat.of (ComplexPoint Y))).extend
          ComplexShape.embeddingUpNat).homology n
        let HX := ((SingularCochainComplex ℚ (TopCat.of (ComplexPoint X))).extend
          ComplexShape.embeddingUpNat).homology n
        let fStar : HY →ₗ[ℚ] HX :=
          (HomologicalComplex.homologyMap
            (HomologicalComplex.extendMap
              (singularCochainComplexMap ℚ (TopCat.ofHom (Point.continuousMap f)))
              ComplexShape.embeddingUpNat)
            n).hom
        Limits.IsZero HY ∧ Limits.IsZero HX ∧ ∀ g : HY →ₗ[ℚ] HX, g = fStar) := by
  refine ⟨?_, ?_⟩
  · intro pq
    obtain ⟨G, hG⟩ := centerPullbackDeRhamTransport f
    by_cases h : 0 ≤ pq.1 ∧ 0 ≤ pq.2
    · let n := (pq.1 + pq.2).toNat
      let pullback := DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))
      let conjX := DirectSum.map (fun k : ℕ => (deRhamConjSemilinear X (k : ℤ)).toAddMonoidHom)
      let conjY := DirectSum.map (fun k : ℕ => (deRhamConjSemilinear Y (k : ℤ)).toAddMonoidHom)
      have hconj z : conjX (G z) = G (conjY z) := by
        obtain ⟨b, rfl⟩ := (totalBettiToDeRham_bijective Y).2 z
        simp only [conjX, conjY, ← hG, totalBettiToDeRham_conj]
        apply congrArg (totalBettiToDeRham X)
        simpa only [latticeConjugation_toEquiv_apply,
          integralMapToComplex_ratTensorMap] using
          (integralMapToComplex_commutes_conj (isBaseChange_ratTensorMap ℂ _)
            (isBaseChange_ratTensorMap ℂ _) (pullback.restrictScalars ℤ) b).symm
      have hY : (canonicalRationalHodgeStructure Y).piece pq =
          Submodule.comap (totalBettiToDeRham Y)
            (Submodule.map
              (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ))
                (pq.1 + pq.2).toNat)
              (hodgePiece Y pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ))) := by
        have h : (canonicalRationalHodgeStructure Y).piece pq =
            if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
              Submodule.comap (totalBettiToDeRham Y)
                (Submodule.map
                  (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ))
                    (pq.1 + pq.2).toNat)
                  (hodgePiece Y pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ)))
            else (⊥ : Submodule ℂ (ℂ ⊗[ℚ]
              (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)))) := rfl
        rw [h, ite_eq_left ‹0 ≤ pq.1 ∧ 0 ≤ pq.2›]
      have hX : (canonicalRationalHodgeStructure X).piece pq =
          Submodule.comap (totalBettiToDeRham X)
            (Submodule.map
              (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ))
                (pq.1 + pq.2).toNat)
              (hodgePiece X pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ))) := by
        have h : (canonicalRationalHodgeStructure X).piece pq =
            if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
              Submodule.comap (totalBettiToDeRham X)
                (Submodule.map
                  (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ))
                    (pq.1 + pq.2).toNat)
                  (hodgePiece X pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ)))
            else (⊥ : Submodule ℂ (ℂ ⊗[ℚ]
              (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)))) := rfl
        rw [h, ite_eq_left ‹0 ≤ pq.1 ∧ 0 ≤ pq.2›]
      rw [hY, hX]
      rintro z ⟨z', hz', rfl⟩
      have hzmem : totalBettiToDeRham Y z' ∈
          Submodule.map
            (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ))
              (pq.1 + pq.2).toNat)
            (hodgePiece Y pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ)) := hz'
      obtain ⟨w, hw, hwEq⟩ := Submodule.mem_map.mp hzmem
      change w ∈ hodgeFiltrationComplexSubmodule Y pq.1 (n : ℤ) ∧
        deRhamConjSemilinear Y (n : ℤ) w ∈
          hodgeFiltrationComplexSubmodule Y pq.2 (n : ℤ) at hw
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hw
      obtain ⟨P, hP⟩ := centerPullbackFilteredDeRham f G hG pq.1 n
      obtain ⟨Q, hQ⟩ := centerPullbackFilteredDeRham f G hG pq.2 n
      let w' := filteredToDeRhamCohomology X pq.1 (n : ℤ) (P a)
      have hw' : G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n w) =
          DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n w' := by
        rw [← ha]
        exact hP a
      have hconjEq :=
        (hconj (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n w)).symm.trans
          (congrArg conjX hw')
      have hb' := hQ b
      rw [hb] at hb'
      have hlof :
          DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
              (filteredToDeRhamCohomology X pq.2 (n : ℤ) (Q b)) =
            DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
              (deRhamConjSemilinear X (n : ℤ) w') := by
        rw [← hb']
        simpa only [conjX, conjY, DirectSum.lof_eq_of, DirectSum.map_of,
          LinearMap.toAddMonoidHom_coe] using hconjEq
      have hpiece : w' ∈ hodgePiece X pq.1 pq.2 (n : ℤ) := by
        refine ⟨⟨P a, rfl⟩, ⟨Q b, ?_⟩⟩
        simpa only [DirectSum.component.lof_self] using
          congrArg (DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n) hlof
      rw [Submodule.mem_comap, hG, ← hwEq]
      exact Submodule.mem_map.mpr ⟨w', hpiece, hw'.symm⟩
    · have hY : (canonicalRationalHodgeStructure Y).piece pq = ⊥ := by
        have hpiece : (canonicalRationalHodgeStructure Y).piece pq =
            if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
              Submodule.comap (totalBettiToDeRham Y)
                (Submodule.map
                  (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ))
                    (pq.1 + pq.2).toNat)
                  (hodgePiece Y pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ)))
            else (⊥ : Submodule ℂ (ℂ ⊗[ℚ]
              (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)))) := rfl
        rw [hpiece, ite_eq_right h]
      rw [hY, Submodule.map_bot]
      exact bot_le
  · intro n hn
    have hnot : ∀ k : ℕ, ComplexShape.embeddingUpNat.f k ≠ n := by
      intro k hk
      rw [ComplexShape.embeddingUpNat_f] at hk
      omega
    have hY :
        Limits.IsZero
          (((SingularCochainComplex ℚ (TopCat.of (ComplexPoint Y))).extend
            ComplexShape.embeddingUpNat).homology n) :=
      (HomologicalComplex.extend_exactAt _ ComplexShape.embeddingUpNat n hnot).isZero_homology
    have hX :
        Limits.IsZero
          (((SingularCochainComplex ℚ (TopCat.of (ComplexPoint X))).extend
            ComplexShape.embeddingUpNat).homology n) :=
      (HomologicalComplex.extend_exactAt _ ComplexShape.embeddingUpNat n hnot).isZero_homology
    refine ⟨hY, hX, fun g => ?_⟩
    ext x
    exact (ModuleCat.subsingleton_of_isZero hX).elim _ _

end HodgeAtoms

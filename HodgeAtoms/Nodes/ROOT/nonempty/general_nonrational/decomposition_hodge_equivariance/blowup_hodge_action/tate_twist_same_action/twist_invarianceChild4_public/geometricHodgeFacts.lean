module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.Bigrading
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Geometry.Hodge.Conjugation
public import TauCeti.RingTheory.IsTensorProduct.Basic
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open TauCeti TauCeti.Hodge HodgeAtoms.CircleAction HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

section

open CategoryTheory.Limits
open scoped ContDiff Manifold
attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'








end

end HodgeAtoms.TwistInvariance

/-- On a smooth projective integral scheme `X` over `Spec ℂ`, the bidegree pieces cut out of
`ℂ` tensor total rational singular cohomology by pulling `hodgePiece` back along
`totalBettiToDeRham` (and taking `⊥` when a bidegree is negative) are a finite Hodge
bigrading: they are an internal direct sum, only finitely many are nonzero, and lattice
conjugation swaps `(p, q)` with `(q, p)`. The total rational singular cohomology is
finite-dimensional over `ℚ`. Complex projective space `ℙⁿ` is an integral scheme, and its
structure morphism to `Spec ℂ` is projective. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invariance.child4"]
lemma geometricHodgeFacts :
    (∀ (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
        [IsProjective X.hom],
      let H :=
        ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)
      FiniteDimensional ℚ H ∧
        DirectSum.IsInternal
          (fun pq : ℤ × ℤ =>
            if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
              ((hodgePiece X pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ)).map
                (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ))
                  (pq.1 + pq.2).toNat)).comap (totalBettiToDeRham X)
            else
              (⊥ : Submodule ℂ (ℂ ⊗[ℚ] H))) ∧
        {pq : ℤ × ℤ |
            (if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
              ((hodgePiece X pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ)).map
                (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ))
                  (pq.1 + pq.2).toNat)).comap (totalBettiToDeRham X)
            else
              (⊥ : Submodule ℂ (ℂ ⊗[ℚ] H))) ≠ ⊥}.Finite ∧
        (∀ pq : ℤ × ℤ,
          ((if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
              ((hodgePiece X pq.1 pq.2 ((pq.1 + pq.2).toNat : ℤ)).map
                (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ))
                  (pq.1 + pq.2).toNat)).comap (totalBettiToDeRham X)
            else
              (⊥ : Submodule ℂ (ℂ ⊗[ℚ] H))).map
            (latticeConjugation (isBaseChange_ratTensorMap ℂ H)).toEquiv.toLinearMap) =
            (if 0 ≤ pq.2 ∧ 0 ≤ pq.1 then
              ((hodgePiece X pq.2 pq.1 ((pq.2 + pq.1).toNat : ℤ)).map
                (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ))
                  (pq.2 + pq.1).toNat)).comap (totalBettiToDeRham X)
            else
              (⊥ : Submodule ℂ (ℂ ⊗[ℚ] H))))) ∧
    (∀ n : ℕ,
      AlgebraicGeometry.IsIntegral (_root_.ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ))) ∧
        IsProjective (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) := by
  refine ⟨fun X _ _ _ => ?_, fun n => ⟨projectiveSpace_fin_isIntegral ℂ n, ?_⟩⟩
  · intro H
    have hT := totalBettiToDeRham_bijective X
    let W : ℤ → ℤ → Submodule ℂ (⨁ k : ℕ, DeRhamHypercohomology X (k : ℤ)) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        (hodgePiece X p q ((p + q).toNat : ℤ)).map
          (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) (p + q).toNat)
      else ⊥
    have hpiece : ∀ p q : ℤ,
        (if 0 ≤ p ∧ 0 ≤ q then
          ((hodgePiece X p q ((p + q).toNat : ℤ)).map
            (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) (p + q).toNat)).comap
              (totalBettiToDeRham X)
        else (⊥ : Submodule ℂ (ℂ ⊗[ℚ] H))) = (W p q).comap (totalBettiToDeRham X) := by
      intro p q
      by_cases h : 0 ≤ p ∧ 0 ≤ q
      · simp only [W, if_pos h]
      · simp only [W, if_neg h, Submodule.comap_bot]
        exact (LinearMap.ker_eq_bot.mpr hT.1).symm
    simp only [hpiece]
    have hbot : ∀ p q : ℤ, W p q = ⊥ → (W p q).comap (totalBettiToDeRham X) = ⊥ := by
      intro p q h
      rw [h, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr hT.1
    have hcast : ∀ (a b : ℤ) (m m' : ℕ), m = m' →
        (hodgePiece X a b (m : ℤ)).map
            (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) m) =
          (hodgePiece X a b (m' : ℤ)).map
            (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) m') := by
      rintro a b m _ rfl
      rfl
    have hWnat : ∀ a b : ℕ, W a b = (hodgePiece X (a : ℤ) (b : ℤ) ((a + b : ℕ) : ℤ)).map
        (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) (a + b)) := by
      intro a b
      simp only [W]
      rw [if_pos ⟨Int.natCast_nonneg a, Int.natCast_nonneg b⟩]
      exact hcast _ _ _ _ (by omega)
    have hWneg : ∀ p q : ℤ, ¬(0 ≤ p ∧ 0 ≤ q) → W p q = ⊥ := fun p q h => if_neg h
    have hVint := isInternal_gradedPieces (D := fun k : ℕ => DeRhamHypercohomology X (k : ℤ))
      (fun a b k => hodgePiece X (a : ℤ) (b : ℤ) (k : ℤ)) (hodgePiece_isInternal X)
    have hVint' := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hVint
    have hWind : iSupIndep (fun pq : ℤ × ℤ => W pq.1 pq.2) := by
      rw [← iSupIndep_ne_bot]
      have hnn : ∀ i : {pq : ℤ × ℤ // W pq.1 pq.2 ≠ ⊥}, 0 ≤ i.1.1 ∧ 0 ≤ i.1.2 := fun i => by
        by_contra h
        exact i.2 (hWneg _ _ h)
      let f : {pq : ℤ × ℤ // W pq.1 pq.2 ≠ ⊥} → ℕ × ℕ := fun i => (i.1.1.toNat, i.1.2.toNat)
      have hf : Function.Injective f := by
        intro i j h
        have h1 : i.1.1.toNat = j.1.1.toNat := congrArg Prod.fst h
        have h2 : i.1.2.toNat = j.1.2.toNat := congrArg Prod.snd h
        have hi := hnn i
        have hj := hnn j
        apply Subtype.ext
        apply Prod.ext <;> omega
      have hcomp := hVint'.1.comp hf
      convert hcomp using 1
      funext i
      obtain ⟨⟨p, q⟩, hi⟩ := i
      obtain ⟨hp, hq⟩ := hnn ⟨(p, q), hi⟩
      lift p to ℕ using hp
      lift q to ℕ using hq
      simpa [f] using hWnat p q
    have hWtop : ⨆ pq : ℤ × ℤ, W pq.1 pq.2 = ⊤ := by
      rw [eq_top_iff, ← hVint'.2]
      exact iSup_le fun j => (hWnat j.1 j.2).ge.trans
        (le_iSup (fun pq : ℤ × ℤ => W pq.1 pq.2) ((j.1 : ℤ), (j.2 : ℤ)))
    refine ⟨finiteDimensional_totalBetti X, ?_, ?_, ?_⟩
    · let e := LinearEquiv.ofBijective (totalBettiToDeRham X) hT
      let o : Submodule ℂ (⨁ k : ℕ, DeRhamHypercohomology X (k : ℤ)) ≃o
          Submodule ℂ (ℂ ⊗[ℚ] H) := (Submodule.orderIsoMapComap e).symm
      have ho : ∀ S, o S = S.comap (totalBettiToDeRham X) := fun S => by
        ext x
        rfl
      have hfun : (fun pq : ℤ × ℤ => (W pq.1 pq.2).comap (totalBettiToDeRham X)) =
          o ∘ fun pq : ℤ × ℤ => W pq.1 pq.2 := funext fun pq => (ho _).symm
      rw [hfun, DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨(iSupIndep_map_orderIso_iff o).mpr hWind, ?_⟩
      have h1 := o.map_iSup (fun pq : ℤ × ℤ => W pq.1 pq.2)
      rw [hWtop, o.map_top] at h1
      exact h1.symm
    · let d : ℤ := TopologicalSpace.dim X.left
      refine ((Set.finite_Icc (0 : ℤ) d).prod (Set.finite_Icc (0 : ℤ) d)).subset ?_
      rintro ⟨p, q⟩ hne
      by_contra hmem
      apply hne
      apply hbot
      by_cases h0 : 0 ≤ p ∧ 0 ≤ q
      · have hlt : d < p ∨ d < q := by
          by_contra hh
          push_neg at hh
          exact hmem ⟨⟨h0.1, hh.1⟩, ⟨h0.2, hh.2⟩⟩
        simp only [W]
        rw [if_pos h0]
        rcases hlt with h | h
        · rw [hodgePiece_eq_bot_of_lt X h, Submodule.map_bot]
        · have hc := hodgePiece_map_deRhamConj X q p ((p + q).toNat : ℤ)
          rw [hodgePiece_eq_bot_of_lt X h, Submodule.map_bot] at hc
          rw [← hc, Submodule.map_bot]
      · exact hWneg _ _ h0
    · let conj := latticeConjugation (isBaseChange_ratTensorMap ℂ H)
      let C := DirectSum.map (fun k : ℕ => (deRhamConjSemilinear X (k : ℤ)).toAddMonoidHom)
      have hCW : ∀ (p q : ℤ) (y : ⨁ k : ℕ, DeRhamHypercohomology X (k : ℤ)),
          y ∈ W p q → C y ∈ W q p := by
        intro p q y hy
        by_cases h0 : 0 ≤ p ∧ 0 ≤ q
        · simp only [W] at hy ⊢
          rw [if_pos h0] at hy
          rw [if_pos h0.symm]
          obtain ⟨a, ha, rfl⟩ := hy
          rw [← hcast q p _ _ (by rw [add_comm] : (p + q).toNat = (q + p).toNat)]
          refine ⟨deRhamConjSemilinear X _ a, ?_, ?_⟩
          · rw [SetLike.mem_coe, ← hodgePiece_map_deRhamConj X p q]
            exact Submodule.mem_map_of_mem ha
          · simp [C, DirectSum.lof_eq_of, DirectSum.map_of]
        · rw [hWneg p q h0] at hy
          rw [(Submodule.mem_bot _).1 hy]
          simp [C]
      have hmem : ∀ (p q : ℤ) (t : ℂ ⊗[ℚ] H), t ∈ (W p q).comap (totalBettiToDeRham X) →
          conj.toEquiv t ∈ (W q p).comap (totalBettiToDeRham X) := by
        intro p q t ht
        rw [Submodule.mem_comap] at ht ⊢
        have hconj := totalBettiToDeRham_conj X t
        change C (totalBettiToDeRham X t) = totalBettiToDeRham X (conj.toEquiv t) at hconj
        rw [← hconj]
        exact hCW p q _ ht
      intro pq
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hmem _ _ s hs
      · intro ht
        exact ⟨conj.toEquiv t, hmem _ _ t ht, conj.involutive t⟩
  · exact ⟨⟨{
      ambientDimension := n
      immersion := 𝟙 (_root_.ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
      immersion_toBase := by simp }⟩⟩

end

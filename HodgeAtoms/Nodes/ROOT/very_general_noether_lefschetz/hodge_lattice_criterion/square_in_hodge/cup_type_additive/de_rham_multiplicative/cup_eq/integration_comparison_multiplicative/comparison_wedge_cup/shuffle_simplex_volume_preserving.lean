module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import TauCeti.Geometry.Convex.FullSimplex
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_path_perm_equiv
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_simplex_tail_coordinates
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.full_simplex_tail_equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import SymplecticGeometry.MeasureTheory.Measure.Haar.InnerProductSpace

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- The shuffle simplex map, as a pair of ambient simplex maps, is volume preserving:
the linear equivalence built from the tail-sum equivalences, the shuffle permutation,
and the block split sends a vector to the pair of its two ambient simplex maps. -/
theorem shuffleSimplex_volumePreserving {p q : ℕ}
    (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val}) :
    ∃ L : EuclideanSpace ℝ (Fin (p + q)) ≃ₗ[ℝ]
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      (∀ z, L z = (TauCeti.simplexMapAmbient x.val.1 z,
        TauCeti.simplexMapAmbient x.val.2 z)) ∧
      MeasureTheory.MeasurePreserving L MeasureTheory.volume MeasureTheory.volume := by
  obtain ⟨Tn, hTn, hTndet, -⟩ := fullSimplex_tailEquiv (p + q)
  obtain ⟨Tp, hTp, hTpdet, -⟩ := fullSimplex_tailEquiv p
  obtain ⟨Tq, hTq, hTqdet, -⟩ := fullSimplex_tailEquiv q
  obtain ⟨e, he⟩ := shufflePath_perm_equiv (p := p) (q := q)
  set σ : Equiv.Perm (Fin (p + q)) := (e x).val with hσdef
  have hσ1 : ∀ i j, (σ.symm (Fin.castAdd q j)).val < i.val ↔
      j.val < (x.val.1 i).val := fun i j => (he x i).1 j
  have hσ2 : ∀ i j, (σ.symm (Fin.natAdd p j)).val < i.val ↔
      j.val < (x.val.2 i).val := fun i j => (he x i).2 j
  -- Determinant-one tail equivalences preserve volume, as do their inverses.
  have hMP_T : ∀ {m : ℕ} (T : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
      LinearMap.det T.toLinearMap = 1 →
      MeasureTheory.MeasurePreserving T MeasureTheory.volume MeasureTheory.volume := by
    intro m T hdet
    have : IsModuleTopology ℝ (EuclideanSpace ℝ (Fin m)) :=
      isModuleTopologyOfFiniteDimensional
    apply LinearEquiv.measurePreserving_addHaar_of_det_sq_eq_one T MeasureTheory.volume
    have h1 : LinearEquiv.det T = 1 := by
      apply Units.ext
      simp [LinearEquiv.coe_det, hdet]
    simp [h1]
  have hMP_Tsymm : ∀ {m : ℕ} (T : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
      LinearMap.det T.toLinearMap = 1 →
      MeasureTheory.MeasurePreserving T.symm MeasureTheory.volume MeasureTheory.volume := by
    intro m T hdet
    have : IsModuleTopology ℝ (EuclideanSpace ℝ (Fin m)) :=
      isModuleTopologyOfFiniteDimensional
    apply LinearEquiv.measurePreserving_addHaar_of_det_sq_eq_one T.symm MeasureTheory.volume
    have h1 : LinearEquiv.det T.symm = 1 := by
      apply Units.ext
      simp only [LinearEquiv.coe_det, Units.val_one]
      rw [LinearEquiv.det_coe_symm, hdet]
      simp
    simp [h1]
  set L0 : EuclideanSpace ℝ (Fin (p + q)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) := Tn.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toLinearEquiv.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).toLinearEquiv.trans
    ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p) (κ := Fin q)).toLinearEquiv.trans
      (Tp.symm.prodCongr Tq.symm)))) with hL0
  refine ⟨L0, ?_, ?_⟩
  · intro z
    apply Prod.ext
    · apply EquivLike.injective Tp
      ext j
      have hL1 : (Tp (L0 z).1) j =
          Tn z (σ.symm (Fin.castAdd q j)) := by
        simp [hL0]
      rw [hL1, hTp, hTn]
      exact (shuffleSimplex_tailCoordinates x.val.1
        (fun j => σ.symm (Fin.castAdd q j)) hσ1 z j).symm
    · apply EquivLike.injective Tq
      ext j
      have hL2 : (Tq (L0 z).2) j =
          Tn z (σ.symm (Fin.natAdd p j)) := by
        simp [hL0]
      rw [hL2, hTq, hTn]
      exact (shuffleSimplex_tailCoordinates x.val.2
        (fun j => σ.symm (Fin.natAdd p j)) hσ2 z j).symm
  · have hpermMP : MeasureTheory.MeasurePreserving
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toLinearEquiv
        MeasureTheory.volume MeasureTheory.volume :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).measurePreserving
    have hsplitMP : MeasureTheory.MeasurePreserving
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := p) (n := q)).symm).toLinearEquiv
        MeasureTheory.volume MeasureTheory.volume :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := p) (n := q)).symm).measurePreserving
    have hsumMP : MeasureTheory.MeasurePreserving
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p) (κ := Fin q)).toLinearEquiv
        MeasureTheory.volume MeasureTheory.volume :=
      EuclideanSpace.volume_preserving_sumEquivProd (Fin p) (Fin q)
    have hprodMP : MeasureTheory.MeasurePreserving (Tp.symm.prodCongr Tq.symm)
        MeasureTheory.volume MeasureTheory.volume := by
      have h := (hMP_Tsymm Tp hTpdet).prod (hMP_Tsymm Tq hTqdet)
      rw [MeasureTheory.Measure.volume_eq_prod]
      exact h
    have hcomp := (hprodMP.comp (hsumMP.comp (hsplitMP.comp
      (hpermMP.comp (hMP_T Tn hTndet)))))
    have hfun : ⇑L0 =
        ⇑(Tp.symm.prodCongr Tq.symm) ∘
        ⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p) (κ := Fin q)).toLinearEquiv ∘
        ⇑(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finSumFinEquiv (m := p) (n := q)).symm).toLinearEquiv ∘
        ⇑(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toLinearEquiv ∘ ⇑Tn := by
      funext z
      simp [hL0]
    rw [hfun]
    exact hcomp

end HodgeAtoms

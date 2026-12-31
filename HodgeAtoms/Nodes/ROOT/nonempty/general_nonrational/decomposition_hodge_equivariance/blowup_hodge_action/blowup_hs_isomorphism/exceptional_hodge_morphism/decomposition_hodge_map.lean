module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.base_pullback_total_preserves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.base_pullback_degree_support

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open TauCeti.Hodge HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The complexification of the rational blowup decomposition map preserves the
Hodge bidegree for the base summand and the Tate-twisted exceptional summands. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map"]
theorem decompositionHodgeMap
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r) :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ fX)
    letI : Smooth YX.hom := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
    letI : IsProjective YX.hom := by
      dsimp [YX]
      infer_instance
    letI : Smooth YZ.hom :=
      SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
    letI : IsProjective YZ.hom := closedSubscheme_isProjective ℂ fX I.subschemeι
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := (blowup_projectivity (X := YX) I).2
    let HX := smoothProjectiveBettiHodgeStructure YX
    let HZ := smoothProjectiveBettiHodgeStructure YZ
    let HB := smoothProjectiveBettiHodgeStructure YB
    let V (Y : Over (Spec (CommRingCat.of ℂ))) :=
      ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)
    letI : FiniteDimensional ℚ (V YZ) := (componentwiseBettiHodgeFacts YZ).1
    let baseProj := LinearMap.fst ℚ (V YX) (Fin (r - 1) → V YZ)
    let excProj (l : Fin (r - 1)) :=
      LinearMap.proj l ∘ₗ LinearMap.snd ℚ (V YX) (Fin (r - 1) → V YZ)
    ∀ (pq : ℤ × ℤ) (ξ : ℂ ⊗[ℚ] (V YX × (Fin (r - 1) → V YZ))),
      baseProj.baseChange ℂ ξ ∈ HX.piece pq →
      (∀ l, (excProj l).baseChange ℂ ξ ∈ (tateTwist HZ (-(l.val : ℤ) - 1)).piece pq) →
      (blowupDecompositionMap fX n r I hr hrn).baseChange ℂ ξ ∈ HB.piece pq := by
  intro YX YZ YB HX HZ HB V baseProj excProj pq ξ hbase hexc
  classical
  letI : Smooth YX.hom := SmoothOfRelativeDimension.smooth (n := n) (f := fX)
  letI : IsProjective YX.hom :=
    inferInstanceAs (IsProjective fX)
  letI : Smooth YZ.hom :=
    SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ fX)
  letI : IsProjective YZ.hom :=
    closedSubscheme_isProjective ℂ fX I.subschemeι
  letI : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp fX n r I hrn
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : IsProjective YB.hom :=
    (blowup_projectivity (X := YX) I).2
  letI : FiniteDimensional ℚ (V YZ) := (componentwiseBettiHodgeFacts YZ).1
  -- Abbreviation for the summand components of `dec`.
  set comp := blowupDecompositionMapComponents fX n r I hr hrn with hcomp
  -- The blowup morphism over `Spec ℂ`.
  set φ : YB ⟶ YX := Over.homMk I.blowUpπ rfl with hφ
  -- Total complex-points pullback along the blowup.
  set T : (V YX) →ₗ[ℚ] (V YB) :=
    DirectSum.lmap (fun k : ℕ =>
      cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap φ))) with hT
  -- `dec` is the base component after `fst` plus the exceptional components.
  have hdecompQ : blowupDecompositionMap fX n r I hr hrn =
      comp.1 ∘ₗ LinearMap.fst ℚ (V YX) (Fin (r - 1) → V YZ) +
        ∑ l : Fin (r - 1), comp.2 l ∘ₗ LinearMap.proj l ∘ₗ
          LinearMap.snd ℚ (V YX) (Fin (r - 1) → V YZ) := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    have hb : (∑ l : Fin (r - 1), LinearMap.single ℚ (fun _ : Fin (r - 1) => V YZ) l (b l)) = b := by
      ext j
      simp [Finset.sum_apply, LinearMap.single_apply, Pi.single_apply]
    have h0b : ((0, b) : (V YX) × (Fin (r - 1) → V YZ)) =
        ∑ l : Fin (r - 1), (0, LinearMap.single ℚ (fun _ : Fin (r - 1) => V YZ) l (b l)) := by
      rw [← hb]
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    simp only [hcomp, blowupDecompositionMapComponents_fst,
      blowupDecompositionMapComponents_snd, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, LinearMap.sum_apply,
      LinearMap.inl_apply, LinearMap.inr_apply]
    have hpair : (a, b) = (a, (0 : Fin (r - 1) → V YZ)) + (0, b) := by
      ext <;> simp
    rw [hpair, map_add, h0b, map_sum]
  -- Base-changing `hdecompQ` and applying to `ξ`.
  have hEqξ : (blowupDecompositionMap fX n r I hr hrn).baseChange ℂ ξ =
      comp.1.baseChange ℂ (baseProj.baseChange ℂ ξ) +
        ∑ l : Fin (r - 1), (comp.2 l).baseChange ℂ ((excProj l).baseChange ℂ ξ) := by
    have hEqAll : ∀ ξ' : ℂ ⊗[ℚ] (V YX × (Fin (r - 1) → V YZ)),
        (blowupDecompositionMap fX n r I hr hrn).baseChange ℂ ξ' =
          comp.1.baseChange ℂ (baseProj.baseChange ℂ ξ') +
            ∑ l : Fin (r - 1), (comp.2 l).baseChange ℂ ((excProj l).baseChange ℂ ξ') := by
      intro ξ'
      induction ξ' using TensorProduct.inductionOn with
      | tmul c x =>
        obtain ⟨a, b⟩ := x
        have hdec := LinearMap.congr_fun hdecompQ (a, b)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, LinearMap.proj_apply, LinearMap.sum_apply] at hdec
        have hbP : baseProj (a, b) = a := rfl
        have heP : ∀ l : Fin (r - 1), excProj l (a, b) = b l := fun l => rfl
        simp only [LinearMap.baseChange_tmul]
        rw [hbP]
        simp only [heP]
        rw [hdec]
        simp [TensorProduct.tmul_add, TensorProduct.tmul_sum]
      | add ξ₁ ξ₂ h₁ h₂ =>
        simp only [map_add, Finset.sum_add_distrib, h₁, h₂]
        rw [add_add_add_comm]
    exact hEqAll ξ
  -- The base component is the total pullback.
  have hC1 : comp.1 = T :=
    blowupDecompositionMapComponents_fst_eq_lmap fX n r I hr hrn
  -- The exceptional component in degree `d` is the graded exceptional map.
  have hC2 : ∀ (l : Fin (r - 1)) (d : ℕ),
      comp.2 l ∘ₗ DirectSum.lof ℚ ℕ
          (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YZ)) i : Type)) d =
        DirectSum.lof ℚ ℕ
            (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YB)) i : Type))
            (d + 2 * l.val + 2) ∘ₗ
          (blowupDecompositionExceptional fX n r I hr hrn l.val
              (d + 2 * l.val + 2) (by omega) ∘ₗ
            (eqToIso (congrArg (Cohomology ℚ (TopCat.of (ComplexPoint YZ)))
              (show d = d + 2 * l.val + 2 - 2 * l.val - 2 by omega))).toLinearEquiv.toLinearMap) := by
    intro l d
    exact blowupDecompositionMapComponents_snd_lof fX n r I hr hrn l d
  have hbaseTerm : comp.1.baseChange ℂ (baseProj.baseChange ℂ ξ) ∈ HB.piece pq := by
    rw [hC1]
    have hmem : baseProj.baseChange ℂ ξ ∈
        TwistInvariance.componentwiseBettiHodgePiece YX pq := hbase
    have hle := basePullbackTotalPreserves YX YB φ pq
    exact hle ⟨baseProj.baseChange ℂ ξ, hmem, rfl⟩
  have hexcTerm : ∀ l : Fin (r - 1),
      (comp.2 l).baseChange ℂ ((excProj l).baseChange ℂ ξ) ∈ HB.piece pq := by
    intro l
    have htw : (excProj l).baseChange ℂ ξ ∈
        (smoothProjectiveBettiHodgeStructure YZ).piece
          (pq.1 + (-(l.val : ℤ) - 1), pq.2 + (-(l.val : ℤ) - 1)) := hexc l
    set d0 : ℕ := (pq.1 + (-(l.val : ℤ) - 1) + (pq.2 + (-(l.val : ℤ) - 1))).toNat with hd0
    have hsupp := basePullbackDegreeSupport YZ
      (pq.1 + (-(l.val : ℤ) - 1), pq.2 + (-(l.val : ℤ) - 1)) htw
    obtain ⟨ηd, hη⟩ := hsupp
    have hl : l.val ≤ r - 2 := by
      have hlt := l.isLt
      omega
    have hExcHyp : (DirectSum.lof ℚ ℕ
          (fun i => (Cohomology ℚ (TopCat.of (ComplexPoint YZ)) i : Type)) d0).baseChange ℂ ηd ∈
        (TwistInvariance.tateTwist (smoothProjectiveBettiHodgeStructure YZ)
          (-(l.val : ℤ) - 1)).piece (pq.1, pq.2) := by
      rw [hη]
      exact hexc l
    have hExc := exceptionalHodgeMorphism fX n r I hr hrn l.val hl d0 pq.1 pq.2 ηd hExcHyp
    have hcomp2d := LinearMap.congr_fun
      (congrArg (fun m => m.baseChange ℂ) (hC2 l d0)) ηd
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at hcomp2d
    rw [← hη, hcomp2d]
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at hExc
    exact hExc
  rw [hEqξ]
  exact add_mem hbaseTerm (sum_mem fun l _ => hexcTerm l)

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_pairing
import HodgeAtoms.Nodes.«def».qrr_flow.grr.stable_chow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle.api
import HodgeAtoms.Nodes.«def».qrr_flow.three.model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- The ordered contraction is supported on stable branches whose sum
is represented, since the matching maps into the glued moduli stack. -/
theorem qrrFlowGRRBoundarySupported (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (n : ℕ) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ)
    (α : W) (r s l m c : ℕ) (S : Finset (Fin n)) (δ γ : H₂(F))
    (d₁ d₂ : effectiveNumericalCurveClasses F.over.hom)
    (hδ : δ ∈ (representedStableMapHomologyClasses_finite F d₁).toFinset)
    (hγ : γ ∈ (representedStableMapHomologyClasses_finite F d₂).toFinset)
    (h : ¬ (δ+γ ∈ (representedStableMapHomologyClasses_finite F (d₁+d₂)).toFinset ∧
      (δ ≠ 0 ∨ 3 ≤ S.card+1) ∧ (γ ≠ 0 ∨ 3 ≤ Sᶜ.card+2))) :
    qrrFlowGRRBoundaryValue F hW V φ deg n w k o q α r s l m c S δ γ = 0 := by
  by_cases hp : (δ ≠ 0 ∨ 3 ≤ S.card+1) ∧ (γ ≠ 0 ∨ 3 ≤ Sᶜ.card+2)
  · haveI := qrrFlowGRRNoPoints F (n+1) d₁ d₂ δ γ ((Set.Finite.mem_toFinset _).mp hδ)
      ((Set.Finite.mem_toFinset _).mp hγ) (fun h' => h ⟨(Set.Finite.mem_toFinset _).mpr h', hp⟩)
    obtain ⟨E,g,hr,hV,⟨e⟩⟩ := qrrFlowZero_model F (V α)
    obtain ⟨z,hz⟩ := qrrFlowGRRBoundaryCycle_exists F _ δ γ rfl S E g hr l m c
    have hzero : z = 0 := by
      apply DirectSum.ext_component ℚ
      intro i
      haveI := rationalChowGroup_subsingleton_of_isEmpty (stableMapDMRealization F (n+1) (δ+γ)).X i
      exact Subsingleton.elim _ _
    rw [← qrrFlowGRRBoundaryPairing F hW V φ deg hφ n w k o q α r s l m c S δ γ
      hp.1 hp.2 E g hr hV e z hz, hzero, map_zero]
  · exact qrrFlowGRRBoundaryUnstable F hW V φ deg n w k o q α r s l m c S δ γ hp

/-- Test the Chow identity and split its boundary term in one homology degree. -/
theorem qrrFlowGRRSingleDegree (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ)
    (β : H₂(F)) (hβ : β ∈ (representedStableMapHomologyClasses_finite F d).toFinset)
    (stable : β ≠ 0 ∨ 3 ≤ n+1) (α : W) (r s t : ℕ) (ht : 0 < t)
    (sp : Finset (effectiveNumericalCurveClasses F.over.hom ×
      effectiveNumericalCurveClasses F.over.hom))
    (hsp : ∀ x, x ∈ sp ↔ x.1 + x.2 = d) :
    let b := (Fin.snoc (α := fun _ => ℕ) k q)
    let a := (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))
    let L := stableMapIndexChernCharacterTotal (n+1) β
          ((normalChartEtaleModule F.scheme).obj (V α).obj)
          (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) t
    qrrFlowVirtualPairing F (n+1) β b a (s+t)
          ((qrrFlowTwistingOperationTotal (n+1) β W hW V (s)).coeff r).val
          (L (virtualFundamentalClass F (n+1) β).classes) =
    ∑ z : Fin (t+2),
      let j := z.val
      let l := t+1-j
      if l ≤ TopologicalSpace.dim F.over.left then
        ((bernoulli j : ℂ) / (j.factorial : ℂ)) *
          (qrrFlowVirtualPairing F (n+2) β (Fin.cons (α := fun _ => ℕ) j b)
            (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F (V α) l) a) s
            ((qrrFlowTwistingOperationTotal (n+2) β W hW V s).coeff r).val
            (virtualFundamentalClass F (n+2) β).classes -
            (∑ i, if 1 ≤ b i + j then
              qrrFlowVirtualPairing F (n+1) β (Function.update b i (b i + j - 1))
                (Function.update a i (bundleChernCharacter F (V α) l * a i)) s
                ((qrrFlowTwistingOperationTotal (n+1) β W hW V s).coeff r).val
                (virtualFundamentalClass F (n+1) β).classes else 0) +
            ∑ dd ∈ sp, ∑ m ∈ Finset.range (j-1), (-1 : ℤ)^m • ∑ S : Finset (Fin n),
              ∑ δ ∈ (representedStableMapHomologyClasses_finite F dd.1).toFinset,
              ∑ γ ∈ (representedStableMapHomologyClasses_finite F dd.2).toFinset,
                if δ+γ = β ∧ (δ ≠ 0 ∨ 3 ≤ S.card+1) ∧ (γ ≠ 0 ∨ 3 ≤ Sᶜ.card+2)
                then qrrFlowGRRBoundaryValue F hW V φ deg n w k o q α r s l m (j-2-m) S δ γ
                else 0)
      else 0 := by
  intro b a L
  obtain ⟨E,g,hr,hV,⟨e⟩⟩ := qrrFlowZero_model F (V α)
  obtain ⟨σ,flat,pure,hs,hp⟩ := qrrFlowGRRSections F (n+1) β stable
  obtain ⟨Z,hZ,eq⟩ := qrrFlowGRRStableChow F n d β hβ stable σ (V α) E g hr hV e t ht sp hsp flat pure hs hp
  let B := fun (j l : ℕ) =>
    ∑ dd ∈ sp, ∑ m ∈ Finset.range (j-1), (-1 : ℤ)^m • ∑ S : Finset (Fin n),
      ∑ δ ∈ (representedStableMapHomologyClasses_finite F dd.1).toFinset,
      ∑ γ ∈ (representedStableMapHomologyClasses_finite F dd.2).toFinset,
        if δ+γ = β ∧ (δ ≠ 0 ∨ 3 ≤ S.card+1) ∧ (γ ≠ 0 ∨ 3 ≤ Sᶜ.card+2)
        then Z δ γ S l m (j-2-m) else 0
  refine (qrrFlowGRRChowPairing F (n+1) β hW V r s stable σ (V α) E g hr hV e a b t
    flat pure hs hp (L (virtualFundamentalClass F (n+1) β).classes) B ?_).trans ?_
  · simpa only [B, map_sum, map_zsmul, apply_ite, map_zero] using eq b
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  split
  · refine congrArg (((bernoulli z.val : ℂ) / (z.val.factorial : ℂ)) * ·) (congrArg₂ (· + ·) rfl ?_)
    simp only [B, map_sum, map_zsmul, apply_ite, map_zero]
    refine Finset.sum_congr rfl fun dd hdd => Finset.sum_congr rfl fun m hm =>
      congrArg (((-1 : ℤ)^m) • ·) (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun δ hδ =>
        Finset.sum_congr rfl fun γ hγ => ?_)
    split
    · rename_i h
      obtain ⟨he,h₁,h₂⟩ := h
      have hdeg : t = t+1-z.val + m + (z.val-2-m) + 1 := by
        have := Finset.mem_range.mp hm
        omega
      have hz := hZ dd hdd δ hδ γ hγ he S h₁ h₂ (t+1-z.val) m (z.val-2-m)
      subst β
      exact (congrArg (fun p => qrrFlowVirtualPairing F (n+1) (δ+γ) b a (s+p)
        ((qrrFlowTwistingOperationTotal (n+1) (δ+γ) W hW V s).coeff r).val
          (Z δ γ S (t+1-z.val) m (z.val-2-m))) hdeg).trans
        (qrrFlowGRRBoundaryPairing F hW V φ deg hφ n w k o q α r s _ _ _ S δ γ
          h₁ h₂ E g hr hV e _ hz)
    · rfl
  · rfl

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.transport.api
public import HodgeAtoms.Nodes.«def».qrr_flow.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
public noncomputable section
open AlgebraicTopology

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


local notation "Tw" => qrrFlowTwistingOperationTotal
local notation "BC" => qrrFlowGRRBranchClass
local notation "NC" => qrrFlowGRRNodeCap
local notation "NP" => qrrFlowGRRNodePowers
local notation "NW" => qrrFlowGRRNodeWeight
local notation "EI" => qrrFlowGRREvalImage
local notation "Idx" => qrrFlowGRRWeightedIndex
local notation "SM" => stableMapDMRealization
local notation "Homog" F:arg n:arg β:arg k:arg =>
  DirectSum.summand ℚ (fun d => rationalChowGroup (StackOver.X (stableMapDMRealization F n β)) d) k

theorem qrrFlowGRRBranchDegree (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (β : H₂(F)) (b : Fin n → ℕ) (i h : ℕ) :
    ((Tw n β W hW V h).coeff i).val (BC F n β b) ∈
      Homog F n β (gwVirtualDimension F n β - (∑ t, b t : ℕ) - h) := by
  have lof_mem : ∀ (m : ℤ) (γ : rationalChowGroup (stableMapDMRealization F n β).X m),
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d) m γ ∈
        DirectSum.summand ℚ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d) m := by
    intro m γ
    rw [DirectSum.mem_summand]
    exact ⟨γ, (DirectSum.lof_eq_of ℚ ℤ _ m γ).symm⟩
  have mem_lof : ∀ {m : ℤ}
      {y : DirectSum ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)},
      y ∈ DirectSum.summand ℚ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d) m →
      ∃ γ, DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
        m γ = y := by
    intro m y hy
    obtain ⟨γ, hγ⟩ := DirectSum.mem_summand.mp hy
    exact ⟨γ, by rw [DirectSum.lof_eq_of]; exact hγ⟩
  have hvc : (virtualFundamentalClass F n β).classes ∈
      DirectSum.summand ℚ (fun d => rationalChowGroup
        (StackOver.X (stableMapDMRealization F n β)) d) (gwVirtualDimension F n β) := by
    let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
    letI : SmoothOfRelativeDimension hd.choose F.structureMap := hd.choose_spec
    have hvd := Stack.gwVirtualDimension_eq F hd.choose n β
    have hsupp := virtualFundamentalClass_expectedSupport F n β
    refine DirectSum.mem_summand.mpr
      ⟨(virtualFundamentalClass F n β).classes (gwVirtualDimension F n β), ?_⟩
    apply DirectSum.ext
    intro k
    by_cases hk : k = gwVirtualDimension F n β
    · subst hk
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hk]
      rw [hvd] at hk
      exact (hsupp k hk).symm
  have hlist : ∀ (l : List (Fin n)) (m : ℤ)
      (γ : rationalChowGroup (stableMapDMRealization F n β).X m),
      ((l.map fun i => stableMapPsiPowerTotal F n β i (b i)).prod)
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d) m γ) ∈
      DirectSum.summand ℚ (fun d => rationalChowGroup (stableMapDMRealization F n β).X d)
        (m - ((l.map b).sum : ℤ)) := by
    intro l
    induction l with
    | nil =>
        intro m γ
        simpa using lof_mem m γ
    | cons i l ih =>
        intro m γ
        simp only [List.map_cons, List.sum_cons, List.prod_cons]
        rw [mul_apply_eq_comp]
        obtain ⟨γ', hγ'⟩ := mem_lof (ih m γ)
        rw [← hγ', stableMapPsiPowerTotal_lof]
        rw [show m - ((b i + (l.map b).sum : ℕ) : ℤ)
            = m - ((l.map b).sum : ℤ) - (b i : ℤ) by push_cast; ring]
        exact lof_mem _ _
  have hBC : BC F n β b ∈
      Homog F n β (gwVirtualDimension F n β - (∑ t, b t : ℕ)) := by
    obtain ⟨γ₀, hγ₀⟩ := mem_lof hvc
    have hmem := hlist (List.finRange n) (gwVirtualDimension F n β) γ₀
    rw [hγ₀] at hmem
    have hsum : ((List.finRange n).map b).sum = ∑ t, b t := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
    rw [hsum] at hmem
    exact hmem
  have key : ∀ (i h : ℕ), ((Tw n β W hW V h).coeff i).val (BC F n β b) ∈
      Homog F n β (gwVirtualDimension F n β - (∑ t, b t : ℕ) - h) := by
    intro i
    induction i with
    | zero =>
        intro h
        rw [qrrFlowTwistingOperationTotal_coeff_zero]
        by_cases hh : h = 0
        · subst hh
          rw [if_pos rfl]
          simpa using hBC
        · rw [if_neg hh]
          simp
    | succ r ih =>
        intro h
        have hrec := qrrFlowGRRTwistRecurrence n β hW V r h (BC F n β b)
        have hRHS : (∑ α : W, ∑ k ∈ Finset.Icc 1 h,
            ((-1 : ℚ) ^ k * ((k-1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k) •
              stableMapIndexChernCharacterTotal n β
                ((normalChartEtaleModule F.scheme).obj (V α).obj)
                (HodgeAtoms.SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree
                  F.scheme (V α)) k
                (((Tw n β W hW V (h-k)).coeff r).val (BC F n β b))) ∈
            Homog F n β (gwVirtualDimension F n β - (∑ t, b t : ℕ) - h) := by
          apply Submodule.sum_mem
          intro α _
          apply Submodule.sum_mem
          intro k hk
          rw [Finset.mem_Icc] at hk
          obtain ⟨γ, hγ⟩ := mem_lof (ih (h-k))
          rw [← hγ, stableMapIndexChernCharacterTotal_lof]
          have hk' : (k : ℤ) ≤ (h : ℤ) := by exact_mod_cast hk.2
          rw [show gwVirtualDimension F n β - (∑ t, b t : ℕ) - (h : ℤ)
              = gwVirtualDimension F n β - (∑ t, b t : ℕ) - ((h-k : ℕ) : ℤ) - (k : ℤ) by omega]
          exact Submodule.smul_mem _ _ (lof_mem _ _)
        have hne : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hz : ((Tw n β W hW V h).coeff (r+1)).val (BC F n β b)
            = (((r + 1 : ℕ) : ℚ))⁻¹ • ((((r + 1 : ℕ) : ℚ)) •
                (((Tw n β W hW V h).coeff (r+1)).val (BC F n β b))) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hz, hrec]
        exact Submodule.smul_mem _ _ hRHS
  exact key i h

end HodgeAtoms

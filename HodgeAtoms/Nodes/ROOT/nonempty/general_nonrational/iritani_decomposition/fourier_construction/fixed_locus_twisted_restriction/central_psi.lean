module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_cap_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_push.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.def.qrr_flow.grr.dualizing_powers.psi
import HodgeAtoms.Nodes.def.qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack SchemeEtaleZariski

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The ordered product of localized cotangent caps on a central lift gives the lift of the ordinary descendant class. -/
theorem bigJFixed_central_psi (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
    (p : StackOver.Hom (stableMapDMRealization F n β) (Base(H)))
    (hp : IsProperMorphismDMStacks (stableMapDMRealization_dm F n β) hH p)
    (B : Fin n → StackFiniteLocallyFreeModule (Base(H)).X)
    (hB : ∀ i z t, ((B i).pullback z).rank t = 1)
    (e : ∀ i, stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (B i)) ≅
      stableMapPsiPowerCotangentModule F n β (stableMapDMRealization_dm F n β).1
        (chosenStableMapMarkedCotangentPresentation F n β (stableMapDMRealization_dm F n β).1) i)
    (b : Fin n → ℕ) :
    let M := stableMapDMRealization F n β
    let hM := stableMapDMRealization_dm F n β
    let X := trivialEquivariantDMStack H hH 1
    let π := (trivialActionQuotientProjection Tgrp H desc hd).left
    let L := fun d (y : rationalChowGroup M.X d) =>
      localizedHomogeneousChowClass X d (trivialEquivariantChowLift 1 H hH hd d
        (chowProperPushforward ℂ d hM hH p hp y))
    let D := gwVirtualDimension F n β
    let m := D - ∑ i, (b i : ℤ)
    let descendant : rationalChowGroup M.X m :=
      DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) m
        (((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup M.X d) D (virtualFundamentalClass F n β D)))
    (List.ofFn fun i => localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (B i)) 1 ^ b i).prod
      (L D (virtualFundamentalClass F n β D)) = L m descendant := by
  intro M hM X π L D m descendant
  let cot := chosenStableMapMarkedCotangentPresentation F n β hM.1
  let cap := fun i => localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback π (B i)) 1
  let lof := fun d => DirectSum.lof ℚ ℤ (fun j => rationalChowGroup M.X j) d
  have powers (i : Fin n) (k : ℕ) (v : ℤ) (y : rationalChowGroup M.X v) :
      ∃ (w : ℤ) (z : rationalChowGroup M.X w), w = v - k ∧
        stableMapPsiPowerTotal F n β i k (lof v y) = lof w z ∧
        (cap i ^ k) (L v y) = L w z := by
    rw [stableMapPsiPowerTotal_eq_line]
    induction k with
    | zero => exact ⟨v,y,by simp,by rw [pow_zero, one_apply_eq_self],by rw [pow_zero, one_apply_eq_self]⟩
    | succ k ih =>
      obtain ⟨w,z,hw,hz,hl⟩ := ih
      let G := stackFiniteLocallyFree_pullback p.left (B i)
      have hg := stackFiniteLocallyFree_pullback_rank p.left (B i) 1 (hB i)
      let z' := chernOperationsDMStacks M hM G 1 hg 1 w z
      refine ⟨w-1,z',by omega,?_,?_⟩
      · rw [pow_succ', mul_apply_eq_comp, hz]
        exact (qrrFlowGRRLineTotal_lof hM _ _ w z).trans
          (congrArg (lof (w-1)) (chernOperationsDMStacks_rank_one M hM G hg
            (stableMapPsiPowerCotangentModule F n β hM.1 cot i) (e i) w z).1.symm)
      · rw [pow_succ', mul_apply_eq_comp, hl]
        exact bigJFixed_localized_cap_lift H hH hd hM p hp (B i) G 1 (hB i) hg (Iso.refl _) 1 rfl z z' rfl
  let V := virtualFundamentalClass F n β D
  have step (l : List (Fin n)) :
      ∃ (v : ℤ) (y : rationalChowGroup M.X v), v = D - (l.map fun i => (b i : ℤ)).sum ∧
        (l.map fun i => stableMapPsiPowerTotal F n β i (b i)).prod (lof D V) = lof v y ∧
        (l.map fun i => cap i ^ b i).prod (L D V) = L v y := by
    induction l with
    | nil => exact ⟨D,V,by simp,rfl,rfl⟩
    | cons i l ih =>
      obtain ⟨v,y,hv,hy,hl⟩ := ih
      obtain ⟨w,z,hw,hz,hc⟩ := powers i (b i) v y
      refine ⟨w,z,?_,?_,?_⟩
      · rw [List.map_cons, List.sum_cons]; omega
      · rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, hy]; exact hz
      · rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, hl]; exact hc
  obtain ⟨v,y,hv,hy,hl⟩ := step (List.finRange n)
  rw [← List.ofFn_eq_map, List.sum_ofFn] at hv
  change v = m at hv
  subst v
  have h : descendant = y := by
    unfold descendant
    rw [hy]
    exact (DirectSum.component.of ℚ m m y).trans (by simp)
  rw [List.ofFn_eq_map,h]
  exact hl

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_null
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_operator
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_dimension
import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_degree.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_eval.api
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

theorem qrrFlowGRRCutExpansion (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (k : Fin n → ℕ) (q : ℕ)
    (α : W) (r s l m c : ℕ) (S : Finset (Fin n)) (δ γ : H₂(F))
    (hδ : δ ≠ 0 ∨ 3 ≤ S.card+1) (hγ : γ ≠ 0 ∨ 3 ≤ Sᶜ.card+2)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (g : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = g) (hV : ∀ x, (V α).rank x = g)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj (V α).obj)
    (z : CH[stableMapDMRealization F (n+1) (δ+γ)])
    (hz : qrrFlowGRRBoundaryCycle F (δ+γ) δ γ S E g hr l m c z) :
    letI : ∀ N, AlgebraicGeometry.IsIntegral (schemePower F.over N).left :=
      fun N => (schemePower_projective_integral F N).1
    letI : ∀ N, IsLocallyNoetherian (schemePower F.over N).left :=
      fun N => (schemePower_projective_integral F N).2.1
    letI : ∀ N, IsProjective (schemePower F.over N).hom :=
      fun N => (schemePower_projective_integral F N).2.2.1
    letI : ∀ N, LocallyOfFiniteType ((schemePower F.over N).left ↘ Spec (.of ℂ)) :=
      fun N => (schemePower_projective_integral F N).2.2.2.1
    let P := fun N => TopCat.of (ComplexPoint (schemePower F.over N))
    let pair := fun (N : ℕ) (k : ℤ)
        (z : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower F.over N).left k))
        (c : Fin N → CohomologyRing F) =>
      totalMixedKroneckerPairing ℂ (P N) (externalCupProduct ℂ N (Stack.schemePowerProjTop F.over N) c)
        (projectiveCycleClassTotal (schemePower F.over N) k z)
    let D := TopologicalSpace.dim F.over.left
    let L := Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m
    let R := Fin.cons (α := fun _ => ℕ) c (Fin.snoc (α := fun _ => ℕ)
          (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q)
    let dl := fun h : ℕ => gwVirtualDimension F (S.card+1) δ - (∑ t, L t : ℕ) - h
    let dr := fun v h : ℕ => gwVirtualDimension F (Sᶜ.card+2) γ - (∑ t, R t : ℕ) - h - l - v
    ∃ (x : ℕ → ∀ h, TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower F.over (S.card+1)).left (dl h)))
      (y : ℕ → ∀ v, ℕ → ∀ h, TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower F.over (Sᶜ.card+2)).left (dr v h))),
    (∀ i h a, pair _ _ (x i h) a = qrrFlowGRRBranchValue F hW V _ δ L a i h) ∧
    (∀ u v i h t a, pair _ _ (y u v i h) (Fin.cons (α := fun _ => CohomologyRing F) t a) =
      qrrFlowGRRBranchValue F hW V _ γ R (Fin.cons (α := fun _ => CohomologyRing F)
        (bundleChernCharacter F (V α) l * (((twistExponent F V)^u).coeff v * t)) a) i h) ∧
    ∀ a, qrrFlowVirtualPairing F (n+1) (δ+γ) (Fin.snoc (α := fun _ => ℕ) k q) a (s+(l+m+c+1))
      ((qrrFlowTwistingOperationTotal (n+1) (δ+γ) W hW V s).coeff r).val z =
      ∑ u ∈ Finset.range (D+1), ∑ v ∈ Finset.range (D+1),
        if u ≤ r ∧ v ≤ s then
          ((-1 : ℂ)^u * (u.factorial : ℂ)⁻¹) *
            ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
              pair _ _ (qrrFlowGRRCutProduct F S _ _ (x i h) (y u v (r-u-i) (s-v-h))) a
        else 0 := by
  intro P pair D L R dl dr
  letI : ∀ N, AlgebraicGeometry.IsIntegral (schemePower F.over N).left :=
    fun N => (schemePower_projective_integral F N).1
  letI : ∀ N, IsLocallyNoetherian (schemePower F.over N).left :=
    fun N => (schemePower_projective_integral F N).2.1
  letI : ∀ N, IsProjective (schemePower F.over N).hom :=
    fun N => (schemePower_projective_integral F N).2.2.1
  letI : ∀ N, LocallyOfFiniteType ((schemePower F.over N).left ↘ Spec (.of ℂ)) :=
    fun N => (schemePower_projective_integral F N).2.2.2.1
  let x := BC F _ δ L
  let y := NC F (Sᶜ.card+2) γ 0 E g hr l (BC F _ γ R)
  let N := NW F (Sᶜ.card+2) γ 0 V
  let X := fun i h : ℕ => ((Tw (S.card+1) δ W hW V h).coeff i).val
  let Y := fun i h : ℕ => ((Tw (Sᶜ.card+2) γ W hW V h).coeff i).val
  let Z := fun i h : ℕ => ((Tw (n+1) (δ+γ) W hW V h).coeff i).val
  let U := fun i h => EI F (S.card+1) δ (dl h) (X i h x)
  let J := fun u v i h => EI F (Sᶜ.card+2) γ (dr v h) (Y i h (NP N y u v))
  obtain ⟨hN,hdeg,he⟩ := qrrFlowGRRNodeEval F hW V (Sᶜ.card+1) γ R α l E g hr hV e
  have hj : ∀ u v i h t a, pair _ _ (J u v i h) (Fin.cons (α := fun _ => CohomologyRing F) t a) =
      qrrFlowGRRBranchValue F hW V _ γ R (Fin.cons (α := fun _ => CohomologyRing F)
        (bundleChernCharacter F (V α) l * (((twistExponent F V)^u).coeff v * t)) a) i h := by
    intro u v i h t a
    exact (qrrFlowGRREvalImage_pair F _ γ _ _ _).trans (he u v i h t a)
  refine ⟨U,J,?_,hj,?_⟩
  · intro i h a
    rw [qrrFlowGRRBranchTest]
    exact qrrFlowGRREvalImage_pair F _ δ _ _ _
  intro a
  obtain ⟨K,hinit,hK,himage⟩ := qrrFlowGRRMatchOperator F V n k q l m c S δ γ hδ hγ E g hr z hz
  obtain ⟨hx,hx0⟩ := qrrFlowGRRTwistEquation (S.card+1) δ V hW
  obtain ⟨hy,hy0⟩ := qrrFlowGRRTwistEquation (Sᶜ.card+2) γ V hW
  obtain ⟨ht,ht0⟩ := qrrFlowGRRTwistEquation (n+1) (δ+γ) V hW
  obtain ⟨hd,hd0⟩ := qrrFlowGRRNodeRecurrence N y
  let coeff := fun u : ℕ => (-1 : ℚ)^u * (u.factorial : ℚ)⁻¹
  have flow := qrrFlowGRRMatchedFlow K x y (Idx _ δ V) (Idx _ γ V) N (Idx _ (δ+γ) V)
    X Y (fun u v => coeff u • NP N y u v) Z hK hN hx hy hd ht hx0 hy0 hd0 ht0 r s
  let b := Fin.snoc (α := fun _ => ℕ) k q
  let w := gwVirtualDimension F (n+1) (δ+γ) - ∑ i, (b i : ℤ) - ((s+(l+m+c+1) : ℕ) : ℤ)
  let f := fun u v : ℕ => ((-1 : ℂ)^u * (u.factorial : ℂ)⁻¹) *
    ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
      pair _ _ (qrrFlowGRRCutProduct F S _ _ (U i h) (J u v (r-u-i) (s-v-h))) a
  refine Eq.trans ?_ (qrrFlowGRRTruncate r s D f ?_)
  · rw [qrrFlowVirtualPairing_eval, hinit]
    change qrrFlowEvaluationPairing F _ _ a w (Z r s (K x y)) = _
    rw [flow, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    unfold f
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hw : w = dl h + dr v (s-v-h) - (D : ℤ) :=
      qrrFlowGRRDimension F n k q l m c S δ γ s v h (by
        simp only [Finset.mem_range] at hv hh
        omega)
    have hi := himage (dl h) (dr v (s-v-h)) (X i h x) (Y (r-u-i) (s-v-h) (NP N y u v))
      (qrrFlowGRRBranchDegree F hW V _ δ L i h) (hdeg u v (r-u-i) (s-v-h))
    rw [map_smul, map_smul, map_smul, hw, ← qrrFlowGRREvalImage_pair, hi, Rat.smul_def]
    simp only [coeff, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast]
    rfl
  · intro u v huv
    have hzero := qrrFlowGRRCutBound F V u v huv
    unfold f
    suffices (∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
        pair _ _ (qrrFlowGRRCutProduct F S _ _ (U i h) (J u v (r-u-i) (s-v-h))) a) = 0 by
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h _ => ?_
    refine qrrFlowGRRCutNull F n S _ _ (U i h) (J u v (r-u-i) (s-v-h)) ?_ a
    intro t b'
    refine (hj u v (r-u-i) (s-v-h) t b').trans (Eq.trans ?_ (hj u v (r-u-i) (s-v-h) 0 b').symm)
    rw [hzero, zero_mul, zero_mul]

end HodgeAtoms

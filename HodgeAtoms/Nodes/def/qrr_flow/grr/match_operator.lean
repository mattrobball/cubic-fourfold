module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_initial
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_image
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_single
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_transport.api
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

theorem qrrFlowGRRMatchOperator (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (k : Fin n → ℕ) (q : ℕ)
    (l m c : ℕ) (S : Finset (Fin n)) (δ γ : H₂(F))
    (hδ : δ ≠ 0 ∨ 3 ≤ S.card+1) (hγ : γ ≠ 0 ∨ 3 ≤ Sᶜ.card+2)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (g : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = g)
    (z : CH[stableMapDMRealization F (n+1) (δ+γ)])
    (hz : qrrFlowGRRBoundaryCycle F (δ+γ) δ γ S E g hr l m c z) :
    letI : ∀ N, IsLocallyNoetherian (schemePower F.over N).left :=
      fun N => (schemePower_projective_integral F N).2.1
    let L := Fin.snoc (α := fun _ => ℕ) (fun i => k (S.orderEmbOfFin rfl i)) m
    let R := Fin.cons (α := fun _ => ℕ) c (Fin.snoc (α := fun _ => ℕ)
          (fun i => k (Sᶜ.orderEmbOfFin rfl i)) q)
    let A := SM F (S.card+1) δ
    let B := SM F (Sᶜ.card+2) γ
    let M := SM F (n+1) (δ+γ)
    let N := NW F (Sᶜ.card+2) γ 0 V
    let b := Fin.snoc (α := fun _ => ℕ) k q
    ∃ K : CH[A] →ₗ[ℚ] CH[B] →ₗ[ℚ] CH[M],
      ((List.finRange (n+1)).map fun i => stableMapPsiPowerTotal F (n+1) (δ+γ) i (b i)).prod z =
        K (BC F _ δ L) (NC F _ γ 0 E g hr l (BC F _ γ R)) ∧
      (∀ t, 0 < t → ∀ x y, Idx (n+1) (δ+γ) V t (K x y) =
        K (Idx (S.card+1) δ V t x) y + K x (Idx (Sᶜ.card+2) γ V t y) - K x (N t y)) ∧
      ∀ i j x y, x ∈ Homog F (S.card+1) δ i → y ∈ Homog F (Sᶜ.card+2) γ j →
        EI F _ (δ+γ) (i+j-(TopologicalSpace.dim F.over.left : ℤ)) (K x y) =
          qrrFlowGRRCutProduct F S i j (EI F _ δ i x) (EI F _ γ j y) := by
  intro L R A B M N b
  rw [qrrFlowGRRBoundaryCycle_eq] at hz
  obtain ⟨hA,hB,hM,P,hP,x,y,prod,hT,hW,test,ι,reg,hι,htest,hx,hy,p,hp,e,he,hf,hglue,hz⟩ := hz
  let hQ := twoFibreProduct_dmFiniteType hW hT hP ι test
  let D := TopologicalSpace.dim F.over.left
  let C := fun i j : ℤ => ((bigJFixed_chow_product hA hB hP x y prod i j).exists.choose).compr₂
    ((DirectSum.lof ℚ ℤ (fun m => rationalChowGroup M.X m) (i+j-(D : ℤ))).comp
      ((chowProperPushforward ℂ _ hQ hM p hp).comp (refinedGysin hW hT hP ι test D reg (i+j))))
  let K : CH[A] →ₗ[ℚ] CH[B] →ₗ[ℚ] CH[M] := DirectSum.toModule ℚ ℤ _ fun i =>
    (DirectSum.toModule ℚ ℤ _ fun j => (C i j).flip).flip
  have hK (i j : ℤ) (a : rationalChowGroup A.X i) (b : rationalChowGroup B.X j) :
      K (DirectSum.lof ℚ ℤ _ i a) (DirectSum.lof ℚ ℤ _ j b) = C i j a b := by
    simp only [K, DirectSum.toModule_lof, LinearMap.flip_apply]
    exact LinearMap.congr_fun (DirectSum.toModule_lof ℚ (φ := fun j => (C i j).flip) j b) a
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [hz]
    exact qrrFlowGRRMatchInitial F n S δ γ k q E g hr l m c hA hB hM P hP x y prod hT hW
      test ι reg p hp e he hf hglue K hK
  · exact qrrFlowGRRMatchIndex F V n S δ γ K fun w =>
      qrrFlowGRRMatchSingle F n S δ γ hδ hγ (V w) hA hB hM P hP x y prod hT hW
        test ι reg p hp e he hf hglue K hK
  · intro i j a b' ha hb
    obtain ⟨α,rfl⟩ := DirectSum.mem_summand.mp ha
    obtain ⟨η,rfl⟩ := DirectSum.mem_summand.mp hb
    refine (congrArg (EI F (n+1) (δ+γ) (i+j-(D : ℤ))) (hK i j α η)).trans ?_
    exact qrrFlowGRRMatchImage F n S δ γ hA hB hM P hP x y prod hT hW test ι reg hι htest
      hx hy p hp e he hf hglue i j α η

end HodgeAtoms

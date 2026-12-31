module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_expansion
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_pairing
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

theorem qrrFlowGRRExchange {I : Type} [Fintype I] (σ : ℤ) (eta : I → ℤ)
    (D r s : ℕ) (Z : ℕ → ℕ → ℕ → ℕ → I → ℂ) :
    (∑ u ∈ Finset.range (D+1), ∑ v ∈ Finset.range (D+1),
       if u ≤ r ∧ v ≤ s then
         ((-1 : ℂ)^u * (u.factorial : ℂ)⁻¹) *
           ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1),
             σ • ∑ e, eta e • Z u v i h e
       else 0) =
    σ • ∑ e, eta e •
      ∑ u ∈ Finset.range (D+1), ∑ v ∈ Finset.range (D+1),
        if u ≤ r ∧ v ≤ s then
          ((-1 : ℂ)^u * (u.factorial : ℂ)⁻¹) *
            ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1), Z u v i h e
        else 0 := by
  let T : (I → ℂ) →ₗ[ℂ] ℂ :=
    σ • ∑ e, eta e • LinearMap.proj e
  have ht (f : I → ℂ) : T f = σ • ∑ e, eta e • f e := by
    simp [T, LinearMap.sum_apply]
  have H := map_sum T (fun u => ∑ v ∈ Finset.range (D+1),
        if u ≤ r ∧ v ≤ s then
          ((-1 : ℂ)^u * (u.factorial : ℂ)⁻¹) •
            ∑ i ∈ Finset.range (r-u+1), ∑ h ∈ Finset.range (s-v+1), Z u v i h
        else 0) (Finset.range (D+1))
  rw [ht] at H
  simp only [map_sum, apply_ite T, map_zero, map_smul] at H
  simp only [Finset.sum_apply, ite_apply, Pi.smul_apply, Pi.zero_apply,
    ht, smul_eq_mul] at H
  exact H.symm

theorem qrrFlowGRRBoundaryPairing (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (n : ℕ) (w : Fin n → I)
    (k : Fin n → ℕ) (o : I) (q : ℕ)
    (α : W) (r s l m c : ℕ) (S : Finset (Fin n)) (δ γ : H₂(F))
    (hδ : δ ≠ 0 ∨ 3 ≤ S.card+1) (hγ : γ ≠ 0 ∨ 3 ≤ Sᶜ.card+2)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (g : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = g) (hV : ∀ x, (V α).rank x = g)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj (V α).obj)
    (z : CH[stableMapDMRealization F (n+1) (δ+γ)])
    (hz : qrrFlowGRRBoundaryCycle F (δ+γ) δ γ S E g hr l m c z) :
    let b := (Fin.snoc (α := fun _ => ℕ) k q)
    let a := (Fin.snoc (α := fun _ => CohomologyRing F) (fun i => φ (w i)) (φ o))
    qrrFlowVirtualPairing F (n+1) (δ+γ) b a (s+(l+m+c+1))
      ((qrrFlowTwistingOperationTotal (n+1) (δ+γ) W hW V s).coeff r).val z =
        qrrFlowGRRBoundaryValue F hW V φ deg n w k o q α r s l m c S δ γ := by
  intro b a
  obtain ⟨x,y,hx,hy,H⟩ := qrrFlowGRRCutExpansion F hW V n k q α r s l m c S δ γ hδ hγ E g hr hV e z hz
  let f : Fin (n+1) → I := Fin.snoc (α := fun _ => I) w o
  have ha : ∀ t, a t ∈ DirectSum.summand ℂ (cohomologyPart F) (deg (f t)) := by
    intro t
    cases t using Fin.lastCases with
    | last => simpa only [a, f, Fin.snoc_last] using hφ o
    | cast t => simpa only [a, f, Fin.snoc_castSucc] using hφ (w t)
  have hc := fun i j => qrrFlowGRRCutPairing F n S i j φ deg hφ (deg ∘ f) a ha
  dsimp only [b]
  rw [H, qrrFlowGRRBoundaryValue_eq]
  dsimp only at hc hx hy ⊢
  simp only [hc, hx, hy, Function.comp_apply, f, a, Fin.snoc_castSucc, Fin.snoc_last]
  apply qrrFlowGRRExchange
end HodgeAtoms

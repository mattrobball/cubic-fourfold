module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_weights
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

/-- Extend a family of central weight bundles across all suffixes by
adjoining each projected arm. Ranks have common support, and the Euler
word at each cut is the product of the projected words in tail-first order. -/
theorem bigJFixed_suffix_weights {n : ℕ}
    (H : ∀ k : ℕ, (Fin k → Fin n) → FppfSliceStack S)
    (K : Fin n → FppfSliceStack S)
    (pD : ∀ k (e : Fin (k+1) → Fin n), StackInGroupoids.Hom (Base(H (k+1) e)).X
      (Base(H k (fun j => e j.succ))).X)
    (pK : ∀ k (e : Fin (k+1) → Fin n), StackInGroupoids.Hom (Base(H (k+1) e)).X
      (Base(K (e 0))).X)
    (C : ∀ e, Wts(H 0 e)) (B : ∀ j, Wts(K j))
    (s : Idx → ℕ) (r : Fin n → Idx → ℕ)
    (hC : ∀ e i x, ∀ t : x.base, ((C e i).pullback x).rank t = s i)
    (hB : ∀ j i x, ∀ t : x.base, ((B j i).pullback x).rank t = r j i)
    (L : List Idx) (hs : ∀ i ∉ L, s i = 0) (hr : ∀ j i, i ∉ L → r j i = 0) :
    ∃ (W : ∀ k e, Wts(H k e)) (d : ∀ k : ℕ, (Fin k → Fin n) → Idx → ℕ),
      (∀ e, W 0 e = C e ∧ d 0 e = s) ∧
      (∀ k e i x, ∀ t : x.base, ((W k e i).pullback x).rank t = d k e i) ∧
      (∀ k e i, i ∉ L → d k e i = 0) ∧
      ∀ k (e : Fin (k+1) → Fin n),
        let h := fun j : Fin k => e j.succ
        let F := H (k+1) e
        let pd := fun i => PB(pD k e,W k h i)
        let pk := fun i => PB(pK k e,B (e 0) i)
        W (k+1) e = (fun i => stackFiniteLocallyFree_biprod (pd i) (pk i)) ∧
        d (k+1) e = (fun i => d k h i + r (e 0) i) ∧
        ∀ (hF : IsSeparatedDMFiniteType (Base(F))) {desc : _}
          (_hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
            (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc),
        let Z := trivialEquivariantDMStack F hF 1
        let π := (trivialActionQuotientProjection Tgrp F desc _hd).left
        let p := fun (list : List Idx) (V : Wts(F)) (ρ : Idx → ℕ) =>
          (list.map fun i => localizedEquivariantChowCap Z
            (characterWeightEulerFactor Z (PB(π,V i)) (ρ i)
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding) (-i)))).prod
        (∀ i, Nonempty (EtaleOf (W (k+1) e i) ≅ EtaleOf (pd i) ⊞ EtaleOf (pk i))) ∧
        ∀ list, p list (W (k+1) e) (d (k+1) e) = p list pd (d k h) * p list pk (r (e 0)) := by
  let W : ∀ k e, Wts(H k e) := Nat.rec (motive := fun k => ∀ e, Wts(H k e)) C
    (fun k tail e i => stackFiniteLocallyFree_biprod
      (PB(pD k e,tail (fun j => e j.succ) i)) (PB(pK k e,B (e 0) i)))
  let d : ∀ k : ℕ, (Fin k → Fin n) → Idx → ℕ :=
    Nat.rec (motive := fun k => (Fin k → Fin n) → Idx → ℕ) (fun _ => s)
      (fun k tail e i => tail (fun j => e j.succ) i + r (e 0) i)
  have rank : ∀ k e i x, ∀ t : x.base, ((W k e i).pullback x).rank t = d k e i := by
    intro k
    induction k with
    | zero => exact hC
    | succ k ih =>
      intro e i
      exact stackFiniteLocallyFree_biprod_rank _ _ _ _
        (stackFiniteLocallyFree_pullback_rank (pD k e) _ _ (ih _ i))
        (stackFiniteLocallyFree_pullback_rank (pK k e) _ _ (hB _ i))
  refine ⟨W,d,fun _ => ⟨rfl,rfl⟩,rank,?_,?_⟩
  · intro k
    induction k with
    | zero => exact fun _ => hs
    | succ k ih =>
      intro e i hi
      exact (congrArg₂ (· + ·) (ih (fun j => e j.succ) i hi) (hr (e 0) i hi)).trans (Nat.zero_add _)
  · intro k e h F pd pk
    refine ⟨rfl,rfl,?_⟩
    intro hF desc hd
    exact (bigJFixed_split_weights F hF hd pd pk (d k h) (r (e 0))
      (fun i => stackFiniteLocallyFree_pullback_rank (pD k e) _ _ (rank k h i))
      (fun i => stackFiniteLocallyFree_pullback_rank (pK k e) _ _ (hB (e 0) i))).2
end HodgeAtoms

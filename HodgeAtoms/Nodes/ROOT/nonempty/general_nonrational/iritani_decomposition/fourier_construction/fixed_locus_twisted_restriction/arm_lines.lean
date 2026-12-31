module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mark_twist
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

/-- Decompose all marked lines on one connected arm, with the outgoing
index and both cap formulas retained after passage to a common cover. -/
theorem bigJFixed_arm_lines (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    [ConnectedSpace (StackPoints (Base(G)).X)]
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) desc)
    (ρ : T' ⟶ T') (hρ : TauCeti.GroupScheme.IsIsogeny ρ) :
    let X : AffineEquivariantDMStack ℂ 1 := ⟨G, trivialCoherentAction (yonedaGrp.obj T') G.val, hG⟩
    let pull := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left
    let q := (stackActionQuotientForget T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).left
    let twist := fun V a => stackFiniteLocallyFree_tensor V (stackFiniteLocallyFree_pullback q
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm a))
    let eu := fun E a => localizedEquivariantChowCap X (characterWeightEulerFactor X (pull E) 1 a)
    ∀ {m : ℕ} (M : Fin (m+1) → StackFiniteLocallyFreeModule
        (stackActionQuotient T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).X),
    (∀ i y t, ((M i).pullback y).rank t = 1) →
    ¬ IsNilpotent (localizedEquivariantChernCap X (M (Fin.last m)) 1) →
    ∃ (B : Fin (m+1) → StackFiniteLocallyFreeModule (Base(G)).X) (a b : Fin (m+1) → Wt)
      (κ : Fin 1 →₀ ℤ),
      (∀ i y t, ((B i).pullback y).rank t = 1) ∧
      a (Fin.last m) ≠ 0 ∧ (∀ i, ρ ≫ ch (a i) = ch (b i)) ∧ b (Fin.last m) ≠ 0 ∧ κ ≠ 0 ∧
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ = b (Fin.last m) ∧
      (∀ i, Nonempty ((M i).carrier ≅ (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left (B i))
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm (a i)))).carrier)) ∧
      (∀ i y t, ((twist (pull (B i)) (b i)).pullback y).rank t = 1) ∧
      (∀ i, localizedEquivariantChernCap X (M i) 1 = eu (B i) (a i)) ∧
      ∀ i, localizedEquivariantChernCap X (twist (pull (B i)) (b i)) 1 = eu (B i) (b i) := by
  intro X pull q twist eu m M rank hn
  choose B a b hr nz he iso ht ca cb using fun i => bigJFixed_mark_twist G hG hd ρ hρ (M i) (rank i)
  let l := Fin.last m
  obtain ⟨ha,hb⟩ := nz l hn
  let κ := Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (b l)
  have hκ : Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ = b l := by
    apply Finsupp.ext
    rintro ⟨j⟩
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding j) = _
    rw [Finsupp.embDomain_apply_self]
    exact Finsupp.embDomain_apply_self Equiv.ulift.toEmbedding (b l) (ULift.up j)
  have hk : κ ≠ 0 := fun h => hb (hκ.symm.trans (by rw [h]; simp))
  exact ⟨B,a,b,κ,hr,ha,he,hb,hk,hκ,iso,ht,ca,cb⟩
end HodgeAtoms

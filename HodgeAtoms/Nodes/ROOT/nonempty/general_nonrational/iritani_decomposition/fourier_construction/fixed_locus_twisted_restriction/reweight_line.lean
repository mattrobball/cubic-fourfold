module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_twist
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

/-- Reweight a line, retaining the original decomposition and the untwisted
carrier in the zero case. -/
theorem bigJFixed_reweight_line (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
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
    ∀ (M : StackFiniteLocallyFreeModule (stackActionQuotient T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).X),
    (∀ y t, (M.pullback y).rank t = 1) →
    ∃ (B : StackFiniteLocallyFreeModule (Base(G)).X) (a b : Wt),
      (∀ y t, (B.pullback y).rank t = 1) ∧
      (b = 0 → a = 0 ∧ Nonempty (M.carrier ≅ (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left B).carrier)) ∧
      ρ ≫ ch a = ch b ∧
      Nonempty (M.carrier ≅ (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left B)
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm a))).carrier) ∧
      ∃ L : StackFiniteLocallyFreeModule (stackActionQuotient T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).X,
      L = twist (pull B) b ∧
      (∀ y t, (L.pullback y).rank t = 1) ∧
      localizedEquivariantChernCap X M 1 = eu B a ∧
      localizedEquivariantChernCap X L 1 = eu B b := by
  intro X pull q twist eu M hM
  obtain ⟨B,a,hB,hzero,⟨e⟩⟩ := bigJFixed_line_decomposition ℂ G hG hd M hM
  obtain ⟨b,hb⟩ := bigJFixed_cap_character ρ hρ a
  have hV := stackFiniteLocallyFree_pullback_rank (trivialActionQuotientProjection T' G desc hd).left B 1 hB
  have hr (i : Wt) := stackFiniteLocallyFree_tensor_rank_one
    (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left B)
    _ 1 hV (stackFiniteLocallyFree_pullback_rank
      (stackActionQuotientForget T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm i)
      1 (fun y t => torusCharacterLine_rank i y t))
  have eq := localizedEquivariantChernCap_eq_of_carrierIso
    (⟨G, trivialCoherentAction (yonedaGrp.obj T') G.val, hG⟩ : AffineEquivariantDMStack ℂ 1)
    M _ 1 hM (hr a) e 1
  have ht (i : Wt) := localizedEquivariantChernCap_tensor_line_character
    (⟨G, trivialCoherentAction (yonedaGrp.obj T') G.val, hG⟩ : AffineEquivariantDMStack ℂ 1)
    _ 1 hV i
  refine ⟨B,a,b,hB,?_,hb,⟨e⟩,_,rfl,hr b,eq.trans (ht a),ht b⟩
  intro hz
  have ha : a = 0 := by
    by_contra hn
    exact bigJFixed_isogeny_nonzero ρ hρ hn hb hz
  exact ⟨ha,hzero ha⟩
end HodgeAtoms.Stack

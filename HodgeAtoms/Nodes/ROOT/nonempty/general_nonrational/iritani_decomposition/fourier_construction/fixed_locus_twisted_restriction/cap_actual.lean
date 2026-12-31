module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_twist
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry
set_option quotPrecheck false
variable (K : Type) [Field K]
local notation "S" => Spec (CommRingCat.of K)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial K
local notation "T'" => TauCeti.SplitTorus.groupScheme K (ULift (Fin 1))

local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := K)

/-- A marked quotient line admits a rank-one reweighting over the same
ordinary line, with both Chern caps expressed by paired Euler factors. -/
theorem bigJFixed_cap_actual (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    [ConnectedSpace (StackPoints (Base(G)).X)]
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) desc)
    (R : Wt → Wt → Prop) (hR : ∀ a, ∃ b, R a b) :
    let X : AffineEquivariantDMStack K 1 := ⟨G, trivialCoherentAction (yonedaGrp.obj T') G.val, hG⟩
    let pull := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left
    let q := (stackActionQuotientForget T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).left
    let twist := fun V a => stackFiniteLocallyFree_tensor V (stackFiniteLocallyFree_pullback q
      (torusCharacterLine (splitTorusOverSpecIso K (ULift.{0} (Fin 1))).symm a))
    let eu := fun E a => localizedEquivariantChowCap X (characterWeightEulerFactor X (pull E) 1 a)
    ∀ (M : StackFiniteLocallyFreeModule (stackActionQuotient T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).X),
    (∀ y t, (M.pullback y).rank t = 1) →
    ∃ (B : StackFiniteLocallyFreeModule (Base(G)).X) (a b : Wt),
      (∀ y t, (B.pullback y).rank t = 1) ∧ R a b ∧
      Nonempty (M.carrier ≅ (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left B)
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).left
          (torusCharacterLine (splitTorusOverSpecIso K (ULift.{0} (Fin 1))).symm a))).carrier) ∧
      (∀ y t, ((twist (pull B) b).pullback y).rank t = 1) ∧
      localizedEquivariantChernCap X M 1 = eu B a ∧
      localizedEquivariantChernCap X (twist (pull B) b) 1 = eu B b := by
  intro X pull q twist eu M hM
  obtain ⟨B,a,hB,_,⟨e⟩⟩ := bigJFixed_line_decomposition K G hG hd M hM
  obtain ⟨b,hb⟩ := hR a
  have hV := stackFiniteLocallyFree_pullback_rank (trivialActionQuotientProjection T' G desc hd).left B 1 hB
  have hr (i : Wt) := stackFiniteLocallyFree_tensor_rank_one
    (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left B)
    _ 1 hV (stackFiniteLocallyFree_pullback_rank
      (stackActionQuotientForget T' G (trivialCoherentAction (yonedaGrp.obj T') G.val)).left
      (torusCharacterLine (splitTorusOverSpecIso K (ULift.{0} (Fin 1))).symm i)
      1 (fun y t => torusCharacterLine_rank i y t))
  have eq := localizedEquivariantChernCap_eq_of_carrierIso
    (⟨G, trivialCoherentAction (yonedaGrp.obj T') G.val, hG⟩ : AffineEquivariantDMStack K 1)
    M _ 1 hM (hr a) e 1
  have ht (i : Wt) := localizedEquivariantChernCap_tensor_line_character
    (⟨G, trivialCoherentAction (yonedaGrp.obj T') G.val, hG⟩ : AffineEquivariantDMStack K 1)
    _ 1 hV i
  exact ⟨B,a,b,hB,hb,⟨e⟩,hr b,eq.trans (ht a),ht b⟩

end HodgeAtoms

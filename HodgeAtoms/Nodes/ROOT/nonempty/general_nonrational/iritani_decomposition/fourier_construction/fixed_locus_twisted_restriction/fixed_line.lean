module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.pullback_chernClass_isNilpotent
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option quotPrecheck false
local notation "Tor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The cap identities for a line on an action quotient presented as the
character twist of an ordinary line. The ordinary factor is retained to
compute normalized moments. -/
abbrev BigJFixedMovingCap {k : Type u} [Field k] {r : ℕ}
    (G : AffineEquivariantDMStack k r)
    (V M : StackFiniteLocallyFreeModule (stackActionQuotient (Tor k r) G.stack G.action).X) :
    Prop :=
    ∀ χ : ULift.{u} (Fin r) →₀ ℤ,
    let L := stackFiniteLocallyFree_pullback
      (stackActionQuotientForget (Tor k r) G.stack G.action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)
    (M.carrier ≅ (stackFiniteLocallyFree_tensor V L).carrier) →
    (∀ x, ∀ t : x.base, (V.pullback x).rank t = 1) ∧
    IsNilpotent (localizedEquivariantChernCap G V 1) ∧
    localizedEquivariantChernCap G M 1 =
      localizedEquivariantChernCap G (stackFiniteLocallyFree_tensor V L) 1

private theorem bigJFixed_line_cap_transport {k : Type u} [Field k] {r : ℕ}
    (G : AffineEquivariantDMStack k r) {Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (stackActionQuotient (Tor k r) G.stack G.action).X Z)
    (B : StackFiniteLocallyFreeModule Z)
    (hB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = 1)
    (M : StackFiniteLocallyFreeModule (stackActionQuotient (Tor k r) G.stack G.action).X)
    (hM : ∀ x, ∀ t : x.base, (M.pullback x).rank t = 1)
    (hn : IsNilpotent (localizedEquivariantChernCap G (stackFiniteLocallyFree_pullback p B) 1)) :
    let V := stackFiniteLocallyFree_pullback p B
    ((M.carrier ≅ V.carrier) → IsNilpotent (localizedEquivariantChernCap G M 1)) ∧
    BigJFixedMovingCap G V M := by
  intro V
  have hV : ∀ x, ∀ t : x.base, (V.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank p B 1 hB
  constructor
  · intro e
    rw [localizedEquivariantChernCap_eq_of_carrierIso G M V 1 hM hV e 1]
    exact hn
  unfold BigJFixedMovingCap
  intro χ L e
  have hL : ∀ x, ∀ t : x.base, (L.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank _
      (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ) 1
      (fun y s => torusCharacterLine_rank χ y s)
  exact ⟨hV, hn,
    localizedEquivariantChernCap_eq_of_carrierIso G M _ 1 hM
      (stackFiniteLocallyFree_tensor_rank_one V L 1 hV hL) e 1⟩

variable {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))

variable {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 (Tor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (Tor k r)) F.val) (𝟙 _) desc)
    (B : StackFiniteLocallyFreeModule (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (hB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = 1)

variable (M : StackFiniteLocallyFreeModule (stackActionQuotient (Tor k r) F
      (trivialCoherentAction (yonedaGrp.obj (Tor k r)) F.val)).X)
    (hM : ∀ x, ∀ t : x.base, (M.pullback x).rank t = 1)

include hB hM in
/-- A last-mark line identified with a line from the ordinary component
has nilpotent first Chern cap after character localization. -/
theorem bigJFixed_fixed_line (e : M.carrier ≅
    (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection (Tor k r) F desc hdesc).left B).carrier) :
    IsNilpotent (localizedEquivariantChernCap (⟨F, trivialCoherentAction (yonedaGrp.obj (Tor k r)) F.val, hF⟩ : AffineEquivariantDMStack k r) M 1) :=
  (bigJFixed_line_cap_transport (⟨F, trivialCoherentAction (yonedaGrp.obj (Tor k r)) F.val, hF⟩ : AffineEquivariantDMStack k r)
    (trivialActionQuotientProjection (Tor k r) F desc hdesc).left B hB M hM
    (pullback_chernClass_isNilpotent F hF hdesc B 1 hB 1 le_rfl
      (fun Y hY n => projProductHyperplanePullbackSurj_holds Y hY n))).1 e

include hB hM in
/-- For the moving last-mark line, retain the untwisted line and its
nilpotent cap for the normalized moment calculation. The cap of the
actual line agrees with the cap of the specified character twist. -/
theorem bigJFixed_moving_unit :
    BigJFixedMovingCap
      (⟨F, trivialCoherentAction (yonedaGrp.obj (Tor k r)) F.val, hF⟩ : AffineEquivariantDMStack k r)
      (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection (Tor k r) F desc hdesc).left B) M :=
  (bigJFixed_line_cap_transport (⟨F, trivialCoherentAction (yonedaGrp.obj (Tor k r)) F.val, hF⟩ : AffineEquivariantDMStack k r)
    (trivialActionQuotientProjection (Tor k r) F desc hdesc).left B hB M hM
    (pullback_chernClass_isNilpotent F hF hdesc B 1 hB 1 le_rfl
      (fun Y hY n => projProductHyperplanePullbackSurj_holds Y hY n))).2

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.movingWeightBundle_topChernCap_isUnit_of_surj
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "GTor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

variable {k : Type u} [Field k] {r : ℕ} (F : FppfSliceStack (Spec (CommRingCat.of k)))
  (hF : IsSeparatedDMFiniteType (OnBase F))

/-- The product over any list of nonzero characters acts bijectively.
This includes a common support padded with zero rank bundles. -/
theorem bigJFixed_weight_product_unit
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val) (𝟙 _) desc)
    (L : List (Fin r →₀ ℤ)) (hL : 0 ∉ L)
    (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (ρ : (Fin r →₀ ℤ) → ℕ) (hr : ∀ χ x, ∀ t : x.base, ((B χ).pullback x).rank t = ρ χ) :
    let X := trivialEquivariantDMStack F hF r
    let π := (trivialActionQuotientProjection (GTor k r) F desc hd).left
    Function.Bijective ⇑(L.map fun χ => localizedEquivariantChowCap X
      (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π (B χ)) (ρ χ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
          (-χ)))).prod := by
  intro X π
  have h := movingWeightBundle_topChernCap_isUnit_of_surj F hF hd L
    (fun χ hχ h0 => hL (h0 ▸ hχ)) (fun i => B i.val) (fun i => ρ i.val)
    (fun i => hr i.val) (fun Y hY n => projProductHyperplanePullbackSurj_holds Y hY n)
  have key := localizedEquivariantChernCap_movingWeightBundle X π L
    (fun i => B i.val) (fun i => ρ i.val) (fun i => hr i.val)
  rw [← localizedEquivariantChowCap_prod_list, ← List.prod_eq_foldr, List.map_map] at key
  apply (Module.End.isUnit_iff _).mp
  rw [← List.attach_map_subtype_val L, List.map_map]
  exact key ▸ h

end HodgeAtoms

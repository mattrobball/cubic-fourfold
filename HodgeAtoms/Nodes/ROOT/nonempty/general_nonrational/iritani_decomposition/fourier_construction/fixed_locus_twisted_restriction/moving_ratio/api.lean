module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.moving_weight_bundle_presentation
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap

public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.assembly
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The two ordered lists of weights can be different, as for adjacent
terms of a moving perfect complex. -/
theorem movingWeightEulerCap_commute {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X Z)
    (l l' : List (Fin r →₀ ℤ))
    (V : {χ // χ ∈ l} → StackFiniteLocallyFreeModule Z)
    (W : {χ // χ ∈ l'} → StackFiniteLocallyFreeModule Z)
    (a : {χ // χ ∈ l} → ℕ) (b : {χ // χ ∈ l'} → ℕ)
    (ha : ∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = a i)
    (hb : ∀ i x, ∀ t : x.base, ((W i).pullback x).rank t = b i) :
    Commute (movingWeightEulerCap X p l V a ha) (movingWeightEulerCap X p l' W b hb) := by
  rw [movingWeightEulerCap_eq, movingWeightEulerCap_eq]
  rw [← localizedEquivariantChowCap_prod_list, ← localizedEquivariantChowCap_prod_list,
    ← List.prod_eq_foldr, ← List.prod_eq_foldr]
  simp only [List.map_map, Function.comp_def]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
    (stackFiniteLocallyFree_pullback_rank p (V i) (a i) (ha i))
    (stackFiniteLocallyFree_pullback_rank p (W j) (b j) (hb j)) _ _ _ _

/-- To identify a proposed corrected cycle, cross multiply with the weight
caps of any two presentations of the given terms. This avoids transporting
inverses when passing to a presentation adapted to the nodes. -/
theorem bigJFixed_moving_ratio {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F))
    (π : StackInGroupoids.Hom (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
      (trivialEquivariantDMStack F hF r).stack (trivialEquivariantDMStack F hF r).action).X (OnBase F).X)
    (H₁ : DifferentialStackModules (OnBase F).X)
    (hH₁ : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H₁)
    (lin₁ : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      H₁)
    (H₀ : DifferentialStackModules (OnBase F).X)
    (hH₀ : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H₀)
    (lin₀ : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      H₀)
    (y x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r))
    (h : MovingWeightEulerRatio (trivialEquivariantDMStack F hF r) F hF.1 π
      H₁ hH₁ lin₁ H₀ hH₀ lin₀ y x)
    (N₁ : MovingWeightBundlePresentation r F hF.1 H₁ hH₁ lin₁)
    (N₀ : MovingWeightBundlePresentation r F hF.1 H₀ hH₀ lin₀) :
    let X := trivialEquivariantDMStack F hF r
    let e₁ := movingWeightEulerCapOfPresentation X F hF.1 H₁ hH₁ lin₁ π N₁
    let e₀ := movingWeightEulerCapOfPresentation X F hF.1 H₀ hH₀ lin₀ π N₀
    ∀ z, x = z ↔ e₀ z = e₁ y := by
  intro X e₁ e₀ z
  obtain ⟨M₁,M₀,h₀,_,t,ht,hx⟩ := h
  have h0 : movingWeightEulerCapOfPresentation X F hF.1 H₀ hH₀ lin₀ π M₀ = e₀ :=
    movingWeightEulerCap_independent_of_presentation hF M₀ N₀ π
  have h1 : movingWeightEulerCapOfPresentation X F hF.1 H₁ hH₁ lin₁ π M₁ = e₁ :=
    movingWeightEulerCap_independent_of_presentation hF M₁ N₁ π
  rw [h0] at ht h₀
  rw [h1] at hx
  have comm : Commute e₀ e₁ := movingWeightEulerCap_commute X π N₀.characters N₁.characters
    N₀.bundle N₁.bundle N₀.rank N₁.rank N₀.hasRank N₁.hasRank
  have eq : e₀ x = e₁ y := by
    rw [← ht, ← hx]
    exact DFunLike.congr_fun comm.eq t
  exact ⟨fun h => h ▸ eq, fun h => h₀.1 (eq.trans h.symm)⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_product_unit
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.factor
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.split_sum
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.bundle_dual
import TauCeti.Algebra.BigOperators.Group.List

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
variable {k : Type} [Field k] {r : ℕ}

set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X (characterWeightEulerFactor X E n χ)

/-- The Euler cap of the pullback of a sum of two bundles is the product of the two Euler caps. -/
theorem bigJFixed_split_factor (X : AffineEquivariantDMStack k r) {Y : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom (Quo[X]).X Y) (A B : StackFiniteLocallyFreeModule Y) (a b : ℕ)
    (hA : ∀ x, ∀ t : x.base, (A.pullback x).rank t = a)
    (hB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = b) (χ : ULift (Fin r) →₀ ℤ) :
    Eu[X, stackFiniteLocallyFree_pullback π (stackFiniteLocallyFree_biprod A B), a + b, χ] =
      Eu[X, stackFiniteLocallyFree_pullback π A, a, χ] *
        Eu[X, stackFiniteLocallyFree_pullback π B, b, χ] := by
  have rA := stackFiniteLocallyFree_pullback_rank π A a hA
  have rB := stackFiniteLocallyFree_pullback_rank π B b hB
  refine (congrArg (localizedEquivariantChowCap X) (characterWeightEulerFactor_eq_of_carrierIso X _
    (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback π A)
      (stackFiniteLocallyFree_pullback π B)) rfl
    (stackFiniteLocallyFree_pullback_biprod π A B) χ)).trans ?_
  exact localizedEquivariantChowCap_characterWeightEulerFactor_mul X _ _ _ a b rA
    (stackFiniteLocallyFree_biprod_rank _ _ a b rA rB) rB
    (fun _ _ => toEtale_biprod_shortExact _ _ _) χ

/-- The product of the Euler caps of a family of sums is the product of the two products. -/
theorem bigJFixed_split_product (X : AffineEquivariantDMStack k r) {Y : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom (Quo[X]).X Y) {I : Type}
    (B₁ B₀ : I → StackFiniteLocallyFreeModule Y) (c₁ c₀ : I → ℕ)
    (r₁ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
    (r₀ : ∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = c₀ i)
    (χ : I → ULift (Fin r) →₀ ℤ) (L : List I) :
    let p := fun (V : I → StackFiniteLocallyFreeModule Y) (ρ : I → ℕ) =>
      (L.map fun i => Eu[X, stackFiniteLocallyFree_pullback π (V i), ρ i, χ i]).prod
    p (fun i => stackFiniteLocallyFree_biprod (B₁ i) (B₀ i)) (fun i => c₁ i + c₀ i) =
      p B₁ c₁ * p B₀ c₀ := by
  intro p
  refine (congrArg List.prod (List.map_congr_left fun i _ =>
    bigJFixed_split_factor X π (B₁ i) (B₀ i) (c₁ i) (c₀ i) (r₁ i) (r₀ i) (χ i))).trans ?_
  exact List.prod_map_mul_of_pairwise_commute (List.pairwise_of_forall fun i j =>
    commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
      (stackFiniteLocallyFree_pullback_rank π (B₀ i) (c₀ i) (r₀ i))
      (stackFiniteLocallyFree_pullback_rank π (B₁ j) (c₁ j) (r₁ j)) _ _ _ _)

/-- On a stack with trivial torus action, the sums of the bundles of two families of weight bundles
have the sums of the ranks, restrict to the sums on the small étale site, and their Euler caps
multiply to the product of the Euler caps of the two families, over every list of characters. -/
theorem bigJFixed_split_weights (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (B₁ B₀ : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (c₁ c₀ : (Fin r →₀ ℤ) → ℕ)
    (r₁ : ∀ χ x, ∀ t : x.base, ((B₁ χ).pullback x).rank t = c₁ χ)
    (r₀ : ∀ χ x, ∀ t : x.base, ((B₀ χ).pullback x).rank t = c₀ χ) :
    let X := trivialEquivariantDMStack F hF r
    let π := (trivialActionQuotientProjection Tgrp F desc hd).left
    let p := fun (L : List (Fin r →₀ ℤ))
        (V : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (ρ : (Fin r →₀ ℤ) → ℕ) =>
      (L.map fun χ => Eu[X, stackFiniteLocallyFree_pullback π (V χ), ρ χ,
        Finsupp.embDomain (Equiv.ulift.symm.toEmbedding) (-χ)]).prod
    let B := fun χ => stackFiniteLocallyFree_biprod (B₁ χ) (B₀ χ)
    (∀ χ x, ∀ t : x.base, ((B χ).pullback x).rank t = c₁ χ + c₀ χ) ∧
      (∀ χ, Nonempty (EtaleOf (B χ) ≅ EtaleOf (B₁ χ) ⊞ EtaleOf (B₀ χ))) ∧
      ∀ L, p L B (fun χ => c₁ χ + c₀ χ) = p L B₁ c₁ * p L B₀ c₀ := by
  intro X π p B
  refine ⟨fun χ => stackFiniteLocallyFree_biprod_rank _ _ _ _ (r₁ χ) (r₀ χ), fun χ => ?_,
    fun L => bigJFixed_split_product X (Y := (OnBase F).X) π B₁ B₀ c₁ c₀ r₁ r₀ _ L⟩
  have := isIso_lift_toEtale_biprod (B₁ χ) (B₀ χ)
  exact ⟨@asIso _ _ _ _ _ this⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.assembly
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
variable {k : Type u} [Field k] {r : ℕ} {F : FppfSliceStack (Spec (CommRingCat.of k))}
  (hF : IsSeparatedDMFiniteType (OnBase F))


/-- On a connected stack the duals of all weight subsheaves of an equivariant bundle are realized
by bundles of constant rank, one for each character. -/
theorem exists_weightBundles [ConnectedSpace (StackPoints (OnBase F).X)]
    (H : DifferentialStackModules (OnBase F).X)
    (hLF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) H)
    (hH : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1) H) :
    ∃ (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (ρ : (Fin r →₀ ℤ) → ℕ),
      (∀ χ x, ∀ t : x.base, ((B χ).pullback x).rank t = ρ χ) ∧
        ∀ χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
          (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B χ)) ≅
            (moduleWeightSubsheaf r F hF.1 H hH lin (Multiplicative.ofAdd χ)).dual) := by
  have key (χ : Fin r →₀ ℤ) := by
    let N := moduleWeightSubsheaf r F hF.1 H hH lin (Multiplicative.ofAdd χ)
    have hN : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) N :=
      ((splitTorus_moduleWeightProjectors r F hF.1).2.2.2.2.2.1 H hLF hH lin).1
        (Multiplicative.ofAdd χ)
    have := HodgeAtoms.Stack.etaleSite_hasPullbacks (OnBase F).X.toSchPseudofunctor
    have : N.IsLocallyFree := hN.1
    have : N.IsFinitePresentation := hN.2
    have : ∀ A : AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor,
        HasSheafify ((etaleTopology (OnBase F).X.toSchPseudofunctor).over A)
          AddCommGrpCat.{u + 1} := fun A => by infer_instance
    have : ∀ A : AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor,
        ((etaleTopology (OnBase F).X.toSchPseudofunctor).over A).WEqualsLocallyBijective
          AddCommGrpCat.{u + 1} := fun A => by infer_instance
    have : ∀ (A : AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor) (W : Over A),
        HasSheafify (((etaleTopology (OnBase F).X.toSchPseudofunctor).over A).over W)
          AddCommGrpCat.{u + 1} :=
      fun A W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    have : ∀ (A : AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor) (W : Over A),
        (((etaleTopology (OnBase F).X.toSchPseudofunctor).over A).over W).WEqualsLocallyBijective
          AddCommGrpCat.{u + 1} := fun A W => by infer_instance
    exact exists_stackFiniteLocallyFreeModule_etaleIso_and_rank hF.1 N.dual
      (SheafOfModules.isFiniteLocallyFree_ihom_unit N)
  choose B ρ hρ hB using key
  exact ⟨B, ρ, hρ, hB⟩

/-- The moving Euler cap of a presentation is the product, over any complete finite list of
nonzero characters, of the weight Euler factors of bundles realizing the dual weight pieces. -/
theorem movingWeightEulerCapOfPresentation_eq_prod
    {H : DifferentialStackModules (OnBase F).X}
    {hH : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H}
    {lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1) H}
    (N : MovingWeightBundlePresentation r F hF.1 H hH lin)
    (π : StackInGroupoids.Hom (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
      (trivialEquivariantDMStack F hF r).stack (trivialEquivariantDMStack F hF r).action).X
        (OnBase F).X)
    (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (ρ : (Fin r →₀ ℤ) → ℕ)
    (hρ : ∀ χ x, ∀ t : x.base, ((B χ).pullback x).rank t = ρ χ)
    (hB : ∀ χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
      (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B χ)) ≅
        (moduleWeightSubsheaf r F hF.1 H hH lin (Multiplicative.ofAdd χ)).dual))
    (L : List (Fin r →₀ ℤ)) (hL : L.Nodup) (h₀ : 0 ∉ L)
    (hc : ∀ χ, χ ≠ 0 → χ ∉ L →
      Limits.IsZero (moduleWeightSubsheaf r F hF.1 H hH lin (Multiplicative.ofAdd χ))) :
    movingWeightEulerCapOfPresentation (trivialEquivariantDMStack F hF r) F hF.1 H hH lin π N =
      (L.map fun χ => localizedEquivariantChowCap (trivialEquivariantDMStack F hF r)
        (characterWeightEulerFactor (trivialEquivariantDMStack F hF r)
          (stackFiniteLocallyFree_pullback π (B χ)) (ρ χ)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
            (-χ)))).prod := by
  let N' : MovingWeightBundlePresentation r F hF.1 H hH lin :=
    { characters := L
      distinct := hL
      moving := h₀
      complete := hc
      bundle := fun χ => B χ.1
      realization := fun χ => (hB χ.1).some
      rank := fun χ => ρ χ.1
      hasRank := fun χ => hρ χ.1 }
  rw [movingWeightEulerCapOfPresentation_eq]
  refine (movingWeightEulerCap_independent_of_presentation hF N N' π).trans ?_
  rw [movingWeightEulerCap_eq, ← localizedEquivariantChowCap_prod_list, ← List.prod_eq_foldr,
    List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val L, List.map_map]
  rfl

end HodgeAtoms

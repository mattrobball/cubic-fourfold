module

public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.weightSubbundleComplex
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_virtual_normal
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.euler_correction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.weight_complex
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.weight_bundles
import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor.whitney.two_term
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.finite_weights
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_ratio.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

/-!
# Moving Euler ratios computed from the weight pieces
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- If `e₀ f₁ = f₀ e₁` for commuting endomorphisms `e₀` and `f₀`, and `x` is the unique solution of
`e₀ x = e₁ y`, then `f₁ y = f₀ x`. -/
theorem apply_eq_of_cross {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {e₀ e₁ f₀ f₁ : Module.End R M} (hc : e₀ * f₁ = f₀ * e₁) (h₀ : Commute e₀ f₀) {x y : M}
    (h : ∀ z, x = z ↔ e₀ z = e₁ y) : f₁ y = f₀ x := by
  have hx : e₀ x = e₁ y := (h x).mp rfl
  have hinj (a b : M) (hab : e₀ a = e₀ b) : a = b := by
    have e : x = x + (a - b) := (h _).mpr (by rw [map_add, map_sub, hab, sub_self, add_zero, hx])
    exact sub_eq_zero.mp (left_eq_add.mp e)
  refine hinj _ _ ?_
  calc e₀ (f₁ y) = f₀ (e₁ y) := LinearMap.congr_fun hc y
    _ = f₀ (e₀ x) := by rw [hx]
    _ = e₀ (f₀ x) := (LinearMap.congr_fun h₀.eq x).symm

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Qcoh[" F "," M "]" => (SheafOfModules.isQuasicoherent
  (TauCeti.SheafOfModules.ringCatSheaf
    (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) M
local notation "FLF[" F "," M "]" => SheafOfModules.isFiniteLocallyFree
  (TauCeti.SheafOfModules.ringCatSheaf
    (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) M
local notation "Lin[" k "," r "," F "," hF "," M "]" =>
  DmStackModuleLinearization (Spec (CommRingCat.of k))
    (splitTorusOver (Spec (CommRingCat.of k)) (ULift (Fin r))).X hF
    (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift (Fin r))) F)
    (groupSchemeActionProduct_isDeligneMumford
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift (Fin r))) (OnBase F) hF)
    (groupSchemeActionTriple_isDeligneMumford
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift (Fin r))) (OnBase F) hF) M

/-- A common list of weights computes the moving Euler ratio from any two-term
representatives of the weight pieces, using bundles realizing the duals of their terms. -/
theorem movingWeightEulerRatio_eq_prod_of_weightPieces {k : Type u} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    {E : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    {desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)}
    (V : EquivariantVectorBundlePresentation
      (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1) E desc)
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l))
    (π : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) (trivialEquivariantDMStack F hF r).stack
      (trivialEquivariantDMStack F hF r).action).X (OnBase F).X)
    (y x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r))
    (hr : MovingWeightEulerRatio (trivialEquivariantDMStack F hF r) F hF.1 π
      (V.complex.X (-1)) (V.quasicoherent (-1)) (V.lin (-1))
      (V.complex.X 0) (V.quasicoherent 0) (V.lin 0) y x)
    (L : List (Fin r →₀ ℤ)) (hL : L.Nodup) (h₀ : 0 ∉ L)
    (h₁V : ∀ χ, χ ≠ 0 → χ ∉ L → Limits.IsZero
      (moduleWeightSubsheaf r F hF.1 (V.complex.X (-1)) (V.quasicoherent (-1)) (V.lin (-1))
        (Multiplicative.ofAdd χ)))
    (h₀V : ∀ χ, χ ≠ 0 → χ ∉ L → Limits.IsZero
      (moduleWeightSubsheaf r F hF.1 (V.complex.X 0) (V.quasicoherent 0) (V.lin 0)
        (Multiplicative.ofAdd χ)))
    (B₁' B₀' : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (ρ₁' ρ₀' : (Fin r →₀ ℤ) → ℕ)
    (hρ₁' : ∀ χ x, ∀ t : x.base, ((B₁' χ).pullback x).rank t = ρ₁' χ)
    (hρ₀' : ∀ χ x, ∀ t : x.base, ((B₀' χ).pullback x).rank t = ρ₀' χ)
    (hD : ∀ χ : Fin r →₀ ℤ, χ ≠ 0 →
      ∃ D : CochainComplex (DifferentialStackModules (OnBase F).X) ℤ,
        D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧ FLF[F, (D.X (-1))] ∧ FLF[F, (D.X 0)] ∧
        Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
          (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B₁' χ)) ≅ (D.X (-1)).dual) ∧
        Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
          (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B₀' χ)) ≅ (D.X 0).dual) ∧
        Nonempty (DerivedCategory.Q.obj (V.weightSubbundleComplex (Multiplicative.ofAdd χ)) ≅
          DerivedCategory.Q.obj D)) :
    (L.map fun χ => localizedEquivariantChowCap (trivialEquivariantDMStack F hF r)
      (characterWeightEulerFactor (trivialEquivariantDMStack F hF r)
        (stackFiniteLocallyFree_pullback π (B₁' χ)) (ρ₁' χ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
          (-χ)))).prod y =
    (L.map fun χ => localizedEquivariantChowCap (trivialEquivariantDMStack F hF r)
      (characterWeightEulerFactor (trivialEquivariantDMStack F hF r)
        (stackFiniteLocallyFree_pullback π (B₀' χ)) (ρ₀' χ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
          (-χ)))).prod x := by
  classical
  have gp : Nonempty (GeometricPoint (OnBase F).X) := by
    by_contra hn
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hn
    exact this.elim (Classical.arbitrary (StackPoints (OnBase F).X))
  obtain ⟨gp⟩ := gp
  let X := trivialEquivariantDMStack F hF r
  obtain ⟨B₁, ρ₁, hρ₁, hB₁⟩ := exists_weightBundles hF (V.complex.X (-1))
    (V.locallyFree (-1)) (V.quasicoherent (-1)) (V.lin (-1))
  obtain ⟨B₀, ρ₀, hρ₀, hB₀⟩ := exists_weightBundles hF (V.complex.X 0)
    (V.locallyFree 0) (V.quasicoherent 0) (V.lin 0)
  obtain ⟨P₁⟩ := movingWeightBundlePresentation_exists hF V (-1)
  obtain ⟨P₀⟩ := movingWeightBundlePresentation_exists hF V 0
  have H := bigJFixed_moving_ratio F hF π _ _ _ _ _ _ y x hr P₁ P₀
  dsimp only at H
  rw [movingWeightEulerCapOfPresentation_eq_prod hF P₁ π B₁ ρ₁ hρ₁ hB₁ L hL h₀
      h₁V,
    movingWeightEulerCapOfPresentation_eq_prod hF P₀ π B₀ ρ₀ hρ₀ hB₀ L hL h₀
      h₀V] at H
  let c (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (ρ : (Fin r →₀ ℤ) → ℕ)
      (χ : Fin r →₀ ℤ) := localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π (B χ)) (ρ χ)
      (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-χ)))
  have hcomm (B B' : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
      (ρ ρ' : (Fin r →₀ ℤ) → ℕ) (hB : ∀ χ x, ∀ t : x.base, ((B χ).pullback x).rank t = ρ χ)
      (hB' : ∀ χ x, ∀ t : x.base, ((B' χ).pullback x).rank t = ρ' χ) (χ ψ : Fin r →₀ ℤ) :
      Commute (c B ρ χ) (c B' ρ' ψ) :=
    commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
      (stackFiniteLocallyFree_pullback_rank π (B χ) (ρ χ) (hB χ))
      (stackFiniteLocallyFree_pullback_rank π (B' ψ) (ρ' ψ) (hB' ψ)) _ _ _ _
  have hflf := (splitTorus_moduleWeightProjectors r F hF.1).2.2.2.2.2.1
  have hcross (χ : Fin r →₀ ℤ) (hχ : χ ≠ 0) :
      c B₀ ρ₀ χ * c B₁' ρ₁' χ = c B₀' ρ₀' χ * c B₁ ρ₁ χ := by
    let C := V.weightSubbundleComplex (Multiplicative.ofAdd χ)
    have : C.IsStrictlyGE (-1) := (C.isStrictlyGE_iff (-1)).mpr fun l hl =>
      weightSubbundleComplex_isZero V _ l (hV l (by omega) (by omega))
    have : C.IsStrictlyLE 0 := (C.isStrictlyLE_iff 0).mpr fun l hl =>
      weightSubbundleComplex_isZero V _ l (hV l (by omega) (by omega))
    obtain ⟨D, _, _, f₁, f₀, ⟨d₁⟩, ⟨d₀⟩, ⟨e⟩⟩ := hD χ hχ
    exact weightFactorCap_twoTerm_negOne X hF.1 gp π C D e
      ((hflf _ (V.locallyFree (-1)) (V.quasicoherent (-1)) (V.lin (-1))).1 _)
      ((hflf _ (V.locallyFree 0) (V.quasicoherent 0) (V.lin 0)).1 _)
      f₁ f₀
      (B₁ χ) (B₀ χ) (B₁' χ) (B₀' χ) _ _ _ _ (hρ₁ χ) (hρ₀ χ) (hρ₁' χ) (hρ₀' χ)
      (hB₁ χ).some (hB₀ χ).some d₁ d₀ _
  refine apply_eq_of_cross (list_prod_cross (c B₀ ρ₀) (c B₁' ρ₁') (c B₀' ρ₀') (c B₁ ρ₁)
    (hcomm _ _ _ _ hρ₀ hρ₁') (hcomm _ _ _ _ hρ₀' hρ₁) L fun χ hχ =>
      hcross χ fun h => h₀ (h ▸ hχ)) ?_ H
  refine Commute.list_prod_left _ _ fun a ha => Commute.list_prod_right _ _ fun b hb => ?_
  obtain ⟨χ, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨ψ, -, rfl⟩ := List.mem_map.mp hb
  exact hcomm _ _ _ _ hρ₀ hρ₀' χ ψ

/-- Let the moving Euler ratio of an equivariant two-term presentation carry `y` to `x`. If the
weight pieces of two linearized bundles are, for every nonzero character, the terms of a complex
isomorphic in the derived category to the corresponding weight piece of the presentation, then the
moving Euler caps of the two bundles have the same ratio. -/
theorem movingWeightEulerCap_eq_of_weightPieces {k : Type u} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    {E : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    {desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)}
    (V : EquivariantVectorBundlePresentation
      (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1) E desc)
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l))
    (π : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) (trivialEquivariantDMStack F hF r).stack
      (trivialEquivariantDMStack F hF r).action).X (OnBase F).X)
    (y x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r))
    (hr : MovingWeightEulerRatio (trivialEquivariantDMStack F hF r) F hF.1 π
      (V.complex.X (-1)) (V.quasicoherent (-1)) (V.lin (-1))
      (V.complex.X 0) (V.quasicoherent 0) (V.lin 0) y x)
    (M₁ M₀ : DifferentialStackModules (OnBase F).X) (f₁ : FLF[F, M₁]) (f₀ : FLF[F, M₀])
    (q₁ : Qcoh[F, M₁]) (q₀ : Qcoh[F, M₀])
    (lin₁ : Lin[k, r, F, hF.1, M₁]) (lin₀ : Lin[k, r, F, hF.1, M₀])
    (N₁ : MovingWeightBundlePresentation r F hF.1 M₁ q₁ lin₁)
    (N₀ : MovingWeightBundlePresentation r F hF.1 M₀ q₀ lin₀)
    (hD : ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r), χ ≠ 1 →
      ∃ D : CochainComplex (DifferentialStackModules (OnBase F).X) ℤ,
        D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
        Nonempty (D.X (-1) ≅ moduleWeightSubsheaf r F hF.1 M₁ q₁ lin₁ χ) ∧
        Nonempty (D.X 0 ≅ moduleWeightSubsheaf r F hF.1 M₀ q₀ lin₀ χ) ∧
        Nonempty (DerivedCategory.Q.obj (V.weightSubbundleComplex χ) ≅ DerivedCategory.Q.obj D)) :
    movingWeightEulerCapOfPresentation (trivialEquivariantDMStack F hF r) F hF.1 M₁ q₁ lin₁ π N₁ y =
      movingWeightEulerCapOfPresentation (trivialEquivariantDMStack F hF r) F hF.1 M₀ q₀ lin₀ π N₀
        x := by
  classical
  obtain ⟨S₁, hS₁⟩ := exists_finset_isZero_moduleWeightSubsheaf hF (V.complex.X (-1))
    (V.locallyFree (-1)) (V.quasicoherent (-1)) (V.lin (-1))
  obtain ⟨S₀, hS₀⟩ := exists_finset_isZero_moduleWeightSubsheaf hF (V.complex.X 0)
    (V.locallyFree 0) (V.quasicoherent 0) (V.lin 0)
  obtain ⟨S₁', hS₁'⟩ := exists_finset_isZero_moduleWeightSubsheaf hF M₁ f₁ q₁ lin₁
  obtain ⟨S₀', hS₀'⟩ := exists_finset_isZero_moduleWeightSubsheaf hF M₀ f₀ q₀ lin₀
  let T := (S₁ ∪ S₀ ∪ S₁' ∪ S₀').erase 0
  let L := T.toList
  have hL : L.Nodup := T.nodup_toList
  have h₀ : (0 : Fin r →₀ ℤ) ∉ L := fun h => Finset.notMem_erase _ _ (Finset.mem_toList.mp h)
  have hmem (χ : Fin r →₀ ℤ) (hχ : χ ≠ 0) (h : χ ∉ L) :
      χ ∉ S₁ ∧ χ ∉ S₀ ∧ χ ∉ S₁' ∧ χ ∉ S₀' := by
    have : χ ∉ S₁ ∪ S₀ ∪ S₁' ∪ S₀' := fun hu =>
      h (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hχ, hu⟩))
    simpa only [Finset.mem_union, not_or, and_assoc] using this
  obtain ⟨B₁', ρ₁', hρ₁', hB₁'⟩ := exists_weightBundles hF M₁ f₁ q₁ lin₁
  obtain ⟨B₀', ρ₀', hρ₀', hB₀'⟩ := exists_weightBundles hF M₀ f₀ q₀ lin₀
  rw [movingWeightEulerCapOfPresentation_eq_prod hF N₁ π B₁' ρ₁' hρ₁' hB₁' L hL h₀
      fun χ hχ h => hS₁' χ (hmem χ hχ h).2.2.1,
    movingWeightEulerCapOfPresentation_eq_prod hF N₀ π B₀' ρ₀' hρ₀' hB₀' L hL h₀
      fun χ hχ h => hS₀' χ (hmem χ hχ h).2.2.2]
  have hflf := (splitTorus_moduleWeightProjectors r F hF.1).2.2.2.2.2.1
  have hdual {M N : DifferentialStackModules (OnBase F).X} (e : M ≅ N) :
      Nonempty (M.dual ≅ N.dual) := by
    exact ⟨SheafOfModules.dualIso.{u + 1} e⟩
  refine movingWeightEulerRatio_eq_prod_of_weightPieces r F hF V hV π y x hr L hL h₀
    (fun χ hχ h => hS₁ χ (hmem χ hχ h).1)
    (fun χ hχ h => hS₀ χ (hmem χ hχ h).2.1) B₁' B₀' ρ₁' ρ₀' hρ₁' hρ₀' ?_
  intro χ hχ
  obtain ⟨D, lo, hi, ⟨d₁⟩, ⟨d₀⟩, e⟩ := hD (Multiplicative.ofAdd χ) fun h =>
    hχ (Multiplicative.ofAdd.injective h)
  exact ⟨D, lo, hi,
      ((SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))).prop_of_iso d₁.symm ((hflf _ f₁ q₁ lin₁).1 _)),
      ((SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))).prop_of_iso d₀.symm ((hflf _ f₀ q₀ lin₀).1 _)),
      ⟨(hB₁' χ).some ≪≫ (hdual d₁.symm).some⟩, ⟨(hB₀' χ).some ≪≫ (hdual d₀.symm).some⟩, e⟩

end HodgeAtoms

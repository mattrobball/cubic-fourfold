module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_virtual_normal
import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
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

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- If `a i * b i = c i * d i` for every `i` in a list, and the factors commute across `a`, `b` and
across `c`, `d`, then the products over the list satisfy the same relation. -/
theorem list_prod_cross {I M : Type*} [Monoid M] (a b c d : I → M)
    (hab : ∀ i j, Commute (a i) (b j)) (hcd : ∀ i j, Commute (c i) (d j)) :
    ∀ L : List I, (∀ i ∈ L, a i * b i = c i * d i) →
      (L.map a).prod * (L.map b).prod = (L.map c).prod * (L.map d).prod := by
  have swap (f g : I → M) (hfg : ∀ i j, Commute (f i) (g j)) (i : I) (L : List I) :
      f i * (L.map f).prod * (g i * (L.map g).prod) =
        f i * g i * ((L.map f).prod * (L.map g).prod) := by
    have h : Commute (L.map f).prod (g i) := Commute.list_prod_left _ _ fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      exact hfg j i
    rw [mul_assoc, ← mul_assoc _ (g i), h.eq, mul_assoc, mul_assoc]
  intro L
  induction L with
  | nil => intro _; rfl
  | cons i L ih =>
    intro h
    simp only [List.map_cons, List.prod_cons]
    rw [swap a b hab, swap c d hcd, h i List.mem_cons_self,
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

private theorem eq_of_cross {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {e₀ e₁ f₀ f₁ : Module.End R M} (hc : e₀ * f₁ = f₀ * e₁) (h₀ : Commute e₀ f₀) {x x' y : M}
    (h : ∀ z, x = z ↔ e₀ z = e₁ y) (h' : ∀ z, x' = z ↔ f₀ z = f₁ y) : x = x' := by
  have hx' := (h' x').mp rfl
  have hinj (a b : M) (hab : f₀ a = f₀ b) : a = b := by
    have e : x' = x' + (a - b) := (h' _).mpr (by rw [map_add, map_sub, hab, sub_self, add_zero, hx'])
    exact sub_eq_zero.mp (left_eq_add.mp e)
  refine (h x').mpr (hinj _ _ ?_)
  calc f₀ (e₀ x') = e₀ (f₀ x') := (LinearMap.congr_fun h₀.eq x').symm
    _ = e₀ (f₁ y) := by rw [hx']
    _ = f₀ (e₁ y) := LinearMap.congr_fun hc y

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The corrected class of the moving part of an object with descent along the trivial torus
action does not depend on the equivariant bundle presentation, nor on the projection of the
quotient to the stack up to isomorphism. -/
theorem restrictedMovingEulerCorrection_unique {k : Type u} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (π π' : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) (trivialEquivariantDMStack F hF r).stack
      (trivialEquivariantDMStack F hF r).action).X (OnBase F).X)
    (e : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
        (trivialEquivariantDMStack F hF r).stack
        (trivialEquivariantDMStack F hF r).action).X.toSchPseudofunctor)
      (G := (OnBase F).X.toSchPseudofunctor)) π π'))
    (y x x' : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r))
    (h : RestrictedMovingEulerCorrection r F hF E desc (trivialEquivariantDMStack F hF r) π y x)
    (h' : RestrictedMovingEulerCorrection r F hF E desc (trivialEquivariantDMStack F hF r) π' y x') :
    x = x' := by
  classical
  have gp : Nonempty (GeometricPoint (OnBase F).X) := by
    by_contra hn
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hn
    exact this.elim (Classical.arbitrary (StackPoints (OnBase F).X))
  obtain ⟨gp⟩ := gp
  obtain ⟨σ⟩ := e
  obtain ⟨V, hV, hr⟩ := (restrictedMovingEulerCorrection_iff ..).mp h
  obtain ⟨V', hV', hr'⟩ := (restrictedMovingEulerCorrection_iff ..).mp h'
  let X := trivialEquivariantDMStack F hF r
  obtain ⟨S₁, hS₁⟩ := exists_finset_isZero_moduleWeightSubsheaf hF (V.complex.X (-1))
    (V.locallyFree (-1)) (V.quasicoherent (-1)) (V.lin (-1))
  obtain ⟨S₀, hS₀⟩ := exists_finset_isZero_moduleWeightSubsheaf hF (V.complex.X 0)
    (V.locallyFree 0) (V.quasicoherent 0) (V.lin 0)
  obtain ⟨S₁', hS₁'⟩ := exists_finset_isZero_moduleWeightSubsheaf hF (V'.complex.X (-1))
    (V'.locallyFree (-1)) (V'.quasicoherent (-1)) (V'.lin (-1))
  obtain ⟨S₀', hS₀'⟩ := exists_finset_isZero_moduleWeightSubsheaf hF (V'.complex.X 0)
    (V'.locallyFree 0) (V'.quasicoherent 0) (V'.lin 0)
  let T := (S₁ ∪ S₀ ∪ S₁' ∪ S₀').erase 0
  let L := T.toList
  have hL : L.Nodup := T.nodup_toList
  have h₀ : (0 : Fin r →₀ ℤ) ∉ L := fun h => Finset.notMem_erase _ _ (Finset.mem_toList.mp h)
  have hmem (χ : Fin r →₀ ℤ) (hχ : χ ≠ 0) (h : χ ∉ L) :
      χ ∉ S₁ ∧ χ ∉ S₀ ∧ χ ∉ S₁' ∧ χ ∉ S₀' := by
    have : χ ∉ S₁ ∪ S₀ ∪ S₁' ∪ S₀' := fun hu =>
      h (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hχ, hu⟩))
    simpa only [Finset.mem_union, not_or, and_assoc] using this
  obtain ⟨B₁, ρ₁, hρ₁, hB₁⟩ := exists_weightBundles hF (V.complex.X (-1))
    (V.locallyFree (-1)) (V.quasicoherent (-1)) (V.lin (-1))
  obtain ⟨B₀, ρ₀, hρ₀, hB₀⟩ := exists_weightBundles hF (V.complex.X 0)
    (V.locallyFree 0) (V.quasicoherent 0) (V.lin 0)
  obtain ⟨B₁', ρ₁', hρ₁', hB₁'⟩ := exists_weightBundles hF (V'.complex.X (-1))
    (V'.locallyFree (-1)) (V'.quasicoherent (-1)) (V'.lin (-1))
  obtain ⟨B₀', ρ₀', hρ₀', hB₀'⟩ := exists_weightBundles hF (V'.complex.X 0)
    (V'.locallyFree 0) (V'.quasicoherent 0) (V'.lin 0)
  obtain ⟨N₁⟩ := movingWeightBundlePresentation_exists hF V (-1)
  obtain ⟨N₀⟩ := movingWeightBundlePresentation_exists hF V 0
  obtain ⟨N₁'⟩ := movingWeightBundlePresentation_exists hF V' (-1)
  obtain ⟨N₀'⟩ := movingWeightBundlePresentation_exists hF V' 0
  have H := bigJFixed_moving_ratio F hF π _ _ _ _ _ _ y x hr N₁ N₀
  have H' := bigJFixed_moving_ratio F hF π' _ _ _ _ _ _ y x' hr' N₁' N₀'
  dsimp only at H H'
  rw [movingWeightEulerCapOfPresentation_eq_prod hF N₁ π B₁ ρ₁ hρ₁ hB₁ L hL h₀
      fun χ hχ h => hS₁ χ (hmem χ hχ h).1,
    movingWeightEulerCapOfPresentation_eq_prod hF N₀ π B₀ ρ₀ hρ₀ hB₀ L hL h₀
      fun χ hχ h => hS₀ χ (hmem χ hχ h).2.1] at H
  rw [movingWeightEulerCapOfPresentation_eq_prod hF N₁' π' B₁' ρ₁' hρ₁' hB₁' L hL h₀
      fun χ hχ h => hS₁' χ (hmem χ hχ h).2.2.1,
    movingWeightEulerCapOfPresentation_eq_prod hF N₀' π' B₀' ρ₀' hρ₀' hB₀' L hL h₀
      fun χ hχ h => hS₀' χ (hmem χ hχ h).2.2.2] at H'
  let c (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (ρ : (Fin r →₀ ℤ) → ℕ)
      (χ : Fin r →₀ ℤ) := localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π (B χ)) (ρ χ)
      (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-χ)))
  have hπ (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
      (ρ : (Fin r →₀ ℤ) → ℕ) (χ : Fin r →₀ ℤ) : localizedEquivariantChowCap X
        (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π' (B χ)) (ρ χ)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-χ))) =
        c B ρ χ :=
    congrArg (localizedEquivariantChowCap X) (characterWeightEulerFactor_eq_of_carrierIso X _ _ rfl
      (pullback_carrier_iso_of_modification σ (B χ)) _)
  have hcomm (B B' : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
      (ρ ρ' : (Fin r →₀ ℤ) → ℕ) (hB : ∀ χ x, ∀ t : x.base, ((B χ).pullback x).rank t = ρ χ)
      (hB' : ∀ χ x, ∀ t : x.base, ((B' χ).pullback x).rank t = ρ' χ) (χ ψ : Fin r →₀ ℤ) :
      Commute (c B ρ χ) (c B' ρ' ψ) :=
    commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
      (stackFiniteLocallyFree_pullback_rank π (B χ) (ρ χ) (hB χ))
      (stackFiniteLocallyFree_pullback_rank π (B' ψ) (ρ' ψ) (hB' ψ)) _ _ _ _
  have hflf := (splitTorus_moduleWeightProjectors r F hF.1).2.2.2.2.2.1
  have hcross (χ : Fin r →₀ ℤ) : c B₀ ρ₀ χ * c B₁' ρ₁' χ = c B₀' ρ₀' χ * c B₁ ρ₁ χ := by
    let C := V.weightSubbundleComplex (Multiplicative.ofAdd χ)
    let D := V'.weightSubbundleComplex (Multiplicative.ofAdd χ)
    have : C.IsStrictlyGE (-1) := (C.isStrictlyGE_iff (-1)).mpr fun l hl =>
      weightSubbundleComplex_isZero V _ l (hV l (by omega) (by omega))
    have : C.IsStrictlyLE 0 := (C.isStrictlyLE_iff 0).mpr fun l hl =>
      weightSubbundleComplex_isZero V _ l (hV l (by omega) (by omega))
    have : D.IsStrictlyGE (-1) := (D.isStrictlyGE_iff (-1)).mpr fun l hl =>
      weightSubbundleComplex_isZero V' _ l (hV' l (by omega) (by omega))
    have : D.IsStrictlyLE 0 := (D.isStrictlyLE_iff 0).mpr fun l hl =>
      weightSubbundleComplex_isZero V' _ l (hV' l (by omega) (by omega))
    obtain ⟨e⟩ := weightSubbundleComplex_derivedIso V V' (Multiplicative.ofAdd χ)
    exact weightFactorCap_twoTerm_negOne X hF.1 gp π C D e
      ((hflf _ (V.locallyFree (-1)) (V.quasicoherent (-1)) (V.lin (-1))).1 _)
      ((hflf _ (V.locallyFree 0) (V.quasicoherent 0) (V.lin 0)).1 _)
      ((hflf _ (V'.locallyFree (-1)) (V'.quasicoherent (-1)) (V'.lin (-1))).1 _)
      ((hflf _ (V'.locallyFree 0) (V'.quasicoherent 0) (V'.lin 0)).1 _)
      (B₁ χ) (B₀ χ) (B₁' χ) (B₀' χ) _ _ _ _ (hρ₁ χ) (hρ₀ χ) (hρ₁' χ) (hρ₀' χ)
      (hB₁ χ).some (hB₀ χ).some (hB₁' χ).some (hB₀' χ).some _
  have hprod (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
      (ρ : (Fin r →₀ ℤ) → ℕ) : (L.map fun χ => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π' (B χ)) (ρ χ)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
            (-χ)))).prod = (L.map (c B ρ)).prod :=
    congrArg List.prod (List.map_congr_left fun χ _ => hπ B ρ χ)
  have H'' (z : LocalizedEquivariantChow X) :
      x' = z ↔ (L.map (c B₀' ρ₀')).prod z = (L.map (c B₁' ρ₁')).prod y := by
    rw [← hprod B₀' ρ₀', ← hprod B₁' ρ₁']
    exact H' z
  refine eq_of_cross (list_prod_cross (c B₀ ρ₀) (c B₁' ρ₁') (c B₀' ρ₀') (c B₁ ρ₁)
    (hcomm _ _ _ _ hρ₀ hρ₁') (hcomm _ _ _ _ hρ₀' hρ₁) L fun χ _ => hcross χ) ?_ H H''
  refine Commute.list_prod_left _ _ fun a ha => Commute.list_prod_right _ _ fun b hb => ?_
  obtain ⟨χ, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨ψ, -, rfl⟩ := List.mem_map.mp hb
  exact hcomm _ _ _ _ hρ₀ hρ₀' χ ψ

end HodgeAtoms

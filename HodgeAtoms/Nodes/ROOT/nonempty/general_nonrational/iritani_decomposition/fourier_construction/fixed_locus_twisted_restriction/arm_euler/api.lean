module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_virtual_normal
import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_ratio.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.euler_correction
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.weight_bundles

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.assembly
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- One two-term presentation and one support compute the moving Euler equation
for every corrected class on the arm, on any larger list of distinct nonzero weights. -/
theorem bigJFixed_arm_euler {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)) :
    let Z := trivialEquivariantDMStack F hF r
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    ∀ (π : StackInGroupoids.Hom (stackActionQuotient T Z.stack Z.action).X (OnBase F).X)
      (corr : LocalizedEquivariantChow Z → LocalizedEquivariantChow Z),
      (∀ y, RestrictedMovingEulerCorrection r F hF E desc Z π y (corr y)) →
      ∃ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
        E desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
        ∃ (B : ℤ → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
          (ρ : ℤ → (Fin r →₀ ℤ) → ℕ) (support : List (Fin r →₀ ℤ)),
          0 ∉ support ∧ (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ l χ) ∧
          (∀ l χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf r F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) ∧
          ∀ L : List (Fin r →₀ ℤ), L.Nodup → 0 ∉ L → support ⊆ L →
          let g := fun l => (L.map fun χ => localizedEquivariantChowCap Z
            (characterWeightEulerFactor Z (stackFiniteLocallyFree_pullback π (B l χ)) (ρ l χ)
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
                (-χ)))).prod
          ∀ y, g 0 (corr y) = g (-1) y := by
  classical
  intro Z T π corr h
  obtain ⟨V,hV,hr⟩ := (restrictedMovingEulerCorrection_iff ..).mp (h 0)
  obtain ⟨N₁,N₀,h₀,h₁,_⟩ := hr
  choose B ρ hρ hB using fun l => exists_weightBundles hF (V.complex.X l)
    (V.locallyFree l) (V.quasicoherent l) (V.lin l)
  refine ⟨V, hV, B, ρ, N₁.characters ++ N₀.characters, ?_, hρ, hB, ?_⟩
  · simpa only [List.mem_append, not_or] using And.intro N₁.moving N₀.moving
  intro L hL hzero hsub g y
  have hp (l : ℤ) (N : MovingWeightBundlePresentation r F hF.1
      (V.complex.X l) (V.quasicoherent l) (V.lin l)) (hN : N.characters ⊆ L)
      (w : LocalizedEquivariantChow Z) :
      movingWeightEulerCapOfPresentation Z F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
        π N w = g l w := by
    let P : MovingWeightBundlePresentation r F hF.1
        (V.complex.X l) (V.quasicoherent l) (V.lin l) :=
      { characters := L
        distinct := hL
        moving := hzero
        complete := fun χ hχ hn => N.complete χ hχ fun he => hn (hN he)
        bundle := fun i => B l i.1
        realization := fun i => (hB l i.1).some
        rank := fun i => ρ l i.1
        hasRank := fun i => hρ l i.1 }
    rw [movingWeightEulerCapOfPresentation_eq Z F hF.1 _ _ _ π N,
      movingWeightEulerCap_independent_of_presentation hF N P π,
      movingWeightEulerCap_eq Z π P.characters P.bundle P.rank P.hasRank,
      ← localizedEquivariantChowCap_prod_list, ← List.prod_eq_foldr, List.map_map]
    dsimp only [g]
    conv_rhs => rw [← List.attach_map_subtype_val L, List.map_map]
    rfl
  obtain ⟨t,ht⟩ := h₀.2 y
  let z := movingWeightEulerCapOfPresentation Z F hF.1 _ _ _ π N₁ t
  have hz : MovingWeightEulerRatio Z F hF.1 π _ _ (V.lin (-1)) _ _ (V.lin 0) y z :=
    ⟨N₁,N₀,h₀,h₁,t,ht,rfl⟩
  have eq : z = corr y := restrictedMovingEulerCorrection_unique r F hF E desc π π
    ⟨Iso.refl _⟩ y z (corr y) ((restrictedMovingEulerCorrection_iff ..).mpr ⟨V,hV,hz⟩) (h y)
  rw [← hp 0 N₀ (fun _ hi => hsub (List.mem_append_right _ hi)),
    ← hp (-1) N₁ (fun _ hi => hsub (List.mem_append_left _ hi))]
  exact (bigJFixed_moving_ratio F hF π _ _ _ _ _ _ _ _ hz N₁ N₀ _).mp eq

end HodgeAtoms

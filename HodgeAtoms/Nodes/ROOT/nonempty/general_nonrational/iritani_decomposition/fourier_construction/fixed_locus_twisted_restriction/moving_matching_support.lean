module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_common_support
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The Euler equation over the matching stack, with bundles first pulled
to the matching stack and then to its action quotient. The ordering of the
characters can be chosen after the presentations of the other terms. -/
theorem bigJFixed_moving_matching_support {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (Q : AffineEquivariantDMStack k r) :
    let Z := trivialEquivariantDMStack F hF r
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    ∀ (π : StackInGroupoids.Hom (stackActionQuotient T Z.stack Z.action).X (OnBase F).X)
      (f : Q.action.action ⟶ Z.action.action)
      (hf : IsProperMorphismDMStacks Q.isDM Z.isDM
        (coherentActionUnderlyingMap T Q.stack Q.action Z.stack Z.action f)),
      let push := localizedEquivariantChowPushforward Q Z f hf
      ∀ (y : LocalizedEquivariantChow Q) (x : LocalizedEquivariantChow Z),
      RestrictedMovingEulerCorrection r F hF E desc Z π (push y) x →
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
          ∀ (Y : StackInGroupoids.{u}) (a : StackInGroupoids.Hom Y (OnBase F).X)
            (q : StackInGroupoids.Hom (stackActionQuotient T Q.stack Q.action).X Y),
          @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp a)
            ((equivariantQuotientMap Q Z f).vcomp π) →
          let D := fun l χ => stackFiniteLocallyFree_pullback a (B l χ)
          (∀ l χ x, ∀ t : x.base, ((D l χ).pullback x).rank t = ρ l χ) ∧
          ∀ L : List (Fin r →₀ ℤ), L.Nodup → 0 ∉ L → support ⊆ L →
          let g := fun l => (L.map fun χ => localizedEquivariantChowCap Q
            (characterWeightEulerFactor Q (stackFiniteLocallyFree_pullback q (D l χ)) (ρ l χ)
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
                (-χ)))).prod
          ∀ z, x = push z ↔ push (g 0 z) = push (g (-1) y) := by
  intro Z T π f hf push y x h
  obtain ⟨V, hV, B, ρ, support, h0, hr, he, hx⟩ :=
    bigJFixed_moving_common_support F hF E desc Q π f hf y x h
  refine ⟨V, hV, B, ρ, support, h0, hr, he, ?_⟩
  intro Y a q iso D
  refine ⟨fun l χ => stackFiniteLocallyFree_pullback_rank a _ _ (hr l χ), ?_⟩
  intro L hL hL0 hsub g z
  have eq (l : ℤ) : g l = (L.map fun χ => localizedEquivariantChowCap Q
      (characterWeightEulerFactor Q (stackFiniteLocallyFree_pullback
        ((equivariantQuotientMap Q Z f).vcomp π) (B l χ)) (ρ l χ)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
            (-χ)))).prod := by
    refine congrArg List.prod (List.map_congr_left fun χ _ => ?_)
    exact congrArg (localizedEquivariantChowCap Q)
      (characterWeightEulerFactor_eq_of_carrierIso Q _ _ rfl
        (stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso q a _ iso (B l χ)) _)
  rw [eq 0, eq (-1)]
  exact hx L hL hL0 hsub z

end HodgeAtoms

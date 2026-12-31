module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.full_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_maps
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.weight_summand_descent
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_composition
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_class_sum
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_term
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.fixed_arrow_class
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cotangent
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.localized_sums
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.moving_presentation

/-!
# Localization as a sum over the components of the fixed stack

Localization on the whole fixed stack, rewritten as a sum of the contributions of its components.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- If a class is the image of the inverse of `n₀` applied to `n₁ w`, and `w` is a sum of classes on
which `n₁` agrees with `n₀` on another family, then the class is the sum of the images of that
family. -/
private theorem eq_sum_of_symm_apply {R L M J₀ : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [Fintype J₀] {v : M} (P : L →ₗ[R] M) (e : L ≃ₗ[R] L)
    (n₀ n₁ : L →ₗ[R] L) (he : e.toLinearMap = n₀) {w : L} (hv : v = P (e.symm (n₁ w)))
    {y x : J₀ → L} (hw : w = ∑ c, y c) (h : ∀ c, n₁ (y c) = n₀ (x c)) {u : J₀ → M}
    (hu : ∀ c, P (x c) = u c) : v = ∑ c, u c := by
  rw [hv, hw, symm_apply_sum_eq Finset.univ e n₀ n₁ he y x h, map_sum]
  exact Finset.sum_congr rfl fun c _ => hu c

section

variable {k : Type} [Field k] {D : TorusObstructionFixedData k}

/-- The sum formula, with the descent of the weight-zero summand and the localization data given. -/
private theorem virtualClass_eq_sum_componentTerms_of_data (R : MovingBundleResolution D)
    (φ : D.theory.E ⟶ D.theory.presentation.cotangentObject D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)
    (hφ : D.IsFullArrow φ)
    [Fintype (ConnectedComponents (StackPoints D.fixed.toStackOver.X))]
    (F : ConnectedComponents (StackPoints D.fixed.toStackOver.X) →
      FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : ∀ c, IsSeparatedDMFiniteType (OnBase (F c)))
    [∀ c, ConnectedSpace (StackPoints (OnBase (F c)).X)]
    (t : ∀ c, (trivialEquivariantDMStack (F c) (hF c) 1).action.action ⟶ D.fixed.action.action)
    (a : ∀ c, (trivialEquivariantDMStack (F c) (hF c) 1).action.action ⟶ D.ambient.action.action)
    (ha : ∀ c, Nonempty (t c ≫ D.equivariantInclusion ≅ a c))
    (hcomp : ∀ c, IsStackConnectedComponentInclusion (D.mapToFixed (F c) (hF c) (t c)).left c)
    (hp : ∀ c, IsProperMorphismDMStacks (hF c) D.fixed.isDM (D.mapToFixed (F c) (hF c) (t c)))
    (hq : ∀ c, IsProperMorphismDMStacks (hF c) D.ambient.isDM (D.mapToAmbient (F c) (hF c) (a c)))
    (desc : ∀ c, D.DescentOn (F c) (hF c) (a c))
    (hdesc : ∀ c, D.IsRestrictedDescentOn (F c) (hF c) (a c) (desc c))
    (x : ∀ c, LocalizedEquivariantChow (trivialEquivariantDMStack (F c) (hF c) 1))
    (hx : ∀ c, AbsoluteRestrictedVirtualLocalizationTerm 1 (F c) (hF c) D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      (D.mapToAmbient (F c) (hF c) (a c)) D.theory.presentation φ (desc c)
      (trivialEquivariantDMStack (F c) (hF c) 1) (x c))
    (z : (equivariantChowTotalModule D.ambient : Type _))
    (hz : ComponentwiseTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
      D.theory.presentation D.theory.phi D.theory.descent z)
    (C : RelativeDmCotangentPresentation D.fixed.toStackOver.toBase)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, 1)).X
      D.inclusion.isDM.1 (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack)
      (R.moving.weights.summand 1)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack) D.inclusion.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, 1) (OnBase D.inclusion.stack) D.inclusion.isDM.1)
      (smallEtaleHasDerivedCategory _))
    (hd : IsEquivariantDerivedHom D.inclusion.isDM.1
      (trivialDmStackGroupAction Spl(k, 1) D.inclusion.stack) d R.moving.descent
      (R.moving.weights.split 1).i)
    (ε : LocalizedEquivariantChow D.fixed ≃ₗ[Localization (equivariantChowDenominators.{0} 1)]
      LocalizedEquivariantChow D.fixed)
    (h : IsProperMorphismDMStacks D.fixed.isDM D.ambient.isDM
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1)))
        D.fixed.stack D.fixed.action D.ambient.stack D.ambient.action D.equivariantInclusion))
    (hε : ε.toLinearMap = localizedRankwiseTopChernCap D.fixed
      (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle)
    (N₁ : StackFiniteLocallyFreeModule (stackActionQuotient
      Tor(k, 1) D.fixed.stack D.fixed.action).X)
    (hN₁ : IsDescendedMovingCoefficient R (-1) N₁)
    (hloc : ∀ x y, ComponentwiseTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
        D.theory.presentation D.theory.phi D.theory.descent x →
      FixedTruncatedVirtualClass R y →
      LocalizedEquivariantChow.tmul D.ambient 1 x =
        localizedEquivariantChowPushforward D.fixed D.ambient D.equivariantInclusion h
          (ε.symm (localizedRankwiseTopChernCap D.fixed N₁
            (LocalizedEquivariantChow.tmul D.fixed 1 y)))) :
    LocalizedEquivariantChow.tmul D.ambient 1 z =
      ∑ c, localizedEquivariantChowPushforward (trivialEquivariantDMStack (F c) (hF c) 1)
        D.ambient (a c) (hq c) (x c) := by
  have H := fun c => R.exists_restrictedObstructionClass φ hφ (F c)
    (hF c) (t c) (a c) (ha c).some (hp c) (desc c) (hdesc c) (x c) (hx c) C N₁ hN₁
  let _ : Fintype (ConnectedComponents (StackPoints (OnBase D.inclusion.stack).X)) :=
    inferInstanceAs (Fintype (ConnectedComponents (StackPoints D.fixed.toStackOver.X)))
  refine (Classical.skolem.mp H).elim fun y hy => ?_
  refine (exists_componentwiseClass_of_restricted (L := D.inclusion.stack)
    (hL := D.inclusion.isDM) (r := 1) (C := C) (K := D.restrictedComplex)
    R.moving.descent R.moving.weights d hd (R.fixedArrow C) F hF t hcomp hp y
    fun c => (hy c).1).elim fun w hw => ?_
  have hv := hloc z w hz (R.fixedTruncatedVirtualClass_of_fixedArrow C d hd w hw.1)
  have hc := fun c => localizedEquivariantChowPushforwardComposition
    (trivialEquivariantDMStack (F c) (hF c) 1) D.fixed
    D.ambient (t c) D.equivariantInclusion (a c) (ha c).some (hp c) h (hq c) (x c)
  exact eq_sum_of_symm_apply (localizedEquivariantChowPushforward D.fixed D.ambient
    D.equivariantInclusion h) ε _ (localizedRankwiseTopChernCap D.fixed N₁) hε hv hw.2
    (fun c => (hy c).2) hc

/-- Virtual localization in terms of component contributions: for a rank-one torus with a resolved
moving part, the virtual class of the ambient stack is the sum of the pushforwards of the absolute
contributions of the components of the fixed stack. -/
theorem virtualClass_eq_sum_componentTerms (R : MovingBundleResolution D)
    (φ : D.theory.E ⟶ D.theory.presentation.cotangentObject D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)
    (hφ : D.IsFullArrow φ)
    [Fintype (ConnectedComponents (StackPoints D.fixed.toStackOver.X))]
    (F : ConnectedComponents (StackPoints D.fixed.toStackOver.X) →
      FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : ∀ c, IsSeparatedDMFiniteType (OnBase (F c)))
    [∀ c, ConnectedSpace (StackPoints (OnBase (F c)).X)]
    (t : ∀ c, (trivialEquivariantDMStack (F c) (hF c) 1).action.action ⟶ D.fixed.action.action)
    (a : ∀ c, (trivialEquivariantDMStack (F c) (hF c) 1).action.action ⟶ D.ambient.action.action)
    (ha : ∀ c, Nonempty (t c ≫ D.equivariantInclusion ≅ a c))
    (hcomp : ∀ c, IsStackConnectedComponentInclusion (D.mapToFixed (F c) (hF c) (t c)).left c)
    (hp : ∀ c, IsProperMorphismDMStacks (hF c) D.fixed.isDM (D.mapToFixed (F c) (hF c) (t c)))
    (hq : ∀ c, IsProperMorphismDMStacks (hF c) D.ambient.isDM (D.mapToAmbient (F c) (hF c) (a c)))
    (desc : ∀ c, D.DescentOn (F c) (hF c) (a c))
    (hdesc : ∀ c, D.IsRestrictedDescentOn (F c) (hF c) (a c) (desc c))
    (x : ∀ c, LocalizedEquivariantChow (trivialEquivariantDMStack (F c) (hF c) 1))
    (hx : ∀ c, AbsoluteRestrictedVirtualLocalizationTerm 1 (F c) (hF c) D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      (D.mapToAmbient (F c) (hF c) (a c)) D.theory.presentation φ (desc c)
      (trivialEquivariantDMStack (F c) (hF c) 1) (x c))
    (z : (equivariantChowTotalModule D.ambient : Type _))
    (hz : ComponentwiseTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
      D.theory.presentation D.theory.phi D.theory.descent z) :
    LocalizedEquivariantChow.tmul D.ambient 1 z =
      ∑ c, localizedEquivariantChowPushforward (trivialEquivariantDMStack (F c) (hF c) 1)
        D.ambient (a c) (hq c) (x c) :=
  (nonempty_relativeDmCotangentPresentation D.fixed.toStackOver D.inclusion.isDM.1).elim fun C =>
    (exists_weightSummandDescent 1 D.inclusion.stack D.inclusion.isDM.1
      D.restrictedComplex R.moving.descent R.moving.weights 1).elim fun d hd =>
      (resolvedPotLocalization R).elim fun ε h₁ => h₁.elim fun h h₂ => h₂.2.elim fun N₁ h₃ =>
        virtualClass_eq_sum_componentTerms_of_data R φ hφ F hF t a ha hcomp hp hq desc hdesc x hx
          z hz C d hd ε h h₂.1 N₁ h₃.1 h₃.2

end

end HodgeAtoms

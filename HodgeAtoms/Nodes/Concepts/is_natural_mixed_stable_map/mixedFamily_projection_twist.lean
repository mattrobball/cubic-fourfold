module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_comparison
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_descent
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.projection_inverse
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))


/-- For a rank-one stable good pair, a smooth projective torus target, an associated bundle and a separated finite type DM mixed stable map stack, any two natural stable-map families over the base differ by precomposition with an endomorphism over the base preserving the projection to the action quotient up to isomorphism. -/
theorem mixedFamily_projection_twist
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver T) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (Z : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z)
    (_hZ : letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := a.pair.torsorObject.E))
        (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
        a.pair.torsorObject.π Z cover) :
    let M := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let q := stackActionQuotientForget T M.stack M.action
    let bm := (StackOver.twoFibreProductSnd q a.classifying).left
    ∀ (hM : IsSeparatedDMFiniteType (a.mixed q))
      (Φ₁ Φ₂ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n)),
      Nonempty ((Φ₁ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅ bm) →
      Nonempty ((Φ₂ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅ bm) →
      IsNaturalMixedStableMap Y T hT (𝟙 T) n β a Z cover Φ₁ →
      IsNaturalMixedStableMap Y T hT (𝟙 T) n β a Z cover Φ₂ →
      ∃ τ : StackOver.Hom (a.mixed q) (a.mixed q), τ.left.vcomp bm = bm ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.mixed q).X.toSchPseudofunctor)
          (G := (stackActionQuotient T M.stack M.action).X.toSchPseudofunctor))
          (τ.left.vcomp (a.toQuotient q).left) (a.toQuotient q).left) ∧
        Nonempty (Φ₂ ≅ Pseudofunctor.StrongTrans.vcomp τ.left Φ₁) := by
  intro M q bm hM Φ₁ Φ₂ h₁ h₂ hn₁ hn₂
  obtain ⟨L₁, L₂, hb₁, hb₂, hr₁, hr₂, hcover⟩ :=
    mixedPrincipalComparison Y n β hT a Z cover Φ₁ Φ₂ h₁ h₂ hn₁ hn₂
  have he := mixedProjectionTwist_isEquivalence Y n β hT a hM L₁ hb₁ ⟨eqToIso hr₁⟩
  obtain ⟨τ, hb, hq, hτ⟩ := Stack.mixedProjectionTwist_comp_inverse
    (a.toQuotient q) bm L₁ L₂ hb₁ hb₂ ⟨eqToIso hr₁⟩ ⟨eqToIso hr₂⟩ he
  exact ⟨τ, hb, hq, mixedPrincipalDescent Y n β hT a Z cover _hZ Φ₂
    (Pseudofunctor.StrongTrans.vcomp τ.left Φ₁) hn₂ (hcover τ hb hτ)⟩

end HodgeAtoms

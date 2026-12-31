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
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedFamily_projection_twist
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_product_lift
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_chow
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chow_transport
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chow_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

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


/-- **Two natural families differ by a rescaling.** -/
@[blueprint "mixed_stable_map_rescaling"]
theorem exists_mixed_stable_map_rescaling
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
      ∃ (τ : StackOver.Hom (a.mixed q) (a.mixed q)) (_ : τ.left.IsFiberwiseEquiv)
        (flat : IsFlatMorphismDMStacks τ.left) (pure : IsPureRelativeDimensionDMStacks τ.left 0),
        τ.left.vcomp bm = bm ∧
        (∀ (k : ℤ) (z : rationalChowGroup (a.mixed q).X k),
          rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback hM hM τ flat 0 pure k z) = z) ∧
        Nonempty (Φ₂ ≅ Pseudofunctor.StrongTrans.vcomp τ.left Φ₁) := by
  intro M q bm hM Φ₁ Φ₂ h₁ h₂ hn₁ hn₂
  obtain ⟨τ, hb, hq, hiso⟩ :=
    mixedFamily_projection_twist Y n β hT a Z cover _hZ hM Φ₁ Φ₂ h₁ h₂ hn₁ hn₂
  have heq := mixedProjectionTwist_isEquivalence Y n β hT a hM τ hb hq
  obtain ⟨-, flat, pure⟩ := equiv_isProper_flat_pureDimensionZero hM hM τ heq
  refine ⟨τ, heq, flat, pure, hb, ?_, hiso⟩
  let X := a.mixed q
  let W := groupSchemeActionProduct (T).X X
  let p : StackOver.Hom W X := Over.homMk (groupSchemeActionProjectionPseudofunctor (T).X X) rfl
  obtain ⟨A, u, e, hu, he, ⟨iu⟩, ⟨ip⟩, ⟨ia⟩⟩ :=
    mixedProjectionTwist_product_lift Y n β hT a hM τ hb hq heq
  obtain ⟨hW, hp, dp, bij⟩ := torusProjection_chow_bijective X hM
  obtain ⟨hWA, ha, da, sur⟩ :=
    rationalChowFlatPullback_bijective_transport hW hM p A 1 hp dp bij u hu iu
  exact fun k z => rationalChowFlatPullback_eq_self_of_lift hW hM p A 1 hp dp ha da
    τ flat pure e he ip ia k (bij k).1 (sur k).2 z

end HodgeAtoms

module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_arrow
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class
public import HodgeAtoms.Nodes.Concepts.a33e322483824102c5c221fa

/-!
# Obstruction classes of the components of a stack with trivial action

A truncated obstruction arrow on a stack `L` with trivial action restricts to each component. A
restricted obstruction class is the class of a full obstruction theory lifting the restriction.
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

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))
local notation "str(" k "," F ")" =>
  (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase F) (Base k))

/-- The equivariant map from a component to `L`, as a map of stacks. -/
noncomputable abbrev trivialActionMap {k : Type} [Field k] (r : ℕ)
    (L : FppfSliceStack (Spec (CommRingCat.of k))) (hL : IsSeparatedDMFiniteType (OnBase L))
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (t : (trivialEquivariantDMStack F hF r).action.action ⟶
      (trivialEquivariantDMStack L hL r).action.action) : StackOver.Hom (OnBase F) (OnBase L) :=
  coherentActionUnderlyingMap Tor(k, r) F (trivialEquivariantDMStack F hF r).action L
    (trivialEquivariantDMStack L hL r).action t

/-- The virtual class of an obstruction theory on a stack with trivial action, in localized
equivariant Chow. -/
def IsLiftedVirtualClass {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (E : RelativePerfectObstructionTheory str(k,F).left hF.1 (fieldBase_smoothAlgebraicStackOfDimension k).1)
    {r₁ r₀ : ℕ} (H : BehrendFantechiConeWitness hF (fieldBase_smoothAlgebraicStackOfDimension k)
      str(k,F) E r₁ r₀)
    (y : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r)) : Prop :=
  ∃ (e : _) (he : IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, r)) F F
      (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val) (𝟙 _) e),
    y = localizedHomogeneousChowClass (trivialEquivariantDMStack F hF r) _
      (trivialEquivariantChowLift r F hF he _
        (behrendFantechiVirtualClass hF (fieldBase_smoothAlgebraicStackOfDimension k) str(k,F) E H))

/-- The defining condition of `IsLiftedVirtualClass`. -/
theorem isLiftedVirtualClass_iff {k : Type} [Field k] {r : ℕ}
    {F : FppfSliceStack (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {E} {r₁ r₀ : ℕ} {H : BehrendFantechiConeWitness hF (fieldBase_smoothAlgebraicStackOfDimension k)
      str(k,F) E r₁ r₀} {y} : IsLiftedVirtualClass r F hF E H y ↔
    ∃ (e : _) (he : IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, r)) F F
        (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val) (𝟙 _) e),
      y = localizedHomogeneousChowClass (trivialEquivariantDMStack F hF r) _
        (trivialEquivariantChowLift r F hF he _
          (behrendFantechiVirtualClass hF (fieldBase_smoothAlgebraicStackOfDimension k) str(k,F) E H)) :=
  (Iff.rfl)

/-- The class `y` in localized equivariant Chow is the virtual class of a full obstruction theory on
`F` lifting the restriction of a truncated obstruction arrow `φ` of `L`. -/
def IsRestrictedObstructionClass {k : Type} [Field k] (r : ℕ)
    (L : FppfSliceStack (Spec (CommRingCat.of k))) (hL : IsSeparatedDMFiniteType (OnBase L))
    (C : RelativeDmCotangentPresentation (OnBase L).toBase)
    {M : DerivedCategory (DifferentialStackModules (OnBase L).X)}
    (φ : M ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject hL.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack))
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (t : (trivialEquivariantDMStack F hF r).action.action ⟶
      (trivialEquivariantDMStack L hL r).action.action)
    (y : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r)) : Prop :=
  ∃ (cell : ((trivialActionMap r L hL F hF t).left ≫ (OnBase L).toBase :
      (OnBase F).X.toSchPseudofunctor ⟶ (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
        str(k,F).left ≫ 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
    (E : RelativePerfectObstructionTheory str(k,F).left hF.1
      (fieldBase_smoothAlgebraicStackOfDimension k).1) (r₁ r₀ : ℕ)
    (H : BehrendFantechiConeWitness hF (fieldBase_smoothAlgebraicStackOfDimension k)
      str(k,F) E r₁ r₀),
    LiftsTruncatedArrow hL.1 hF.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      (trivialActionMap r L hL F hF t).left cell C φ E ∧ IsLiftedVirtualClass r F hF E H y

/-- The defining condition of `IsRestrictedObstructionClass`. -/
theorem isRestrictedObstructionClass_iff {k : Type} [Field k] {r : ℕ}
    {L : FppfSliceStack (Spec (CommRingCat.of k))} {hL : IsSeparatedDMFiniteType (OnBase L)}
    {C : RelativeDmCotangentPresentation (OnBase L).toBase}
    {M : DerivedCategory (DifferentialStackModules (OnBase L).X)}
    {φ : M ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject hL.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)}
    {F : FppfSliceStack (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {t : (trivialEquivariantDMStack F hF r).action.action ⟶
      (trivialEquivariantDMStack L hL r).action.action}
    {y : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r)} :
    IsRestrictedObstructionClass r L hL C φ F hF t y ↔
      ∃ (cell : ((trivialActionMap r L hL F hF t).left ≫ (OnBase L).toBase :
      (OnBase F).X.toSchPseudofunctor ⟶ (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
        str(k,F).left ≫ 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
    (E : RelativePerfectObstructionTheory str(k,F).left hF.1
      (fieldBase_smoothAlgebraicStackOfDimension k).1) (r₁ r₀ : ℕ)
    (H : BehrendFantechiConeWitness hF (fieldBase_smoothAlgebraicStackOfDimension k)
      str(k,F) E r₁ r₀),
    LiftsTruncatedArrow hL.1 hF.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      (trivialActionMap r L hL F hF t).left cell C φ E ∧ IsLiftedVirtualClass r F hF E H y :=
  (Iff.rfl)

end HodgeAtoms

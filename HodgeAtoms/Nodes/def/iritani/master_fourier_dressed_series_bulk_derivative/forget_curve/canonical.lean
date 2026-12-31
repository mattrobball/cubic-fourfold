module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api

public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
open scoped Bicategory
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Both arrows are obtained by forming mixed spaces of equivariant lifts of
first-marking stabilization and its last marked section, in the standard frame. -/
def MixedForgetCanonicalPair (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] (n s : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {A L : StackOver S} (q : StackOver.Hom A L) (b : StackOver.Hom L A) : Prop :=
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let H := stableMapEquivariantChowStack Y T hT (n + 2) β (𝟙 T)
  let K := stableMapEquivariantChowStack Y T hT (n + 1) β (𝟙 T)
  let a := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s+1) (by omega)
  A = a.mixed (stackActionQuotientForget T H.stack H.action) ∧
  L = a.mixed (stackActionQuotientForget T K.stack K.action) ∧
  ∃ (hs : β ≠ 0 ∨ 3 ≤ n + 1)
    (σ : ForgettingMarkedSection Y (n + 1) β hs (Fin.last n))
    (f : H.action.action ⟶ K.action.action) (g : K.action.action ⟶ H.action.action),
    let u := coherentActionUnderlyingMap T H.stack H.action K.stack K.action f
    let w := coherentActionUnderlyingMap T K.stack K.action H.stack H.action g
    let p := (actualStabilizationStableRange Y (n + 1) β hs).2.val.2.1
    let D := (stableMapDMRealization Y (n + 2) β).X.toSchPseudofunctor
    let C := (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor
    Nonempty ((show D ⟶ C from u.left) ≅ (show D ⟶ C from p.left)) ∧
    Nonempty ((show C ⟶ D from w.left) ≅ (show C ⟶ D from σ.hom.left)) ∧
    HEq q (stackActionMixedQuotientMapAlong T H.stack H.action a.classifying K.stack K.action f) ∧
    HEq b (stackActionMixedQuotientMapAlong T K.stack K.action a.classifying H.stack H.action g)

/-- Characterization by the two coherent lifts on the standard pair. -/
theorem mixedForgetCanonicalPair_iff (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] (n s : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {A L : StackOver S} (q : StackOver.Hom A L) (b : StackOver.Hom L A) :
    MixedForgetCanonicalPair Y n s β q b ↔
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let H := stableMapEquivariantChowStack Y T hT (n + 2) β (𝟙 T)
  let K := stableMapEquivariantChowStack Y T hT (n + 1) β (𝟙 T)
  let a := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s+1) (by omega)
  A = a.mixed (stackActionQuotientForget T H.stack H.action) ∧
  L = a.mixed (stackActionQuotientForget T K.stack K.action) ∧
  ∃ (hs : β ≠ 0 ∨ 3 ≤ n + 1)
    (σ : ForgettingMarkedSection Y (n + 1) β hs (Fin.last n))
    (f : H.action.action ⟶ K.action.action) (g : K.action.action ⟶ H.action.action),
    let u := coherentActionUnderlyingMap T H.stack H.action K.stack K.action f
    let w := coherentActionUnderlyingMap T K.stack K.action H.stack H.action g
    let p := (actualStabilizationStableRange Y (n + 1) β hs).2.val.2.1
    let D := (stableMapDMRealization Y (n + 2) β).X.toSchPseudofunctor
    let C := (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor
    Nonempty ((show D ⟶ C from u.left) ≅ (show D ⟶ C from p.left)) ∧
    Nonempty ((show C ⟶ D from w.left) ≅ (show C ⟶ D from σ.hom.left)) ∧
    HEq q (stackActionMixedQuotientMapAlong T H.stack H.action a.classifying K.stack K.action f) ∧
    HEq b (stackActionMixedQuotientMapAlong T K.stack K.action a.classifying H.stack H.action g) := Iff.rfl

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry AlgebraicTopology.Singular
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "S" => Spec (CommRingCat.of ℂ)

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (n s : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (i : Fin n)
    {M : StackOver S} (L : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor))

/-- The marked line on the standard mixed space, with its quotient origin. -/
def IsMixedMarkedLine : Prop :=
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let q := stackActionQuotientForget T X.stack X.action
  let a := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s+1) (by omega)
  M = a.mixed q ∧
    ∃ J : StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X,
      IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i J ∧
      HEq L (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left J))

/-- Read the quotient presentation of a mixed marked line. -/
theorem isMixedMarkedLine_iff :
    IsMixedMarkedLine Y n s β i (M := M) L ↔
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let q := stackActionQuotientForget T X.stack X.action
  let a := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s+1) (by omega)
  M = a.mixed q ∧
    ∃ J : StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X,
      IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i J ∧
      HEq L (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left J)) :=
  Iff.rfl

/-- Extract the geometric cotangent operation at one index. -/
theorem geometricBorelStage_markedLine [MulAction ℂˣ (ComplexPoint Y.over)]
    {C : Type*} (A : FiniteBorelDescendantStage C n s (2*s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (x : C) (h : IsGeometricStableMapBorelStage Y n β s (A.reindex (fun _ : PUnit.{1} => x))) :
    ∃ (F : SheafOfModules.{1} (structureSheaf (A.M x).X.toSchPseudofunctor))
      (hF : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (A.M x).X.toSchPseudofunctor) F),
      IsMixedMarkedLine Y n s β i (M := A.M x) F ∧
      A.psi x i = @firstChernChowOperation ℂ _ (A.M x) (A.hM x) F hF := by
  let D := A.reindex (fun _ : PUnit.{1} => x)
  change ∃ (F : SheafOfModules.{1} (structureSheaf (D.M PUnit.unit).X.toSchPseudofunctor))
      (hF : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (D.M PUnit.unit).X.toSchPseudofunctor) F),
      IsMixedMarkedLine Y n s β i (M := D.M PUnit.unit) F ∧
      D.psi PUnit.unit i =
        @firstChernChowOperation ℂ _ (D.M PUnit.unit) (D.hM PUnit.unit) F hF
  change IsGeometricStableMapBorelStage Y n β s D at h
  obtain ⟨-, _, _, _, r₁, r₀, B, H, _, _, _, _, _, hB, H', _, hSA⟩ := h
  obtain ⟨-, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, -, -, hInt, hNoeth,
    hProj, hFT, hP, br, ev, marks, lines, inv, hstage_eq⟩ := hSA
  rw [hstage_eq]
  exact ⟨_, inv i, ⟨rfl, (lines i).val, (lines i).property, HEq.rfl⟩, rfl⟩

end HodgeAtoms

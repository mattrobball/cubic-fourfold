module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_projection
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.normalization_character
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLowerShriek
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_finite
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}


attribute [local irreducible] Sheaf.modulePullback
set_option backward.isDefEq.respectTransparency false

variable (S : ShortComplex (ModEt[schemeStack Y.scheme])) (hs : S.ShortExact)
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) S.X₁)
    (hA : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) S.X₂)
    (hB : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) S.X₃)
    {Q : StackOver (Spec (CommRingCat.of ℂ))} (hQ : IsSeparatedDMFiniteType Q)

include hs hA hB in
/-- Use a prescribed resolution on the target to represent the index after
proper pushforward from the matching stack. -/
theorem qrrFlowGRRCommonResolution
    (ga : ∃ s : S.X₂.GeneratingSections, s.IsFiniteType)
    (gb : ∃ s : S.X₃.GeneratingSections, s.IsFiniteType)
    (U : StableMapUniversalCurve Y n β)
    (f : StackOver.Hom Q (stableMapDMRealization Y n β))
    (hf : IsProperMorphismDMStacks hQ (stableMapDMRealization_dm Y n β) f) :
    let hM := (stableMapDMRealization_dm Y n β).1
    let F := SheafOfModules.restrictScalars.{1}
      (structureSheafComparison (stableMapDMRealization Y n β).X).hom
    ∃ (A B : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X) (a b : ℕ)
      (ha : ∀ x t, (A.pullback x).rank t = a) (hb : ∀ x t, (B.pullback x).rank t = b),
      Nonempty (F.obj (stackFiniteLocallyFree_toEtale A) ≅ U.pushPull hM S.X₂) ∧
      Nonempty (F.obj (stackFiniteLocallyFree_toEtale B) ≅ U.pushPull hM S.X₃) ∧
      ∀ (k : ℕ) (m : ℤ) (x : rationalChowGroup Q.X m),
        chowProperPushforward ℂ (m - (k : ℤ)) hQ (stableMapDMRealization_dm Y n β) f hf
          (((dmStackChernCharacter Q hQ).1 (stackFiniteLocallyFree_pullback f.left A) a
            (stackFiniteLocallyFree_pullback_rank f.left A a ha) k m -
            (dmStackChernCharacter Q hQ).1 (stackFiniteLocallyFree_pullback f.left B) b
            (stackFiniteLocallyFree_pullback_rank f.left B b hb) k m) x) =
        stableMapIndexChernCharacter n β S.X₁ hV k m
          (chowProperPushforward ℂ m hQ (stableMapDMRealization_dm Y n β) f hf x) := by
  intro hM F
  obtain ⟨a,A,ha,ea⟩ := exists_pushPull_generated_representation U hM S.X₂ hA ga
    (isFiniteLocallyFree_pushPull U hM S.X₂ hA ga)
  obtain ⟨b,B,hb,eb⟩ := exists_pushPull_generated_representation U hM S.X₃ hB gb
    (isFiniteLocallyFree_pushPull U hM S.X₃ hB gb)
  let R : StableMapIndexResolution U hM S.X₁ :=
    ⟨S.X₂,S.X₃,S.f,S.g,S.zero,hs,hA,hB,ga,gb,A,B,ea,eb,a,b,ha,hb⟩
  refine ⟨A,B,a,b,ha,hb,ea,eb,?_⟩
  intro k m x
  rw [stableMapIndexChernCharacter_eq U S.X₁ hV R k m, R.chernCharacter_def k m,
    LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  have proj := dmStackChernCharacter_properPushforward hQ (stableMapDMRealization_dm Y n β) f hf
  exact congrArg₂ (· - ·) (proj A a ha k m x) (proj B b hb k m x)

include hs hV hA hB in
/-- Whitney subtraction for the value of the same resolution at the node. -/
theorem qrrFlowGRRNodeValue
    (ev : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (V A B : StackFiniteLocallyFreeModule Q.X) (v a b : ℕ)
    (hv : ∀ x t, (V.pullback x).rank t = v) (ha : ∀ x t, (A.pullback x).rank t = a)
    (hb : ∀ x t, (B.pullback x).rank t = b) :
    let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison Q.X).hom
    let P := Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism ev
      (schemeStack_isDeligneMumford Y.scheme) hQ.1)
    ∀ (_ : F.obj (stackFiniteLocallyFree_toEtale V) ≅ P.obj S.X₁)
      (_ : F.obj (stackFiniteLocallyFree_toEtale A) ≅ P.obj S.X₂)
      (_ : F.obj (stackFiniteLocallyFree_toEtale B) ≅ P.obj S.X₃) (k : ℕ) (m : ℤ),
      (dmStackChernCharacter Q hQ).1 A a ha k m - (dmStackChernCharacter Q hQ).1 B b hb k m =
        (dmStackChernCharacter Q hQ).1 V v hv k m := by
  intro F P eV eA eB k m
  let φ := inducedEtaleRingedToposMorphism ev (schemeStack_isDeligneMumford Y.scheme) hQ.1
  have : P.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  have h : (S.map P).ShortExact :=
    modulePullback_shortExact_of_finiteLocallyFree _ _ φ S hs hV hA hB
  obtain ⟨f,g,w,he⟩ := qrrFlowZero_restrict Q.X (S.map P) h V A B eV eA eB
  rw [((chernOperations_whitney Q hQ).2 V A B v a b hv ha hb f g w he).2 k m,
    add_sub_cancel_right]

end HodgeAtoms.Stack

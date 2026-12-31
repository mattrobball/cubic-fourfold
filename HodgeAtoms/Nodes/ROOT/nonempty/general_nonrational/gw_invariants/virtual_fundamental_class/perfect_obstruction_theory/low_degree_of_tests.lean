module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_homology_of_comparison_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift

/-! # The low degree conditions on the square of the absolute theory

The comparison with lifting problems on the universal square of stable maps of degree `β` shows that
the obstruction complex maps to the cotangent complex by an isomorphism on `H⁰` and an epimorphism on
`H⁻¹`. Here this is recorded together with the values of the target map. -/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr₁[" M ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) M)
local notation "pr₂[" C ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) C)

set_option cleanup.letToHave false in
/-- On a universal square of stable maps of degree `β` which satisfies the comparison with lifting
problems there are a target map `F` with the prescribed values on the tautological curve and a
normalized trace, for which the obstruction complex maps to the cotangent complex by an isomorphism
on `H⁰` and an epimorphism on `H⁻¹`. -/
theorem exists_stableMapObstructionComplexWith_of_tests (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1))
    (eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (H : cotangentObstructionComparisonOnTests Y n β p q h iU eAbs) :
    let S : Scheme := Spec (.of ℂ)
    let moduli := stableMapDMRealization Y n β
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
    let y := schemeStackMap Y.structureMap
    ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
      (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
      (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
      (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
      (hc : hasAffineNodalSchemeCharts π),
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
      IsNormalizedSchemeTraceFamily tr ∧
      StableMapObstructionComplexWith Y.structureMap p q π ρ (twoFibreProductComm p q)
        hM hU hB hC hρ h F eF system hc
        (fun condition => ∀ a a' aS, condition a a' aS)
        (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Mod[M]) 0).map φ) ∧
          Epi ((DerivedCategory.homologyFunctor (Mod[M]) (-1)).map φ)) := by
  intro S moduli M U π ρ y
  have hd := (cotangentObstructionComparisonOnTests_iff Y n β p q h iU eAbs).mp H
  refine hd.elim fun hM h₁ => h₁.elim fun hU h₂ => h₂.elim fun hB h₃ =>
    h₃.elim fun hC h₄ => h₄.elim fun b h₅ => h₅.elim fun F h₆ =>
    h₆.elim fun eF h₇ => h₇.elim fun hp h₈ => h₈.elim fun hρ h₉ =>
    h₉.elim fun tr h₁₀ => h₁₀.elim fun system h₁₁ => h₁₁.elim fun hc data => ?_
  have hb := data.2.2.2.1
  have tests := data.2.2.2.2.2
  have hiso := tests.2.2.1
  refine ⟨hM, hU, hB, hC, F, eF, hρ, tr, system, hc, data.1, data.2.2.2.2.1, ?_⟩
  refine (stableMapObstructionComplexWith_iff Y.structureMap p q _ _
    (twoFibreProductComm p q) hM hU hB hC hρ h F eF system hc _ _).mpr ?_
  have hperf := stableMapObstructionAmplitudeOfUniversalLift Y n β p q hM hU h F data.2.1 _ hiso
  refine ⟨tests.2.1, hiso, hperf, ?_⟩
  intro a a' aS
  refine (tests.2.2.2 a a' aS).elim fun hbc projected =>
    projected.elim fun hproj comparison => ?_
  have hh := stableMapHomologyOfTests (moduli := stableMapDMRealization Y n β)
    Y.structureMap p q b F hM hB hU hp _ _ _ _ hb hperf comparison.1 comparison.2
  exact ⟨hbc, hproj, hh.1.1, hh.1.2⟩

end HodgeAtoms.Stack

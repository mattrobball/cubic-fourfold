module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_homology_of_comparison_family

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.satisfies_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api.stable_map_universal_square_comparison_to_extra

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.satisfies_stable_map_obstruction_theory
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.SquareZeroLiftingTest
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.Data.FinEnum.Option
public import Mathlib.RingTheory.Henselian
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The stable-map comparison square admits selected realizing maps and trace descent data for
which the resulting obstruction complex is perfect of amplitude `[-1, 0]`, and the cotangent
morphism built from those choices induces an isomorphism on `h^0` and an epimorphism on `h^{-1}`.
Its lift naturality and obstruction-group identification agree with the Čech derivation cocycle
for square-zero lifting problems whose source and target schemes are affine. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory"]
theorem stableMapPerfectObstructionTheory
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    stableMapUniversalSquareWith Y n β (some (fun {B C} p q =>
      let S : Scheme := Spec (.of ℂ)
      let moduli := stableMapDMRealization Y n β
      let M := moduli.X
      let U := twoFibreProductStack p q
      let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
      let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
      let y := schemeStackMap Y.structureMap
      ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
        (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
        (h : StackInGroupoids.Hom C (schemeStack S))
        (b : StackInGroupoids.Hom B (schemeStack S))
        (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
        (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
        (hp : HasSeparatedUnramifiedDiagonal p)
        (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
        (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
        (hc : hasAffineNodalSchemeCharts π),
        IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
        Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
        Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
        IsNormalizedSchemeTraceFamily tr ∧
        nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
        SatisfiesStableMapObstructionTheory (moduli := moduli) Y.structureMap p q
          hM hU hB hC h b F eF hp hρ tr system hc (fun _ _ _ _ => True))) := by
  have hComparison := cotangentObstructionComparisonTests Y n β
  refine stableMapUniversalSquareComparisonToExtra ?_ hComparison
  intro B C p q h iU eAbs hcmp
  have hd := (cotangentObstructionComparisonOnTests_iff Y n β p q h iU eAbs).mp hcmp
  refine hd.elim fun hM h₁ => h₁.elim fun hU h₂ => h₂.elim fun hB h₃ =>
    h₃.elim fun hC h₄ => h₄.elim fun b h₅ => h₅.elim fun F h₆ =>
    h₆.elim fun eF h₇ => h₇.elim fun hp h₈ => h₈.elim fun hρ h₉ =>
    h₉.elim fun tr h₁₀ => h₁₀.elim fun system h₁₁ => h₁₁.elim fun hc data => ?_
  have hF := data.2.1
  have hb := data.2.2.2.1
  have tests := data.2.2.2.2.2
  have hiso := tests.2.2.1
  refine ⟨hM, hU, hB, hC, h, b, F, eF, hp, hρ, tr, system, hc, hF, data.2.2.1, hb,
    data.2.2.2.2.1, tests.1, ?_⟩
  refine (satisfiesStableMapObstructionTheory_iff (moduli := stableMapDMRealization Y n β)
    Y.structureMap p q hM hU hB hC h b F eF hp hρ tr system hc _).mpr ?_
  refine (stableMapObstructionComplexWith_iff Y.structureMap p q _ _
    (twoFibreProductComm p q) hM hU hB hC hρ h F eF system hc _ _).mpr ?_
  have hperf := stableMapObstructionAmplitudeOfUniversalLift Y n β p q hM hU h F hF _ hiso
  refine ⟨tests.2.1, hiso, hperf, ?_⟩
  intro a a' aS
  refine (tests.2.2.2 a a' aS).elim fun hbc projected =>
    projected.elim fun hproj comparison => ?_
  have hh := stableMapHomologyOfTests (moduli := stableMapDMRealization Y n β)
    Y.structureMap p q b F hM hB hU hp _ _ _ _ hb hperf comparison.1 comparison.2
  exact ⟨hbc, hproj, hh.1.1, hh.1.2, comparison.1, hh.2, True.intro⟩

end HodgeAtoms.Stack

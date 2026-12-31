module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_homology_of_comparison_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.satisfies_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pot_fixed_data

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false in
/-- Choose an obstruction theory whose absolute target lift agrees with the
particular comparison of the universal curves in the cotangent square. -/
theorem stableMapRelativePOT_of_comparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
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
    (b₀ : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (hp₀ : p.vcomp b₀ = (stableMapDMRealization Y n β).toBase)
    (hq₀ : q.vcomp b₀ = h)
    (hdim : IsAlgebraicStack B →
      SmoothAlgebraicStackOfDimension (⟨B, b₀⟩ : StackOver (Spec (.of ℂ))) ((n : ℤ) - 3))
    (hcmp : cotangentObstructionComparisonOnTests Y n β p q h iU eAbs) :
    ∃ D : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3)
        (stableMapDMRealization Y n β) p q
        (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F),
      D.b = b₀ ∧ D.h = h ∧
        IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs D.F := by
  have hd := (cotangentObstructionComparisonOnTests_iff Y n β p q h iU eAbs).mp hcmp
  refine hd.elim fun hM h₁ => h₁.elim fun hU h₂ => h₂.elim fun hB h₃ =>
    h₃.elim fun hC h₄ => h₄.elim fun b h₅ => h₅.elim fun F h₆ =>
    h₆.elim fun eF h₇ => h₇.elim fun hp h₈ => h₈.elim fun hρ h₉ =>
    h₉.elim fun tr h₁₀ => h₁₀.elim fun system h₁₁ => h₁₁.elim fun hc data => ?_
  have hF := data.2.1
  have hb := data.2.2.2.1
  have tests := data.2.2.2.2.2
  have hiso := tests.2.2.1
  have hs : SatisfiesStableMapObstructionTheory (moduli := stableMapDMRealization Y n β)
      Y.structureMap p q hM hU hB hC h b F eF hp hρ tr system hc (fun _ _ _ _ => True) := by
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
  obtain ⟨D, hDb, hDh, hDF⟩ := stableMapRelativePOTData_on_square_fixed
    Y n β b₀ _ (hdim hB) p q hp₀ hM hU hB hC h hq₀ b F eF hp hρ tr system hc
    hF data.2.2.2.2.1 tests.1 hs
  refine ⟨D, hDb, hDh, ?_⟩
  rw [hDF]
  exact data.1

end HodgeAtoms.Stack

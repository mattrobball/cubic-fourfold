module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.prestable_curve_stack_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.slice_restriction_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pot_of_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.stable_map_relabeling_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.canonical_comparison

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.coherent_slice_comparison
public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

set_option cleanup.letToHave false in
/-- Realize the marking permutation on the comparison used to evaluate the universal map. -/
theorem exists_stableMapRelabelingData_onComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    stableMapUniversalSquareWith Y n β none (some (fun {_B _C} p q h iU eAbs =>
      ∃ D : StableMapRelativePOTData (U := twoFibreProductStack p q)
          Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
          (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
          (twoFibreProductComm p q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F),
        D.h = h ∧ IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs D.F ∧
          Nonempty (StableMapRelabelingData Y n β σ D.b D.h p q D.F (twoFibreProductComm p q)))) := by
  have h := cotangentObstructionComparisonTests Y n β
  rw [stableMapUniversalSquareWith_eq] at h ⊢
  refine h.elim fun p₀ h₁ => h₁.elim fun mp h₂ => h₂.elim fun hBG h₃ =>
    h₃.elim fun hBS h₄ => h₄.elim fun hCG h₅ => h₅.elim fun hCS h₆ =>
    h₆.elim fun iM h₇ => h₇.elim fun iB h₈ => h₈.elim fun iC h₉ =>
    h₉.elim fun p h₁₀ => h₁₀.elim fun q h₁₁ => h₁₁.elim fun bCurve h₁₂ =>
    h₁₂.elim fun ib h₁₃ => h₁₃.elim fun ip h₁₄ => h₁₄.elim fun iq hData => ?_
  refine ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hData.1, hData.2.1, hData.2.2.1, hData.2.2.2.1, hData.2.2.2.2.1, hData.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hc := hData.2.2.2.2.2.2.2.2.2.2
  refine hc.elim fun hUG ha => ha.elim fun hUS hb =>
    hb.2.2.2.elim fun iU hi => hi.elim fun eAbs he =>
    he.elim fun eπ hep => hep.elim fun ep' hFinal => ?_
  have hp₀ := StackOver.sliceRestriction_over
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    hBG (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    hBS hData.1 hData.2.1 p₀ p ip
  have hq₀ := StackOver.sliceRestriction_over hCG hBG hCS hBS hData.2.2.1 hData.2.1
    ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) q iq
  refine ⟨hUG, hUS, hb.1, hb.2.1, hb.2.2.1,
    iU, eAbs, eπ, ep', hFinal.1, hFinal.2.1, hFinal.2.2.1, hFinal.2.2.2.1,
    hFinal.2.2.2.2.1, ?_⟩
  refine relabelDataOfCanonicalComparison Y n β σ
    (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
    (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
    _ _ _ iU _
    (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).toBase
    hp₀ hq₀ (fun hB => ⟨hB, prestableCurveStack_smooth n hBG hBS,
      fun x => prestableCurveStack_relativeDimension n ℂ hBG hBS x⟩) hFinal.2.2.2.2.2 ?_
  letI := degreeStableMapProperty_isClosed Y n β
  refine relabelDataOfSliceComparison Y n β σ p₀ mp hBG hBS hCG hCS iM iB iC p q ip iq
    hData.1 hData.2.1 hData.2.2.1 iU eAbs eπ ep' hFinal.2.2.1 hFinal.2.2.2.1
    hFinal.2.2.2.2.1 _ _ ?_ ?_ ?_ _ ?_
  · exact (fun {X₁ X₂ Y₁ : SchPseudofunctor.{0}} (hX : X₁ = X₂)
          (u : X₁ ⟶ Y₁) =>
          show HEq (Eq.rec (motive := fun X _ => X ⟶ Y₁) u hX) u from by
            cases hX; rfl) (Y₁ := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X.toSchPseudofunctor)
            (X₁ := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (X₂ := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
            (congrArg sliceExtension rfl) p
  · exact HEq.rfl
  · exact (fun {X₁ X₂ Y₁ Z₁ : SchPseudofunctor.{0}} (hX : X₁ = X₂)
          (u : X₁ ⟶ Y₁) (v : Z₁ ⟶ Y₁) =>
          show TauCeti.Stack.twoFiberProduct u v = TauCeti.Stack.twoFiberProduct
            (Eq.rec (motive := fun X _ => X ⟶ Y₁) u hX) v from by
              cases hX; rfl) (Y₁ := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X.toSchPseudofunctor)
            (X₁ := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
            (X₂ := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
            (congrArg sliceExtension rfl) p q

  · with_reducible exact Eq.refl _

end HodgeAtoms.Stack

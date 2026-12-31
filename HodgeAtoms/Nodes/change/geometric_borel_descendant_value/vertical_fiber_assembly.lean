module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_represented
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
import Mathlib.Data.Fintype.BigOperators

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

/-- Assemble the evaluation comparisons over individual ordinary homology
classes. Distinct fibre degrees may have the same pushforward. -/
theorem verticalFiberAssembly (W V : SmoothProjectiveComplexVariety)
    (j : W.over ⟶ V.over) [IsClosedImmersion j.left]
    (d : effectiveNumericalCurveClasses W.structureMap)
    (a : effectiveNumericalCurveClasses V.structureMap)
    (ha : properNumericalCurvePushforward j.left j.w d.val = a.val)
    {A G : Type*} [AddCommMonoid G] (R : A → Prop)
    (L : IntegralSingularHomology 2 (ComplexPoint V.over) → G)
    (D : representedStableMapNumericalFiber W d → A → G) :
    let J := IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j)
    let S := (representedStableMapHomologyClasses_finite V a).toFinset
    let I := fun c : IntegralSingularHomology 2 (ComplexPoint V.over) =>
      {b : IntegralSingularHomology 2 (ComplexPoint W.over) //
        b ∈ representedStableMapHomologyClasses W.over d ∧ c = J b}
    let x := fun c (b : I c) => (⟨(d,b.val),
      (mem_representedStableMapNumericalFiber W d _).mpr ⟨b.property.1,rfl⟩⟩ :
        representedStableMapNumericalFiber W d)
    (∀ c ∈ representedStableMapHomologyClasses V.over a,
      ∃ (_ : Fintype (I c)) (f : I c → A), (∀ b, R (f b)) ∧
        L c = ∑ b, D (x c b) (f b)) →
    ∃ f : representedStableMapNumericalFiber W d → A, (∀ b, R (f b)) ∧
      (∑ c ∈ S, L c) = ∑ b, D b (f b) := by
  classical
  intro J S I x H
  have h (c : S) := H c.val ((Set.Finite.mem_toFinset _).mp c.property)
  choose inst f hf he using h
  let e : (Σ c : S, I c.val) ≃ representedStableMapNumericalFiber W d :=
    { toFun := fun z => x z.1.val z.2
      invFun := fun b => by
        have hb := (mem_representedStableMapNumericalFiber W d _).mp b.property
        have h₁ : b.val.2 ∈ representedStableMapHomologyClasses W.over d := by
          exact (congrArg (fun a => b.val.2 ∈ representedStableMapHomologyClasses W.over a) hb.2).mp hb.1
        exact ⟨⟨J b.val.2, (Set.Finite.mem_toFinset _).mpr
          (representedClass_inclusion W V j d a ha h₁)⟩, ⟨b.val.2,h₁,rfl⟩⟩
      left_inv := by
        rintro ⟨⟨c,hc⟩,⟨b,hb⟩⟩
        have hcb : c = J b := hb.2
        subst c
        rfl
      right_inv := by
        rintro ⟨⟨d',b⟩,hb⟩
        have h₂ : d' = d := ((mem_representedStableMapNumericalFiber W d _).mp hb).2
        subst d'
        rfl }
  let F := fun b => f (e.symm b).1 (e.symm b).2
  refine ⟨F, fun b => hf _ _, ?_⟩
  rw [← Finset.sum_attach, ← e.sum_comp (fun b => D b (F b)), Fintype.sum_sigma]
  change (∑ c : S, L c.val) = _
  refine Finset.sum_congr rfl fun c _ => (he c).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  exact congrArg (fun z : Σ c : S, I c.val => D (x c.val b) (f z.1 z.2))
    (e.symm_apply_apply ⟨c,b⟩).symm

end HodgeAtoms

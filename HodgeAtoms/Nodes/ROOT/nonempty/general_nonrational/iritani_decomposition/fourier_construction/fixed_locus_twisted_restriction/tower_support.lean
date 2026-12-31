module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
namespace HodgeAtoms

/-- A nonzero Chow class on the matching stack of the occupied arms forces the glued homology
class to be represented in the total degree, when the arms left out have degree zero. -/
theorem bigJFixed_tower_support (F Y : SmoothProjectiveComplexVariety)
    (f : F.over ⟶ Y.over) [IsClosedImmersion f.left] {s n : ℕ}
    (e : effectiveNumericalCurveClasses F.structureMap)
    (d : Fin s → effectiveNumericalCurveClasses Y.structureMap) (u : Fin n ↪ Fin s)
    (d₀ : effectiveNumericalCurveClasses Y.structureMap)
    (dFree : ∀ i, i ∉ Set.range u → d i = 0)
    (hdeg : numericalInclusionPushforward f.left (Over.w f) e + ∑ i, d i = d₀)
    (b : ↥(representedStableMapNumericalFiber F e))
    (a : ∀ j, ↥(representedStableMapNumericalFiber Y (d (u j)))) :
    let glue := (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b.val.2) +
      ∑ j, (a j).val.2
    let point := Over.mk (𝟙 (Spec (.of ℂ)))
    ∀ (m : ℕ) (Q : StackOver (Spec (.of ℂ))) (_ : IsSeparatedDMFiniteType Q)
      (_ : (Q.sliceProperty.prop ⟨op point⟩).FullSubcategory →
        ((degreeStableMapProperty Y m glue).prop ⟨op point⟩).FullSubcategory)
      (k : ℤ) (x : rationalChowGroup Q.X k), x ≠ 0 →
      glue ∈ representedStableMapHomologyClasses Y.over d₀ := by
  intro glue point
  let W : Fin (n+1) → SmoothProjectiveComplexVariety :=
    Fin.cons (α := fun _ => SmoothProjectiveComplexVariety) F (fun _ => Y)
  let inc : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
    f (fun _ => 𝟙 Y.over)
  let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
    Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
      b.val.2 (fun j => (a j).val.2)
  have he : (∑ i, IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (inc i)) (δ i)) = glue := by
    unfold glue
    rw [Fin.sum_univ_succ]
    apply congrArg₂ (· + ·) rfl
    refine Finset.sum_congr rfl fun j _ => ?_
    change IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (𝟙 Y.over))
      (a j).val.2 = (a j).val.2
    rw [complexAnalytification.map_id, IntegralKronecker.integralHomologyMap_id]
    rfl
  have hd : numericalInclusionPushforward f.left (Over.w f) e + ∑ j, d (u j) = d₀ :=
    (congrArg (numericalInclusionPushforward f.left (Over.w f) e + ·)
      (Fintype.sum_of_injective u u.injective (fun j => d (u j)) d dFree fun _ => rfl)).trans hdeg
  rw [← he, ← hd]
  exact bigJFixed_tuple_support F Y f e (fun j => d (u j)) b a

end HodgeAtoms

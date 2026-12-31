module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

/-- Transfer a property of the chosen absolute comparison to its underlying square,
retaining the same square, slice inclusions, and comparison equivalences. -/
@[blueprint "stable_map_universal_square_comparison_to_extra"]
theorem stableMapUniversalSquareComparisonToExtra
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P : ∀ {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}), Prop}
    {Q : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop}
    (hPQ : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}),
      P p q h iU eAbs → Q p q)
    (h : stableMapUniversalSquareWith Y n β none (some P)) :
    stableMapUniversalSquareWith Y n β (some Q) := by
  rw [stableMapUniversalSquareWith_eq] at h ⊢
  rcases h with ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq, hData⟩
  rcases hData with ⟨hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC,
    hFaithful, hRepP, hRepQ, hFamily, hComparison⟩
  refine ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC,
    hFaithful, hRepP, hRepQ, hFamily, ?_⟩
  rcases hComparison with ⟨hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπNaturality, hpNaturality, hSliceU, hAbsEquivalence,
    hFinal⟩
  rcases hFinal with ⟨hCell, hP⟩
  exact ⟨⟨hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπNaturality, hpNaturality, hSliceU, hAbsEquivalence, hCell⟩,
    hPQ _ _ _ _ _ hP⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change_slice_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- Transfer a property of the chosen absolute comparison to the same square with a
new extra property on the comparison, retaining the square's flatness of `q`. -/
theorem stableMapUniversalSquareWith_extraOnComparison_of_imp
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (_h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (_iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}), Prop}
    {Q : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (_h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (_iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}), Prop}
    (hPQ : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (_h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (_iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}),
      P p q _h _iU eAbs → IsRepresentableWith (HoldsViaSome @Flat) q →
        twoFibreProductObjectwiseCartesian p q → Q p q _h _iU eAbs)
    (h : stableMapUniversalSquareWith Y n β none (some P)) :
    stableMapUniversalSquareWith Y n β none (some Q) := by
  rw [stableMapUniversalSquareWith_eq] at h ⊢
  rcases h with ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq, hData⟩
  rcases hData with ⟨hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC,
    hFaithful, hRepP, hRepQ, hFamily, hComparison⟩
  rcases hComparison with ⟨hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπNaturality, hpNaturality, hSliceU, hAbsEquivalence,
    hFinal⟩
  rcases hFinal with ⟨hCell, hP⟩
  exact ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC,
    hFaithful, hRepP, hRepQ, hFamily,
    hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπNaturality, hpNaturality, hSliceU, hAbsEquivalence,
    hCell, hPQ _ _ _ _ _ hP hRepQ hEquivalence⟩

end HodgeAtoms.Stack

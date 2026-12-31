module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

/-!
# Changing the extra property of the universal comparison square
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false in
/-- An extra property of the universal comparison square may be replaced by any property it implies
when the first map is faithful and the second is flat. -/
theorem stableMapUniversalSquareWith_map_of_faithful_flat
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P Q : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B),
      StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))) →
      ((tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1)) →
      (sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) → Prop}
    (hP : stableMapUniversalSquareWith Y n β none (some P))
    (step : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B) (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}),
      (∀ T : Scheme.{0}, (p.app ⟨op T⟩).toFunctor.Faithful) →
      IsRepresentableWith (HoldsViaSome @Flat) q → P p q h iU eAbs → Q p q h iU eAbs) :
    stableMapUniversalSquareWith Y n β none (some Q) := by
  rw [stableMapUniversalSquareWith_eq] at hP ⊢
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC, hFaithful, hRepP, hRepQ, hFamily,
    hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπ, hp, hSliceU, hAbs, hCell, h⟩ := hP
  exact ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC, hFaithful, hRepP, hRepQ, hFamily,
    hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπ, hp, hSliceU, hAbs, hCell, step _ _ _ _ _ hFaithful hRepQ h⟩

end HodgeAtoms.Stack

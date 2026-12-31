module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

/-- The cotangent descent comparison on the universal square is an isomorphism for
every pair of relative cotangent presentations. -/
theorem universalCotangentSquareComparisonIso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (D : UniversalCotangentMorphismDescentBaseData Y n β p q h iU eAbs) :
    let π := TauCeti.Stack.twoFiberProduct.fst p q
    let p' : StackInGroupoids.Hom (twoFibreProductStack p q) C :=
      TauCeti.Stack.twoFiberProduct.snd p q
    ∀ (P : RelativeDmCotangentPresentation p) (P' : RelativeDmCotangentPresentation p'), IsIso
      (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p p' π q
        (twoFibreProductComm p q) P P').val := by
  intro π p' P P'
  have hrep : IsRepresentableWith (fun _ _ _ => True) q :=
    ⟨D.hFlatQ.1, D.hFlatQ.2.1, fun V v => (D.hFlatQ.2.2 V v).elim fun R _ => ⟨R, trivial⟩⟩
  have hbc0 := stackCotangentFlatBaseChange_sliceSource
    (M := (stableMapDMRealization Y n β).X) (B := B) (C := C)
    (U := twoFibreProductStack p q) (p := p) rfl D.hM D.hB D.hC hrep (Or.inr D.hFlatQ)
    rfl D.hPullback
  obtain ⟨_, _, hIso⟩ := hbc0
  exact hIso P P' inferInstance inferInstance

end HodgeAtoms.Stack

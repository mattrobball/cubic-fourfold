module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

/-- The cotangent conormal cycle value is the reindexed difference of degree-one
generators, as in its definition. -/
theorem cotangentConormalCycleValue_eq (V : C) (a : A.obj.obj (op V)) :
    cotangentConormalCycleValue φ V a =
      ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv).val.app (op V)
        (cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C a)) -
          cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0))) := by rfl

section
variable {P : Sheaf τ CommRingCat.{w}} (l r : B ⟶ P) (μ : P ⟶ B)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
variable (e : (cotangentCochainComplexOfSheafMap φ).homology 0 ≅
  (cotangentCochainComplexOfSheafMap μ).homology (-1))

/-- The diagonal homology comparison predicate unfolded: for every object `V`
and section `b`, the polynomial generator cycle and the conormal cycle have
representatives corresponding under `e`. -/
theorem isCotangentDiagonalHomologyComparison_iff :
    IsCotangentDiagonalHomologyComparison φ l r μ e ↔
      ∀ (V : C) (b : B.obj.obj (op V)),
        ∃ (z : ((cotangentCochainComplexOfSheafMap φ).cycles 0).val.obj (op V))
          (t : ((cotangentCochainComplexOfSheafMap μ).cycles (-1)).val.obj (op V)),
          ((cotangentCochainComplexOfSheafMap φ).iCycles 0).val.app (op V) z =
            (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap φ)).extendXIso
                ComplexShape.embeddingDownNat
                  (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv.val.app
                (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)) ∧
          ((cotangentCochainComplexOfSheafMap μ).iCycles (-1)).val.app (op V) t =
            cotangentConormalCycleValue μ V (r.hom.app (op V) b - l.hom.app (op V) b) ∧
          (e.hom.val.app (op V))
              (((cotangentCochainComplexOfSheafMap φ).homologyπ 0).val.app (op V) z) =
            ((cotangentCochainComplexOfSheafMap μ).homologyπ (-1)).val.app (op V) t :=
  Iff.rfl

end

end HodgeAtoms.Stack

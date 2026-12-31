module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_iso_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.SignFamily.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_iso_compat
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.SignFamily.defs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.SignFamily.two_iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option quotPrecheck false

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

/-- One choice of signs for all tests preserves the family laws and the two-cell
comparison, and upgrades both raw equations to the full class comparison. -/
theorem stableMapCotangentComparisonClasses_of_signed_raw
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    (E : Der moduli.X) (φ : E ⟶ A.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst p q) F hM hU (SDM Y) E TY)
    (h : dmObstructionGroupIdentificationFamilyWith (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst p q) F hM hU (SDM Y) E TY
      (some (fun e' => e' = e)))
    (htwo : dmObstructionEquivTwoIsoCompat p q F hM hU E TY e)
    (neg : ℤ → Bool)
    (hraw : ∀ t : SquareZeroLiftingTest p b,
      StableMapCotangentComparisonRaw y p q b F hM hB hU hp A E φ TY t
        (models t.T t.g) (witnesses t) (e.sign neg)) :
    dmObstructionGroupIdentificationFamilyWith (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst p q) F hM hU (SDM Y) E TY
      (some (fun e' =>
        (∀ t : SquareZeroLiftingTest p b,
          stableMapCotangentComparisonClasses y p q b F hM hB hU hp A E φ TY t
            (models t.T t.g) (witnesses t) e') ∧
        dmObstructionEquivTwoIsoCompat p q F hM hU E TY e')) := by
  obtain ⟨e', laws, rfl⟩ := dmObstructionGroupIdentificationFamilyWith_sign_witness
    (moduli := moduli) (TauCeti.Stack.twoFiberProduct.fst p q) F hM hU (SDM Y) E TY neg e h
  refine ⟨e.sign neg, laws, fun t => ?_, ?_⟩
  · exact stableMapCotangentComparisonClasses_of_raw y p q b F hM hB hU hp A E φ TY t
      (models t.T t.g) (witnesses t) (e.sign neg) (hraw t)
  · exact dmObstructionEquivTwoIsoCompat_sign p q F hM hU E TY e neg htwo

/-- Uniform signs preserve the group laws and give the class equations on every test. -/
theorem stableMapCotangentComparisonClasses_of_signed_tests
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    (E : Der moduli.X) (φ : E ⟶ A.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst p q) F hM hU (SDM Y) E TY)
    (h : dmObstructionGroupIdentificationFamilyWith (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst p q) F hM hU (SDM Y) E TY
      (some (fun e' => e' = e)))
    (neg : ℤ → Bool)
    (hraw : ∀ t : SquareZeroLiftingTest p b,
      StableMapCotangentComparisonRaw y p q b F hM hB hU hp A E φ TY t
        (models t.T t.g) (witnesses t) (e.sign neg)) :
    dmObstructionGroupIdentificationFamilyWith (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst p q) F hM hU (SDM Y) E TY
      (some (fun e' =>
        (∀ t : SquareZeroLiftingTest p b,
          stableMapCotangentComparisonClasses y p q b F hM hB hU hp A E φ TY t
            (models t.T t.g) (witnesses t) e'))) := by
  obtain ⟨e', laws, rfl⟩ := dmObstructionGroupIdentificationFamilyWith_sign_witness
    (moduli := moduli) (TauCeti.Stack.twoFiberProduct.fst p q) F hM hU (SDM Y) E TY neg e h
  refine ⟨e.sign neg, laws, fun t => ?_⟩
  exact stableMapCotangentComparisonClasses_of_raw y p q b F hM hB hU hp A E φ TY t
    (models t.T t.g) (witnesses t) (e.sign neg) (hraw t)

end HodgeAtoms.Stack

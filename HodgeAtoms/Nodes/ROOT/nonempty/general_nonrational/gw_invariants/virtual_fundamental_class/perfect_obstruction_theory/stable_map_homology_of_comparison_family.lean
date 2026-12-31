module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_cech_comparison_bf_lift_conditions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_comparison_at_of_cech_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- On a fixed presentation, the comparison family gives both homology
conditions and testwise comparisons for the same coefficient equivalences. -/
@[blueprint "stable_map_homology_of_comparison_family"]
theorem stableMapHomologyOfComparisonFamily
    {K : Type} [CommRing K] {Y : Scheme.{0}} (y : Y ⟶ Spec (CommRingCat.of K)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of K))}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of K))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    (E : DerivedCategory (Modules moduli.X)) (φ : E ⟶ I.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM (Spec (CommRingCat.of K))) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (hb : Nonempty (Cell(moduli.X, schemeStack (Spec (CommRingCat.of K)); p.vcomp b, moduli.toBase)))
    (hperf : PerfectAmplitudeComplex moduli.X hM E)
    (hnat : bfSquareZeroLiftNaturality hM hB p hp I φ) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst p q
    dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU (SDM Y)
      E TY (some (fun e => stableMapCotangentComparisonFamily y p q b F hM hB hU hp I E φ TY hTY e)) →
    (IsIso ((DerivedCategory.homologyFunctor (Modules moduli.X) 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor (Modules moduli.X) (-1)).map φ)) ∧
    dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU (SDM Y)
      E TY (some (fun e =>
        ∀ (t : SquareZeroLiftingTest p b),
    ∃ hJ : SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack t.T.left).toSchPseudofunctor))
          (comparisonIdeal t.i),
        stableMapCotangentComparisonAt p q F (Spec (CommRingCat.of K)) y hM hB hU hp I E φ TY
          t.i t.hi t.b' t.g.left t.h' t.γ
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 0)
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 1))) := by
  intro U π hfamily
  refine dmObstructionGroupIdentificationFamilyWith.mapAndExtract hfamily ?_
  intro e he
  have htest := stableMapComparisonAtOfCechFamily (moduli := moduli)
    y p q b F hM hB hU hp I E φ TY hTY e he
  have hlift := stableMapCechComparisonBfLiftConditions (moduli := moduli)
    y p q b F hM hB hU hp I E φ TY e hb htest
  exact ⟨bfExtensionCriterion hM hB p hp I E hperf φ hlift hnat, htest⟩

/-- Homology and the comparison at each test follow without any transport of lift witnesses. -/
theorem stableMapHomologyOfTests
    {K : Type} [CommRing K] {Y : Scheme.{0}} (y : Y ⟶ Spec (CommRingCat.of K)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of K))}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of K))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    (E : DerivedCategory (Modules moduli.X)) (φ : E ⟶ I.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (hb : Nonempty (Cell(moduli.X, schemeStack (Spec (CommRingCat.of K)); p.vcomp b, moduli.toBase)))
    (hperf : PerfectAmplitudeComplex moduli.X hM E)
    (hnat : bfSquareZeroLiftNaturality hM hB p hp I φ) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst p q
    dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU (SDM Y)
      E TY (some (fun e =>
        ∀ t : SquareZeroLiftingTest p b,
          ∃ (model : StableMapCurveModel y p q F t.T t.g)
            (w : StableMapLiftWitness y p q b F hM hU TY t model),
            stableMapEvaluateFormula y p q b F hM hU TY t model w ∧
            stableMapCotangentComparisonClasses y p q b F hM hB hU hp I E φ TY t model w e)) →
    (IsIso ((DerivedCategory.homologyFunctor (Modules moduli.X) 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor (Modules moduli.X) (-1)).map φ)) ∧
    dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU (SDM Y)
      E TY (some (fun e =>
        ∀ (t : SquareZeroLiftingTest p b),
    ∃ hJ : SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack t.T.left).toSchPseudofunctor))
          (comparisonIdeal t.i),
        stableMapCotangentComparisonAt p q F (Spec (CommRingCat.of K)) y hM hB hU hp I E φ TY
          t.i t.hi t.b' t.g.left t.h' t.γ
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 0)
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 1))) := by
  intro U π hfamily
  refine dmObstructionGroupIdentificationFamilyWith.mapAndExtract hfamily ?_
  intro e he
  have htest := fun t => Exists.elim (he t) fun model hmodel =>
    Exists.elim hmodel fun w hw =>
      stableMapComparisonAtOfTests y p q b F hM hB hU hp I E φ TY e t model w hw.1 hw.2
  have hlift := stableMapCechComparisonBfLiftConditions (moduli := moduli)
    y p q b F hM hB hU hp I E φ TY e hb htest
  exact ⟨bfExtensionCriterion hM hB p hp I E hperf φ hlift hnat, htest⟩

end HodgeAtoms.Stack

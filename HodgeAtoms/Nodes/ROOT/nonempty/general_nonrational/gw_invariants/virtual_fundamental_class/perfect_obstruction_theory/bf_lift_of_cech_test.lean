module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.fixedSourceClassComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality.api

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

/-- A pointwise Čech comparison gives the lift criterion on that test in the
chosen small derived categories. -/
@[blueprint "bf_lift_of_cech_test"]
theorem bfLiftOfCechTest
    {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    (E : DerivedCategory (Modules moduli.X)) (φ : E ⟶ I.cotangentObject hM hB)
    (TY : Modules (schemeStack Y)) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst p q
    ∀ (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU (SDM Y) E TY)
    (t : SquareZeroLiftingTest p b)
    (hJ : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack t.T.left).toSchPseudofunctor))
      (comparisonIdeal t.i)),
      stableMapCotangentComparisonAt p q F S y hM hB hU hp I E φ TY
        t.i t.hi t.b' t.g.left t.h' t.γ
        (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 0)
        (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 1) →
      let Y := twoFibreProductStack p t.h'
      let q : StackInGroupoids.Hom Y (schemeStack t.T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t.h'
      let D := twoFibreProductStack (X := Y) (Y := schemeStack t.T') (Z := Y) q q
      ∀ (C : RelativeDmCotangentPresentation (X := Y) (S := schemeStack t.T') q)
        (Bpres : RelativeDmCotangentPresentation (X := schemeStack t.T.left) (S := schemeStack t.T')
          (schemeStackMap t.i))
        (AΔ : RelativeDmCotangentPresentation (X := Y) (S := D)
          (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q)),
      let F := dmStackDerivedPullback (X := moduli.X) (X' := schemeStack t.T.left) t.g.left hM (SDM t.T.left)
      let e := (bfSquareZeroCotangentModel hM hB t.i p hp t.g.left t.h' t.γ I C).choose
      bfSquareZeroLiftConditions hM.isAlgebraicStack hB t.i t.hi p hp t.g.left t.h' t.γ I C Bpres AΔ
        (F.map φ ≫ e.hom) := by
  intro U π e_obs t hJ hComp Y₀ q₀ D₀ C Bpres AΔ F_pb e_model
  have hComp' := (stableMapCotangentComparisonAt_iff p q F S y hM hB hU hp I E φ TY
    t.i t.hi t.b' t.g.left t.h' t.γ
    (e_obs.equivAt t.T t.g (comparisonIdeal t.i) hJ 0)
    (e_obs.equivAt t.T t.g (comparisonIdeal t.i) hJ 1)).mp hComp C Bpres AΔ
  obtain ⟨_, hDiffP₀, X, X', j, πX, πX', r, r', fX, hfX, sq, proper, flat,
    _, _, _, _, _, _, coeffModule, evaluate, _, hBij₀, hBij₁, hClassComp⟩ := hComp'
  rw [fixedSourceClassComparison_iff] at hClassComp
  obtain ⟨hToH₁, hToH₀⟩ := hClassComp
  let _ : HasExt.{1} (Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) AddCommGrpCat.{1}) :=
    hasExt_of_enoughInjectives _
  let P₀ := squareZeroObstructionAndExtensions hM.isAlgebraicStack hB t.i t.hi p hp t.g.left t.h' t.γ
    I C Bpres AΔ
  let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ I C Bpres AΔ φ
  let hP := dmStackFibreProduct_isDeligneMumford π t.g.left hU hM (SDM t.T.left)
  let πP : StackInGroupoids.Hom (twoFibreProductStack π t.g.left) (schemeStack t.T.left) :=
    TauCeti.Stack.twoFiberProduct.snd π t.g.left
  let fP : StackInGroupoids.Hom (twoFibreProductStack π t.g.left) (schemeStack Y) :=
    (TauCeti.Stack.twoFiberProduct.fst π t.g.left).vcomp F
  let O_X : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat :=
    ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
  let FJ := (SheafOfModules.toSheaf O_X).obj (fixedSourceChartCoefficientModule t.i t.b' y X πX fX hfX)
  let coeff := (SheafOfModules.toSheaf O_X).mapIso coeffModule
  let globalLifts := fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
    t.i t.hi t.b' y j πX πX' sq proper flat fX hfX
  let eH₀ : (F_pb.obj E ⟶ (DerivedCategory.singleFunctor (Modules (schemeStack t.T.left)) 0).obj
      (comparisonIdeal t.i)) ≃+ Sheaf.H FJ 0 :=
    { Equiv.ofBijective _ hBij₀ with
      map_add' := fun x y => by
        dsimp [Equiv.ofBijective]
        change dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP X r TY
          (comparisonIdeal t.i) coeff 0
          (e_obs.equivAt t.T t.g (comparisonIdeal t.i) hJ 0
            ((x : dmExtGroup hM (SDM t.T.left) t.g.left E (comparisonIdeal t.i) 0) +
              (y : dmExtGroup hM (SDM t.T.left) t.g.left E (comparisonIdeal t.i) 0))) = _
        rw [map_add, dmCohomClassInFixedSource_add] }
  let eH₁ : (F_pb.obj E ⟶ (DerivedCategory.singleFunctor (Modules (schemeStack t.T.left)) (-1)).obj
      (comparisonIdeal t.i)) ≃+ Sheaf.H FJ 1 :=
    { Equiv.ofBijective _ hBij₁ with
      map_add' := fun x y => by
        dsimp [Equiv.ofBijective]
        change dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP X r TY
          (comparisonIdeal t.i) coeff 1
          (e_obs.equivAt t.T t.g (comparisonIdeal t.i) hJ 1
            ((x : dmExtGroup hM (SDM t.T.left) t.g.left E (comparisonIdeal t.i) 1) +
              (y : dmExtGroup hM (SDM t.T.left) t.g.left E (comparisonIdeal t.i) 1))) = _
        rw [map_add, dmCohomClassInFixedSource_add] }
  have hPulledDef := bfSquareZeroPulledClasses_def hM hB t.i t.hi p hp t.g.left t.h' t.γ I C Bpres AΔ φ
  rw [bfSquareZeroLiftConditions_iff, bfLiftConditions_iff]
  refine ⟨?_, ?_⟩
  · have hObsEq : (F_pb.map φ ≫ e_model.hom) ≫ P₀.2.2.1 = 0 ↔ ops.1 = 0 := by
      let shiftIso := ((DerivedCategory.singleFunctors (Modules (schemeStack t.T.left))).shiftIso
        1 (-1) 0 (by simp)).app (comparisonIdeal t.i)
      have h1 : ops.1 = ((F_pb.map φ ≫ e_model.hom) ≫ P₀.2.2.1) ≫ shiftIso.hom := by
        simpa [ops, P₀, F_pb, e_model, shiftIso, Category.assoc] using congrArg Prod.fst hPulledDef
      rw [h1]
      constructor
      · intro h0
        rw [h0, Limits.zero_comp]
      · intro h0
        rw [← Limits.zero_comp (f := shiftIso.hom)] at h0
        exact (cancel_mono shiftIso.hom).mp h0
    rw [hObsEq, ← eH₁.map_eq_zero_iff]
    change dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP X r TY
        (comparisonIdeal t.i) coeff 1
        (e_obs.equivAt t.T t.g (comparisonIdeal t.i) hJ 1 ops.1) = 0 ↔ Nonempty P₀.2.1
    rw [hToH₁, globalLifts.1]
    exact evaluate.nonempty_congr.symm
  · intro hne
    let _ : AddTorsor _ P₀.2.1 := P₀.2.2.2.2.1 hne
    let hneLift : Nonempty {k : X' ⟶ AlgSpace.ofScheme.obj Y //
        j ≫ k = fX ∧ k ≫ AlgSpace.ofScheme.map y = πX' ≫ AlgSpace.ofScheme.map t.b'} :=
      ⟨evaluate hne.some⟩
    let liftTorsor : AddTorsor (Sheaf.H FJ 0)
        {k : X' ⟶ AlgSpace.ofScheme.obj Y //
          j ≫ k = fX ∧ k ≫ AlgSpace.ofScheme.map y = πX' ≫ AlgSpace.ofScheme.map t.b'} :=
      (globalLifts.2 hneLift.some).choose
    let newTorsor : AddTorsor
        (F_pb.obj E ⟶ (DerivedCategory.singleFunctor (Modules (schemeStack t.T.left)) 0).obj
          (comparisonIdeal t.i)) P₀.2.1 :=
      { vadd := fun v y => evaluate.symm (eH₀ v +ᵥ evaluate y)
        zero_vadd := fun y => by
          change evaluate.symm (eH₀ 0 +ᵥ evaluate y) = y
          rw [map_zero, zero_vadd, Equiv.symm_apply_apply]
        add_vadd := fun v₁ v₂ y => by
          change evaluate.symm (eH₀ (v₁ + v₂) +ᵥ evaluate y) =
            evaluate.symm (eH₀ v₁ +ᵥ evaluate (evaluate.symm (eH₀ v₂ +ᵥ evaluate y)))
          rw [Equiv.apply_symm_apply, map_add, add_vadd]
        vsub := fun x y => eH₀.symm (evaluate x -ᵥ evaluate y)
        nonempty := hne
        vsub_vadd' := fun x y => by
          change evaluate.symm (eH₀ (eH₀.symm (evaluate x -ᵥ evaluate y)) +ᵥ evaluate y) = x
          rw [AddEquiv.apply_symm_apply, vsub_vadd, Equiv.symm_apply_apply]
        vadd_vsub' := fun v y => by
          change eH₀.symm (evaluate (evaluate.symm (eH₀ v +ᵥ evaluate y)) -ᵥ evaluate y) = v
          rw [Equiv.apply_symm_apply, vadd_vsub, AddEquiv.symm_apply_apply] }
    refine ⟨newTorsor, ?_⟩
    intro m x
    let y : P₀.2.1 := m +ᵥ x
    have hDiffEq : P₀.2.2.2.1 y x = m := by
      have hy : P₀.2.2.2.1 y x +ᵥ x = m +ᵥ x := hDiffP₀ hne y x
      exact @vadd_right_cancel _ _ _ (P₀.2.2.2.2.1 hne) _ _ x hy
    have hOps2 : ops.2 y x = (F_pb.map φ ≫ e_model.hom) ≫ m := by
      have h2 := congrArg (fun p => p.2 y x) hPulledDef
      dsimp only [ops, P₀, F_pb, e_model] at h2 ⊢
      rw [h2, hDiffEq]
    have hEval : eH₀ ((F_pb.map φ ≫ e_model.hom) ≫ m) +ᵥ evaluate x = evaluate y := by
      have h := hToH₀ y x
      rw [hOps2] at h
      exact h
    change y = evaluate.symm (eH₀ ((F_pb.map φ ≫ e_model.hom) ≫ m) +ᵥ evaluate x)
    rw [hEval, Equiv.symm_apply_apply]

end HodgeAtoms.Stack

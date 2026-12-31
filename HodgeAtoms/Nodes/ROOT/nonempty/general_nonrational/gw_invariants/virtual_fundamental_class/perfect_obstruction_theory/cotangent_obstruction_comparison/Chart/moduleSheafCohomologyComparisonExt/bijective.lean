module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.moduleSheafCohomologyComparisonExt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.moduleSheafCohomologyComparisonExt.acyclic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.moduleSheafCohomologyComparisonExt.degree_zero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf

set_option linter.style.haveILetI false in
/-- The module-sheaf cohomology comparison is bijective in every degree and for every module
sheaf, by degree induction with an injective presentation. -/
theorem moduleSheafCohomologyComparison_bijective
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} R)]
    (M : SheafOfModules.{v} R) (n : ℕ) :
    letI : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
    Function.Bijective (moduleSheafCohomologyComparison R M n) := by
  let B := SheafOfModules.{v} R
  let A := Sheaf J AddCommGrpCat.{v}
  let U := SheafOfModules.toSheaf.{v} R
  let Z : AddCommGrpCat.{v} := AddCommGrpCat.of (ULift.{v} ℤ)
  let iota : (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ)) ⟶
      (SheafOfModules.toSheaf.{v} R).obj (SheafOfModules.unit R) :=
    ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv
      ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)))
      ((SheafOfModules.toSheaf.{v} R).obj (SheafOfModules.unit R))).symm
      { app := fun V => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R.obj.obj V)
        naturality := by
          intro V W f
          ext z
          change z.down • (1 : R.obj.obj W) = (R.obj.map f) (z.down • (1 : R.obj.obj V))
          rw [map_zsmul, map_one] }
  letI : HasExt.{v} A := hasExt_of_enoughInjectives _
  letI : HasExt.{w} B := hasExt_of_hasDerivedCategory B
  haveI : EnoughInjectives (SheafOfModules.{v} R) := inferInstance
  let extCmp : (N : SheafOfModules.{v} R) → (m : ℕ) →
      Abelian.Ext.{w} (SheafOfModules.unit R) N m →+
        Sheaf.H (U.obj N) m :=
    fun N m =>
      ((Abelian.Ext.mk₀ iota).precomp (U.obj N) (zero_add m)).comp
        (U.mapExtAddHom (SheafOfModules.unit R) N m)
  have nat_mk₀ : ∀ {N₁ N₂ : SheafOfModules.{v} R} (g : N₁ ⟶ N₂) (m : ℕ)
      (x : Abelian.Ext.{w} (SheafOfModules.unit R) N₁ m),
      extCmp N₂ m (x.comp (Abelian.Ext.mk₀ g) (add_zero m)) =
        (extCmp N₁ m x).comp (Abelian.Ext.mk₀ (U.map g)) (add_zero m) := by
    intro N₁ N₂ g m x
    change (Abelian.Ext.mk₀ iota).comp
        ((x.comp (Abelian.Ext.mk₀ g) (add_zero m)).mapExactFunctor U) (zero_add m)
      = ((Abelian.Ext.mk₀ iota).comp (x.mapExactFunctor U) (zero_add m)).comp
          (Abelian.Ext.mk₀ (U.map g)) (add_zero m)
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
    exact (Abelian.Ext.comp_assoc_of_third_deg_zero
      (Abelian.Ext.mk₀ iota) (x.mapExactFunctor U) (Abelian.Ext.mk₀ (U.map g))
      (zero_add m)).symm
  have nat_extClass : ∀ {S : ShortComplex (SheafOfModules.{v} R)} (hS : S.ShortExact)
      (m : ℕ) (x : Abelian.Ext.{w} (SheafOfModules.unit R) S.X₃ m),
      extCmp S.X₁ (m + 1) (x.comp hS.extClass rfl) =
        (extCmp S.X₃ m x).comp (hS.map_of_exact U).extClass rfl := by
    intro S hS m x
    change (Abelian.Ext.mk₀ iota).comp
        ((x.comp hS.extClass rfl).mapExactFunctor U) (zero_add (m + 1))
      = ((Abelian.Ext.mk₀ iota).comp (x.mapExactFunctor U) (zero_add m)).comp
          (hS.map_of_exact U).extClass rfl
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_extClass]
    exact (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ iota) (x.mapExactFunctor U)
      (hS.map_of_exact U).extClass (zero_add m) rfl (by omega)).symm
  have hExt : ∀ (m : ℕ) (N : SheafOfModules.{v} R),
      Function.Bijective (extCmp N m) := by
    intro m
    induction m with
    | zero =>
      intro N
      exact moduleSheafCohomologyComparison_ext_bijective_zero (J := J) R N
    | succ m ih =>
      intro N
      let I : InjectivePresentation N := (EnoughInjectives.presentation N).some
      let S : ShortComplex (SheafOfModules.{v} R) := I.shortComplex
      have hS : S.ShortExact := I.shortExact_shortComplex
      haveI : Injective I.J := I.injective
      haveI : Injective S.X₂ := I.injective
      let T : ShortComplex A := S.map U
      have hT : T.ShortExact := hS.map_of_exact U
      have hδ_surj_B : Function.Surjective
          (hS.extClass.postcomp (a := m) (b := m + 1)
            (SheafOfModules.unit R) rfl) := by
        intro y
        exact Abelian.Ext.covariant_sequence_exact₁ (SheafOfModules.unit R) hS y
          (Abelian.Ext.eq_zero_of_injective
            (y.comp (Abelian.Ext.mk₀ S.f) (add_zero (m + 1)))) rfl
      have hδ_surj_A : Function.Surjective
          (hT.extClass.postcomp (a := m) (b := m + 1)
            ((constantSheaf J AddCommGrpCat.{v}).obj Z) rfl) := by
        intro y
        exact Abelian.Ext.covariant_sequence_exact₁
          ((constantSheaf J AddCommGrpCat.{v}).obj Z) hT y
          (moduleSheafCohomologyComparison_acyclic (J := J) R I.J m
            (y.comp (Abelian.Ext.mk₀ T.f) (add_zero (m + 1)))) rfl
      have hex_B : Function.Exact
          ((Abelian.Ext.mk₀ S.g).postcomp (a := m) (b := m)
            (SheafOfModules.unit R) (add_zero m))
          (hS.extClass.postcomp (a := m) (b := m + 1)
            (SheafOfModules.unit R) rfl) :=
        (ShortComplex.ab_exact_iff_function_exact _).mp
          (Abelian.Ext.covariant_sequence_exact₃'
            (SheafOfModules.unit R) hS m (m + 1) rfl)
      have hex_T : Function.Exact
          ((Abelian.Ext.mk₀ T.g).postcomp (a := m) (b := m)
            ((constantSheaf J AddCommGrpCat.{v}).obj Z) (add_zero m))
          (hT.extClass.postcomp (a := m) (b := m + 1)
            ((constantSheaf J AddCommGrpCat.{v}).obj Z) rfl) :=
        (ShortComplex.ab_exact_iff_function_exact _).mp
          (Abelian.Ext.covariant_sequence_exact₃'
            ((constantSheaf J AddCommGrpCat.{v}).obj Z) hT m (m + 1) rfl)
      exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
        (extCmp S.X₂ m) (extCmp S.X₃ m) (extCmp S.X₁ (m + 1))
        (by ext x; exact (nat_mk₀ S.g m x).symm)
        (by ext x; exact (nat_extClass hS m x).symm)
        hex_B hex_T (ih S.X₂).surjective (ih S.X₃)
        hδ_surj_B hδ_surj_A
  let rawType (N : SheafOfModules.{v} R) (m : ℕ) :=
    (DerivedCategory.singleFunctor B 0).obj (SheafOfModules.unit R) ⟶
      (DerivedCategory.singleFunctor B (-(m : ℤ))).obj N
  let toExt : ∀ (N : SheafOfModules.{v} R) (m : ℕ), rawType N m →
      Abelian.Ext.{w} (SheafOfModules.unit R) N m :=
    fun N m x =>
      (Abelian.Ext.homEquiv (X := SheafOfModules.unit R) (Y := N) (n := m)).symm
        (x ≫ ((DerivedCategory.singleFunctors B).shiftIso (m : ℤ) (-(m : ℤ)) 0
          (by simp)).inv.app N)
  let fromExt : ∀ (N : SheafOfModules.{v} R) (m : ℕ),
      Abelian.Ext.{w} (SheafOfModules.unit R) N m → rawType N m :=
    fun N m x' =>
      x'.hom ≫ ((DerivedCategory.singleFunctors B).shiftIso (m : ℤ) (-(m : ℤ)) 0
        (by simp)).hom.app N
  have left_inv : ∀ (N : SheafOfModules.{v} R) (m : ℕ) (x : rawType N m),
      fromExt N m (toExt N m x) = x := by
    intro N m x
    dsimp only [fromExt, toExt, Abelian.Ext.hom]
    rw [Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have right_inv : ∀ (N : SheafOfModules.{v} R) (m : ℕ)
      (x' : Abelian.Ext.{w} (SheafOfModules.unit R) N m),
      toExt N m (fromExt N m x') = x' := by
    intro N m x'
    dsimp only [fromExt, toExt, Abelian.Ext.hom]
    rw [Category.assoc, Iso.hom_inv_id_app]
    exact (congrArg Abelian.Ext.homEquiv.symm
      (Category.comp_id (Abelian.Ext.homEquiv x'))).trans
      (Equiv.symm_apply_apply _ _)
  let rawEquiv (N : SheafOfModules.{v} R) (m : ℕ) :
      rawType N m ≃ Abelian.Ext.{w} (SheafOfModules.unit R) N m :=
    { toFun := toExt N m
      invFun := fromExt N m
      left_inv := left_inv N m
      right_inv := right_inv N m }
  have hcomp : (moduleSheafCohomologyComparison R M n) =
      fun x => extCmp M n (rawEquiv M n x) := by
    funext x
    have hx : x = (toExt M n x).hom ≫
        ((DerivedCategory.singleFunctors B).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (by simp)).hom.app M := by
      exact (left_inv M n x).symm
    have h := moduleSheafCohomologyComparison_eq_ext (J := J) R M n x (toExt M n x) hx
    rw [h]
    change (Abelian.Ext.mk₀ iota).comp
        ((toExt M n x).mapExactFunctor U) (zero_add n)
      = extCmp M n (toExt M n x)
    simp only [extCmp, Functor.mapExtAddHom_apply, AddMonoidHom.comp_apply]
    rfl
  rw [hcomp]
  exact (hExt n M).comp (rawEquiv M n).bijective

end HodgeAtoms.Stack

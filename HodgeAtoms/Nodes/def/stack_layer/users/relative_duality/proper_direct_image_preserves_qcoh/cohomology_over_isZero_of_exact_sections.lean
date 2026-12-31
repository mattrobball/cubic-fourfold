module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfModuleOverObjectEssentiallySmall
import StacksFrontier.AlgebraicGeometry.SheafComplexLocality.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Cohomology.Localization.OfEssentiallySmall

namespace HodgeAtoms.Stack

universe w
variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- If the sections of a complex `N` are exact in degree `q` over every object of a class `W`
covering every object over `U`, then the restriction of `H^q N` to `U` is zero. -/
theorem cohomologyOver_isZero_of_exactAt_sectionsOverObject
    (N : CochainComplex (SheafOfModules.{w} R) ℤ) (U : C) (q : ℤ) (W : C → Prop)
    (hW : ∀ V : C, (V ⟶ U) → Sieve.generate (fun (A : C) (_ : A ⟶ V) => W A) ∈ J V)
    (h : ∀ A : C, W A → (A ⟶ U) →
      (((sectionsOverObject J R A).mapHomologicalComplex (ComplexShape.up ℤ)).obj N).ExactAt q) :
    IsZero ((N.homology q).over U) := by
  have hex := (exactFunctor_iff _).mp (restriction_exact J R U)
  have hpl : PreservesFiniteLimits (SheafOfModules.overFunctor.{w} R U) := hex.1
  have hpc : PreservesFiniteColimits (SheafOfModules.overFunctor.{w} R U) := hex.2
  have hadd : (SheafOfModules.overFunctor.{w} R U).Additive := inferInstance
  have hS : ((N.sc q).map (SheafOfModules.overFunctor.{w} R U)).Exact := by
    refine Stacks.SheafOfModules.ComplexLocality.exact_of_locallyExact _ fun V z hz => ?_
    refine ⟨(Sieve.overEquiv V).symm
      (Sieve.generate (fun (A : C) (_ : A ⟶ V.left) => W A)),
      J.overEquiv_symm_mem_over V _ (hW V.left V.hom), ?_⟩
    rintro A p hp
    obtain ⟨A', a, b, hA', hab⟩ := (Sieve.overEquiv_symm_iff _ _).1 hp
    have hex := (ShortComplex.ab_exact_iff _).1 (h A' hA' (b ≫ V.hom))
    obtain ⟨x, hx⟩ := hex ((N.X q).val.map b.op z) (by
      have := PresheafOfModules.naturality_apply (N.d q ((ComplexShape.up ℤ).next q)).val b.op z
      exact this.trans ((congrArg _ hz).trans (map_zero _)))
    refine ⟨(N.X ((ComplexShape.up ℤ).prev q)).val.map a.op x, ?_⟩
    have h1 := PresheafOfModules.naturality_apply (N.d ((ComplexShape.up ℤ).prev q) q).val a.op x
    refine h1.trans ((congrArg _ hx).trans ?_)
    have h2 := ConcreteCategory.congr_hom
      ((N.X q).val.presheaf.map_comp b.op a.op) z
    refine h2.symm.trans ?_
    rw [← op_comp, hab]
    rfl
  exact ((ShortComplex.exact_iff_isZero_homology _).1 hS).of_iso
    ((N.sc q).mapHomologyIso (SheafOfModules.overFunctor.{w} R U)).symm

end HodgeAtoms.Stack

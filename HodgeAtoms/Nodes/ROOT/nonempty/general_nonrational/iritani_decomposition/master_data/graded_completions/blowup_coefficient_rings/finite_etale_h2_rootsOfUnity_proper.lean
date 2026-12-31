module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.MultiplicativeSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.RootsOfUnitySecondCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperDirectImageConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LowerShriekAffineLine.CurveConstructibility
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveConstantCoefficientTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionCoefficientsDirectSums
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Sheafification.SmallEtaleAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.DerivedGeometricStalkGlobalSections
import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafForgetAbelian
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleSheafSideConditions

public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- Proper finiteness for the roots-of-unity sheaf: on a proper scheme over an
algebraically closed field, the second étale cohomology with `μ_l` coefficients is
finite when `l` is a prime invertible in the field. -/
@[blueprint "finite_etale_h2_rootsOfUnity_proper"]
theorem finite_etaleH2_rootsOfUnity_proper
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) [IsProper π]
    (l : ℕ) (hl : l.Prime) (hlk : IsUnit (l : k))
    [CategoryTheory.HasExt.{u + 1}
      (CategoryTheory.Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})] :
    Finite (CategoryTheory.Sheaf.H.{u + 1}
      (Stacks.Kummer.rootsOfUnitySheaf.{u, u + 1} X l) 2) := by
  haveI : NeZero l := ⟨hl.pos.ne'⟩
  have hl0 : l ≠ 0 := hl.pos.ne'
  obtain ⟨ζ, hζ⟩ := Stacks.EtaleCohomology.exists_isPrimitiveRoot_of_isUnit hlk
  haveI := Stacks.AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology_succ X
  haveI := Stacks.AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology_succ (Spec (.of k))
  haveI : CategoryTheory.HasSheafify X.smallEtaleTopology (ModuleCat.{u + 1} ℤ) :=
    Stacks.ModuleSheaf.hasSheafify_moduleCat.{u + 1} ℤ X.smallEtaleTopology
  haveI : CategoryTheory.HasSheafify (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} ℤ) :=
    (Stacks.AlgebraicGeometry.Scheme.comparisonSheafification_exists.{u, 0, 0} (Spec (.of k)) ℤ).1
  -- The constant coefficient module `ℤ/l` lifted to the working universe.
  let M0 : ModuleCat.{u + 1} ℤ := ModuleCat.of ℤ (ULift.{u + 1} (ZMod l))
  have hkilledM0 : ∀ m : M0, l • m = 0 := by
    intro m
    obtain ⟨a⟩ := m
    have ha : l • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact ULift.ext ha
  haveI : Module.Finite ℤ M0 := Module.Finite.of_finite
  -- The constant sheaf of `ℤ`-modules with value `M0` on `X`.
  let Fmod : Stacks.EtaleCohomology.EtaleModules.{u, 0} ℤ X :=
    (CategoryTheory.constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} ℤ)).obj M0
  -- A big étale site containing `X` and `Spec k`.
  let B := Stacks.AlgebraicGeometry.BigEtaleSite.ofSet ({X, Spec (.of k)} : Set Scheme.{u})
  have hX : B.Contains X := Stacks.AlgebraicGeometry.BigEtaleSite.contains_ofSet _ (by simp)
  have hS : B.Contains (Spec (.of k)) :=
    Stacks.AlgebraicGeometry.BigEtaleSite.contains_ofSet _ (by simp)
  -- Constructibility and torsion of the constant sheaf.
  have hMcSmall : Stacks.EtaleCohomology.IsConstructibleEtaleModule ℤ Fmod :=
    Stacks.EtaleCohomology.isConstructibleEtaleModule_constantSheaf ℤ X M0
  have hMc : Stacks.EtaleCohomology.IsBigSiteConstructibleEtaleModule B (B.obj X hX) ℤ Fmod :=
    (Stacks.EtaleCohomology.isConstructibleEtaleModule_iff_isConstructibleModuleSheaf
      ℤ B hX Fmod).mp hMcSmall
  have hAppLin : ∀ (n : ℕ) {M : ModuleCat.{u + 1} ℤ} (y : M),
      (n • LinearMap.id (R := ℤ)) y = n • y := by
    intro n M y
    induction n with
    | zero => simp
    | succ n ih =>
        rw [AddMonoid.nsmul_succ, LinearMap.add_apply, LinearMap.id_apply, ih,
          AddMonoid.nsmul_succ]
  have hkilledM0' : l • CategoryTheory.CategoryStruct.id M0 = 0 := by
    ext m
    simpa using hkilledM0 m
  have hkilledF0 : l • CategoryTheory.CategoryStruct.id Fmod = 0 := by
    have h := (CategoryTheory.constantSheaf X.smallEtaleTopology
      (ModuleCat.{u + 1} ℤ)).map_nsmul (f := CategoryTheory.CategoryStruct.id M0) (n := l)
    rw [CategoryTheory.Functor.map_id, hkilledM0', CategoryTheory.Functor.map_zero] at h
    exact h.symm
  have hMt : Stacks.EtaleCohomology.IsTorsionEtaleModule.{u, 0} ℤ X Fmod := by
    intro V x
    refine ⟨⊤, X.smallEtaleTopology.top_mem V, fun W g _ => ⟨l, hl.pos, ?_⟩⟩
    have h2 : (CategoryTheory.sheafToPresheaf _ _).map
        (l • CategoryTheory.CategoryStruct.id Fmod) = 0 := by
      rw [hkilledF0, CategoryTheory.Functor.map_zero]
    rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id] at h2
    have h' := congrArg (fun φ : Fmod.obj ⟶ Fmod.obj =>
      (φ.app (Opposite.op W)).hom (Fmod.obj.map g.op x)) h2
    simp only [CategoryTheory.NatTrans.app_nsmul, CategoryTheory.NatTrans.app_zero,
      CategoryTheory.NatTrans.id_app, ModuleCat.hom_nsmul, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h'
    change (l • LinearMap.id) _ = 0 at h'
    rw [hAppLin] at h'
    exact h'
  -- The second higher direct image is constructible (Stacks 0GL0 for proper `π`).
  let N : Stacks.EtaleCohomology.EtaleModules.{u, 0} ℤ (Spec (.of k)) :=
    (((Stacks.EtaleCohomology.etaleModuleDirectImage.{u, 0} ℤ π).rightDerived 2).obj Fmod)
  have hNbig : Stacks.EtaleCohomology.IsBigSiteConstructibleEtaleModule B (B.obj _ hS) ℤ N :=
    Stacks.EtaleCohomology.isConstructibleEtaleModule_rightDerived_etaleModuleDirectImage_of_isProper
      B π hX hS (Stacks.EtaleCohomology.lowerShriekConstructibilityInput B) Fmod hMc hMt 2
  have hNsmall : Stacks.EtaleCohomology.IsConstructibleEtaleModule ℤ N :=
    (Stacks.EtaleCohomology.isConstructibleEtaleModule_iff_isConstructibleModuleSheaf
      ℤ B hS N).mpr hNbig
  -- Hence its global sections over the algebraically closed field are finite over `ℤ`.
  have hfinΓ : Module.Finite ℤ
      ((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ (Spec (.of k))).obj N) :=
    Stacks.EtaleCohomology.module_finite_etaleModuleGlobalSections_of_isConstructibleEtaleModule
      ℤ k N hNsmall
  -- Killed by `l`, hence finite as a set.
  have hkilledN0 : l • CategoryTheory.CategoryStruct.id N = 0 := by
    have h := ((Stacks.EtaleCohomology.etaleModuleDirectImage.{u, 0} ℤ π).rightDerived
      2).map_nsmul (f := CategoryTheory.CategoryStruct.id Fmod) (n := l)
    rw [CategoryTheory.Functor.map_id, hkilledF0, CategoryTheory.Functor.map_zero] at h
    exact h.symm
  have hkilledΓ0 : l • CategoryTheory.CategoryStruct.id
      ((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ (Spec (.of k))).obj N) = 0 := by
    have h := (Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ
      (Spec (.of k))).map_nsmul (f := CategoryTheory.CategoryStruct.id N) (n := l)
    rw [CategoryTheory.Functor.map_id, hkilledN0, CategoryTheory.Functor.map_zero] at h
    exact h.symm
  have hkilledΓ : ∀ x :
      ((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ (Spec (.of k))).obj N),
      l • x = 0 := by
    intro x
    have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ x) hkilledΓ0
    simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h2
    rw [hAppLin] at h2
    exact h2
  have hfinΓelem : Finite
      ((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ (Spec (.of k))).obj N) := by
    haveI : Module (ZMod l)
        ((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ (Spec (.of k))).obj N) :=
      AddCommGroup.zmodModule hkilledΓ
    have hfinZ : Module.Finite (ZMod l)
        ((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ (Spec (.of k))).obj N) := by
      rw [Module.finite_def] at hfinΓ ⊢
      obtain ⟨s, hs⟩ := hfinΓ
      refine ⟨s, ?_⟩
      apply eq_top_iff.mpr
      intro x hxTop
      clear hxTop
      have hx : x ∈ Submodule.span ℤ (s : Set _) := by rw [hs]; exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact Submodule.zero_mem _
      | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
      | smul a y _ ih =>
          have hEq := (Int.cast_smul_eq_zsmul (ZMod l) a y).trans
            (int_smul_eq_zsmul (inferInstance : Module ℤ _) a y).symm
          convert Submodule.smul_mem _ _ ih using 1
          exact hEq.symm
    haveI := hfinZ
    exact Module.finite_of_finite (ZMod l)
  -- Identification with `H^2(X, ℤ/l)`.
  have hEquivH :
      ((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ (Spec (.of k))).obj N) ≃
        CategoryTheory.Sheaf.H.{u + 1}
          (Stacks.EtaleCohomology.etaleConstantSheaf.{u, 0} X (ZMod l)) 2 := by
    haveI : (Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ
        (Spec (.of k))).PreservesHomology :=
      Stacks.EtaleCohomology.etaleModuleGlobalSections_preservesHomology_of_isSepClosed ℤ k
    have eΓN : (Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ
          (Spec (.of k))).obj N ≅
        (((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ X).rightDerived 2).obj
          Fmod) :=
      ((((Stacks.CategoryTheory.Functor.rightDerivedCompIso (Stacks.EtaleCohomology.etaleModuleDirectImage.{u, 0} ℤ π))
          (Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ (Spec (.of k))) 2).symm).app
        Fmod).trans
        ((Stacks.CategoryTheory.Functor.rightDerivedIsoOfNatIso
          (Stacks.EtaleCohomology.etaleModuleGlobalSectionsDirectImageIso π ℤ) 2).app Fmod)
    have eF : (Stacks.EtaleCohomology.etaleModuleForget ℤ X).obj Fmod ≅
        Stacks.EtaleCohomology.etaleConstantSheaf.{u, 0} X (ZMod l) :=
      (CategoryTheory.constantCommuteCompose X.smallEtaleTopology
        (CategoryTheory.forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1})).app M0
    have eForget : (CategoryTheory.forget₂ (ModuleCat.{u + 1} ℤ)
          AddCommGrpCat.{u + 1}).obj
          (((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ X).rightDerived 2).obj
            Fmod) ≅
        (((CategoryTheory.Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).rightDerived
          2).obj (Stacks.EtaleCohomology.etaleConstantSheaf.{u, 0} X (ZMod l))) :=
      ((Stacks.EtaleCohomology.rightDerivedEtaleModuleGlobalSectionsForgetIso
        ℤ X 2).app Fmod).trans
        (((CategoryTheory.Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).rightDerived
          2).mapIso eF)
    have eH : (((CategoryTheory.Sheaf.Γ X.smallEtaleTopology
          AddCommGrpCat.{u + 1}).rightDerived 2).obj
          (Stacks.EtaleCohomology.etaleConstantSheaf.{u, 0} X (ZMod l))) ≅
        (CategoryTheory.Sheaf.functorH X.smallEtaleTopology 2).obj
          (Stacks.EtaleCohomology.etaleConstantSheaf.{u, 0} X (ZMod l)) :=
      (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0, u, u + 1}
        X.smallEtaleTopology 2).app _
    have eTot : (CategoryTheory.forget₂ (ModuleCat.{u + 1} ℤ)
          AddCommGrpCat.{u + 1}).obj
          ((Stacks.EtaleCohomology.etaleModuleGlobalSections.{u, 0} ℤ (Spec (.of k))).obj N) ≅
        (CategoryTheory.Sheaf.functorH X.smallEtaleTopology 2).obj
          (Stacks.EtaleCohomology.etaleConstantSheaf.{u, 0} X (ZMod l)) :=
      ((CategoryTheory.forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat.{u + 1}).mapIso
        eΓN).trans (eForget.trans eH)
    exact (CategoryTheory.Iso.addCommGroupIsoToAddEquiv eTot).toEquiv
  have eMu := Stacks.EtaleCohomology.sheafHRootsOfUnityConstantAddEquiv π hζ hl0 2
  exact (hEquivH.trans eMu.toEquiv).finite_iff.mp hfinΓelem

end HodgeAtoms.BlowupCoefficientRings

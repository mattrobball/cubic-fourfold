module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.FibreDimensionOneCohomologyVanishing
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.SpecialFibreIso.FibreCohomology
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.AlgebraicGeometry.Curves.StableContraction.AcyclicContractionGenus

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An expansion with trivial structure-sheaf pushforward and genus-zero
exceptional fibre preserves the vanishing of the first cohomology. -/
theorem expansion_subsingleton_cohomology_one
    (K : Type u) [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (q : X ⟶ Spec (.of K)) [PrestableFamily q]
    (p : Y ⟶ Spec (.of K)) [PrestableFamily p]
    (r : X ⟶ Y) (hr : r ≫ p = q)
    (hO : IsIso (SheafOfModules.unitToPushforwardObjUnit r.toRingCatSheafHom))
    {p₀ : Y} (hp₀ : IsClosed ({p₀} : Set Y))
    (hisoU : IsIso (r ∣_ (⟨{p₀}ᶜ, hp₀.isOpen_compl⟩ : Y.Opens)))
    (hf : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit (r.fiber p₀).ringCatSheaf) 1))
    (hY : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit Y.ringCatSheaf) 1)) :
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit X.ringCatSheaf) 1) := by
  have : IsProper (r ≫ p) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r p
  have : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 q := by
    have hnd := PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := q)
    have : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 q := hnd.syntomic
    infer_instance
  have hdimX : topologicalKrullDim X ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field q).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian X :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K q
  have : TopologicalSpace.NoetherianSpace X := IsNoetherian.noetherianSpace
  have hdimr : ∀ z : Y, topologicalKrullDim (r.fiber z) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    fun z => (Topology.IsInducing.topologicalKrullDim_le
      (r.fiberι z).isEmbedding.isInducing).trans hdimX
  let U : Y.Opens := ⟨{p₀}ᶜ, hp₀.isOpen_compl⟩
  have hR1' : IsZero (Stacks.AlgebraicGeometry.TopDegreeBaseChange.firstDirectImageStructureSheaf r) := by
    refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_firstDirectImageStructureSheaf_of_isProper
      r hdimr fun z => ?_
    by_cases hzp : z = p₀
    · subst hzp
      exact (Stacks.Cohomology.AffineBase.isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup
        (r.fiber z) (SheafOfModules.unit (r.fiber z).ringCatSheaf) 1).mpr
        ((Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
          (r.fiber z) 1 (SheafOfModules.unit (r.fiber z).ringCatSheaf)).mpr hf)
    · have : IsIso (r ∣_ U) := hisoU
      have hsub_fib : Subsingleton (r.fiber z) := ⟨fun z₁ z₂ => by
        have h1 : r (r.fiberι z z₁) = z := (r.fiberHomeo z z₁).property
        have h2 : r (r.fiberι z z₂) = z := (r.fiberHomeo z z₂).property
        have h1U : r (r.fiberι z z₁) ∈ U := h1.symm ▸ hzp
        have h2U : r (r.fiberι z z₂) ∈ U := h2.symm ▸ hzp
        let a₁ : (r ⁻¹ᵁ U).toScheme := ⟨r.fiberι z z₁, h1U⟩
        let a₂ : (r ⁻¹ᵁ U).toScheme := ⟨r.fiberι z z₂, h2U⟩
        have himg : (r ∣_ U) a₁ = (r ∣_ U) a₂ := Subtype.ext (by
          simpa [morphismRestrict_base_coe] using h1.trans h2.symm)
        exact (r.fiberι z).isEmbedding.injective
          (congrArg Subtype.val ((Scheme.homeoOfIso (asIso (r ∣_ U))).injective himg))⟩
      have hdim0 : topologicalKrullDim (r.fiber z) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
        have : DiscreteTopology (r.fiber z) := inferInstance
        exact_mod_cast topologicalKrullDim_zero_of_discreteTopology _
      exact Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_moduleGlobalSections_of_topologicalKrullDim_le
        (r.fiber z) (SheafOfModules.unit (r.fiber z).ringCatSheaf) (d := 0) (i := 1) hdim0
        (by norm_num)
  have hR : ∀ m : ℕ, 0 < m → IsZero (((Scheme.Modules.pushforward r).rightDerived m).obj
      (SheafOfModules.unit X.ringCatSheaf)) := by
    intro m hm
    by_cases hm1 : m = 1
    · subst m
      exact (Stacks.Models.SpecialFibreIso.isZero_firstDirectImageStructureSheaf_iff r).mp hR1'
    · exact Stacks.Models.SpecialFibreIso.isZero_rightDerived_unit_of_fiber_dim_le_one
        r hdimr m (by omega)
  letI : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{u + 1} (ModuleCat.{u} Γ(X, ⊤)) := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{u + 1} (ModuleCat.{u} Γ(Y, ⊤)) := HasDerivedCategory.standard _
  have hzero (Z : Scheme.{u}) :
      IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections Z).rightDerived 1).obj
        (SheafOfModules.unit Z.ringCatSheaf)) ↔
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit Z.ringCatSheaf) 1) := by
    letI : HasDerivedCategory.{u + 1} Z.Modules := HasDerivedCategory.standard _
    letI : HasDerivedCategory.{u + 1} (ModuleCat.{u} Γ(Z, ⊤)) := HasDerivedCategory.standard _
    exact (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff
      (Stacks.Cohomology.AffineBase.moduleGlobalSections Z) 1
      (SheafOfModules.unit Z.ringCatSheaf)).trans
      ((Stacks.Cohomology.AffineBase.isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup
        Z (SheafOfModules.unit Z.ringCatSheaf) 1).trans
      (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
        Z 1 (SheafOfModules.unit Z.ringCatSheaf)))
  let e := Stacks.Curves.acyclicCohomologyObjIso r hO hR 1
  apply (hzero X).mp
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hsub := ModuleCat.subsingleton_of_isZero (((hzero Y).mpr hY).of_iso e)
  exact hsub

end HodgeAtoms.Stack

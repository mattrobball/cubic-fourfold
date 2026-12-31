module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Topology.Sheaves.Abelian
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.UnitSheafRestrictScalarsExt
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules
public import TauCeti.Algebra.Homology.Ext.Map.AcyclicResolution
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Abelian

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Evaluation of a derived module map out of the structure sheaf at the constant
unit, at the level of extension groups, is bijective. -/
@[blueprint "projective_space_evaluation_ext_bijective"]
theorem projectiveSpaceEvaluation_ext_bijective {P : Scheme.{u}} (T : P.Modules) (n : ℕ)
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})]
    [EnoughInjectives (SheafOfModules.{u} P.ringCatSheaf)]
    [HasExt.{u} (SheafOfModules.{u} P.ringCatSheaf)]
    (ρ : (constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (SheafOfModules.toSheaf P.ringCatSheaf).obj (SheafOfModules.unit P.ringCatSheaf))
    (hρ : ConcreteCategory.hom
        ((constantSheafAdj (Opens.grothendieckTopology P) AddCommGrpCat.{u}
          isTerminalTop).homEquiv _ _ ρ) (ULift.up 1) = (1 : P.presheaf.obj (op ⊤))) :
    Function.Bijective
      (Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor (SheafOfModules.toSheaf P.ringCatSheaf) ρ T n) := by
  classical
  -- The constant sheaf is sectionwise torsion-free.
  have htors : ∀ U, Module.IsTorsionFree ℤ
      (((constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).obj.obj U) := by
    intro U
    have h : ∀ _ : (TopologicalSpace.Opens P)ᵒᵖ,
        Module.IsTorsionFree ℤ (ULift.{u} ℤ) := fun _ => Module.Flat.isTorsionFree
    exact Stacks.ModuleSheafCohomology.isTorsionFree_sheafify _ _ h U
  -- Acyclicity of underlying abelian sheaves of injectives against the constant sheaf.
  have hI : ∀ (I : SheafOfModules.{u} P.ringCatSheaf) [Injective I] (p : ℕ),
      Subsingleton (Abelian.Ext
        ((constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)))
        ((SheafOfModules.toSheaf P.ringCatSheaf).obj I) (p + 1)) :=
    fun I _ p =>
      ⟨fun a b => by
        rw [Stacks.ModuleSheafCohomology.ext_eq_zero_of_isTorsionFree _ _ _ _ htors p a,
          Stacks.ModuleSheafCohomology.ext_eq_zero_of_isTorsionFree _ _ _ _ htors p b]⟩
  -- Bijectivity in degree zero, first at the level of morphisms.
  have hbijHom : ∀ M : P.Modules,
      Function.Bijective (fun f : SheafOfModules.unit P.ringCatSheaf ⟶ M =>
        ρ ≫ (SheafOfModules.toSheaf P.ringCatSheaf).map f) := by
    intro M
    let adj := constantSheafAdj (Opens.grothendieckTopology P) AddCommGrpCat.{u} isTerminalTop
    let e₂ : ((constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (SheafOfModules.toSheaf P.ringCatSheaf).obj M) ≃
        ↑(((SheafOfModules.toSheaf P.ringCatSheaf).obj M).obj.obj (op ⊤)) :=
      (adj.homEquiv _ _).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv
    let e₁ := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M
    have key : ∀ f : SheafOfModules.unit P.ringCatSheaf ⟶ M,
        e₂ (ρ ≫ (SheafOfModules.toSheaf P.ringCatSheaf).map f) = e₁ f := by
      intro f
      show AddCommGrpCat.uliftZMultiplesAddEquiv _
          (adj.homEquiv _ _ (ρ ≫ (SheafOfModules.toSheaf P.ringCatSheaf).map f)) = _
      rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq,
        Adjunction.homEquiv_naturality_right]
      simp only [CategoryTheory.ConcreteCategory.comp_apply]
      rw [show (adj.homEquiv _ _ ρ) (ULift.up 1) = (1 : P.presheaf.obj (op ⊤)) from hρ]
      show _ = AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M f
      rw [AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_apply]
      exact rfl
    refine ⟨fun a b h => e₁.injective (by
      rw [← key a, ← key b]; exact congrArg e₂ h), fun g => ?_⟩
    refine ⟨e₁.symm (e₂ g), e₂.injective ?_⟩
    rw [key]
    exact Equiv.apply_symm_apply _ _
  -- Bijectivity in degree zero at the level of Ext.
  have h0 : ∀ M : SheafOfModules.{u} P.ringCatSheaf,
      Function.Bijective
        (Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor (SheafOfModules.toSheaf P.ringCatSheaf) ρ M 0) := by
    intro M
    have hmk0 : Function.Bijective (Abelian.Ext.mk₀ :
        ((constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          (SheafOfModules.toSheaf P.ringCatSheaf).obj M) →
        Abelian.Ext
          ((constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)))
          ((SheafOfModules.toSheaf P.ringCatSheaf).obj M) 0) := by
      constructor
      · intro a b h
        have h' := congrArg Abelian.Ext.homEquiv₀ h
        have hmk : ∀ f : ((constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
          (SheafOfModules.toSheaf P.ringCatSheaf).obj M),
            Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ f) = f :=
          fun f => Equiv.symm_apply_apply _ _
        rwa [hmk a, hmk b] at h'
      · intro y
        exact ⟨Abelian.Ext.homEquiv₀ y, Abelian.Ext.mk₀_homEquiv₀_apply y⟩
    have hE0 : ∀ y : Abelian.Ext (SheafOfModules.unit P.ringCatSheaf) M 0,
        Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor (SheafOfModules.toSheaf P.ringCatSheaf) ρ M 0 y =
          Abelian.Ext.mk₀ (ρ ≫ (SheafOfModules.toSheaf P.ringCatSheaf).map
            (Abelian.Ext.homEquiv₀ y)) := by
      intro y
      rw [Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor_apply]
      conv_lhs => rw [← Abelian.Ext.mk₀_homEquiv₀_apply y]
      rw [Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀]
    have hfun : ⇑(Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor (SheafOfModules.toSheaf P.ringCatSheaf) ρ M 0) =
        Abelian.Ext.mk₀ ∘ (fun f : SheafOfModules.unit P.ringCatSheaf ⟶ M =>
          ρ ≫ (SheafOfModules.toSheaf P.ringCatSheaf).map f) ∘ Abelian.Ext.homEquiv₀ :=
      funext hE0
    rw [hfun]
    exact (hmk0.comp (hbijHom M)).comp Abelian.Ext.homEquiv₀.bijective
  exact Stacks.CategoryTheory.Abelian.bijective_mk₀_comp_mapExactFunctor_of_subsingleton _ ρ h0 hI n T

end HodgeAtoms

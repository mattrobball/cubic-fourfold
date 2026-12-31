module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SerreDualityLocallyFree
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.stacks_cohomology_right_derived
import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Natural
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CohomologyPresheafComparison
import StacksFrontier.CategoryTheory.Sites.GlobalSections.CohomologyAtTheTerminalObject

public section
open CategoryTheory AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

namespace HodgeAtoms

universe u

/-- Scalar compatibility of the comparison from right derived global sections to site sheaf
cohomology, transported along the isomorphism from the Stacks cohomology module. -/
private theorem surfaceStacksCohomologySmul {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (M : X.Modules) (i : ℕ)
    (eA : Stacks.Cohomology.DerivedGlobalCupProduct.cohomologyModule
        (Stacks.Duality.singleModule M) (i : ℤ) ≅
      ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj M)
    (α : ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i) ⋙
          forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj (Opposite.op ⊤))) AddCommGrpCat.{u} ≅
        SheafOfModules.toSheaf X.ringCatSheaf ⋙
          CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (X : Type u)) i)
    (r : k) (y : (Stacks.Cohomology.DerivedGlobalCupProduct.cohomologyModule
        (Stacks.Duality.singleModule M) (i : ℤ) : Type u)) :
    (α.app M).hom (eA.hom ((Stacks.Duality.globalRingHom f r) • y)) =
      (CategoryTheory.Sheaf.functorH _ i).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map
          (M.globalSectionsSmul (Stacks.Duality.globalRingHom f r))) ((α.app M).hom (eA.hom y)) := by
  let φ : k →+* X.presheaf.obj (Opposite.op ⊤) := Stacks.Duality.globalRingHom f
  let act : k → (M ⟶ M) := fun r => M.globalSectionsSmul (φ r)
  have hact : ∀ (r : k) (U : X.Opens) (x : M.val.obj (Opposite.op U)),
      (act r).val.app (Opposite.op U) x =
        (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
          (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) r)) • x := by
    intro r U x
    have happ := AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_app M (φ r) U
    show ((M.globalSectionsSmul (φ r)).app U) x = _
    rw [happ]
    rfl
  let Y : Over (Spec (.of k)) := Over.mk f
  let hlin := Stacks.AlgebraicGeometry.modulesLinear k Y
  have hact_eq : ∀ r, act r =
      @SMul.smul k (M ⟶ M) (@Linear.homModule k _ Y.left.Modules _ _ hlin M M).toSMul r (𝟙 M) := by
    intro r
    ext U x
    exact hact r U x
  have hsmul : ∀ (r : k)
      (y : (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj M : Type u)),
      (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).map (act r)).hom y =
        (φ r) • y := by
    intro r y
    rw [hact_eq r]
    exact Stacks.Cohomology.AffineComparison.rightDerived_map_baseSmul_hom Y M i r y
  have h1 : eA.hom ((φ r) • y) = (φ r) • eA.hom y :=
    eA.toLinearEquiv.map_smul (φ r) y
  rw [h1, ← hsmul r (eA.hom y)]
  exact ConcreteCategory.congr_hom (α.hom.naturality (act r)) (eA.hom y)

/-- The Stacks sheaf cohomology group of a module over a field and the TauCeti sheaf
cohomology group have the same finrank over the field. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.stacks_cohomology_finrank"]
theorem surfaceStacksCohomologyFinrankEq {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (M : X.Modules) (i : ℕ) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    Module.finrank k (Stacks.Duality.sheafCohomology f M (i : ℤ)) =
      Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i) := by
  letI : X.Over (Spec (.of k)) := ⟨f⟩
  obtain ⟨eA⟩ := surfaceStacksCohomologyRightDerived M i
  let J := Opens.grothendieckTopology (X : Type u)
  let α₁ := Stacks.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
    X.ringCatSheaf ⊤ i
  let α₂ := Stacks.ModuleSheafCohomology.sectionsComparisonIso J X.ringCatSheaf ⊤ i
  let α₃ := Functor.isoWhiskerLeft (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
    (Stacks.Cohomology.SiteSections.nonempty_extFunctorObj_iso_rightDerived_sheafSections
      J ⊤ i).some.symm
  let α₄ := Functor.isoWhiskerLeft (SheafOfModules.toSheaf.{u} X.ringCatSheaf)
    (Stacks.Cohomology.TerminalCohomology.functorHIso J ⊤
      (Stacks.Cohomology.TerminalCohomology.topIsTerminal (X := (X : Type u))) i)
  let α := α₁ ≪≫ α₂ ≪≫ α₃ ≪≫ α₄
  let eAdd : (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj M : Type u)
      ≃+ TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i :=
    (α.app M).addCommGroupIsoToAddEquiv
  let eAdd'' : (Stacks.Duality.sheafCohomology f M (i : ℤ) : Type u) ≃+
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i :=
    eA.toLinearEquiv.toAddEquiv.trans eAdd
  have hφ : ∀ r, Stacks.Duality.globalRingHom f r =
      AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections k X r := by
    intro r
    rw [AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply]
    rfl
  let e : (Stacks.Duality.sheafCohomology f M (i : ℤ) : Type u) ≃ₗ[k]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i :=
    eAdd''.toLinearEquiv (by
      intro r x
      rw [AlgebraicGeometry.Scheme.Modules.base_smul_cohomology, ← hφ r,
        AlgebraicGeometry.Scheme.Modules.cohomology_smul]
      show eAdd (eA.toLinearEquiv.toAddEquiv (r • x)) =
        (CategoryTheory.Sheaf.functorH _ i).map
          ((SheafOfModules.toSheaf X.ringCatSheaf).map
            (M.globalSectionsSmul (Stacks.Duality.globalRingHom f r)))
          (eAdd (eA.toLinearEquiv.toAddEquiv x))
      exact surfaceStacksCohomologySmul f M i eA α r
        (x : (Stacks.Cohomology.DerivedGlobalCupProduct.cohomologyModule
          (Stacks.Duality.singleModule M) (i : ℤ) : Type u)))
  exact e.finrank_eq

end HodgeAtoms

end

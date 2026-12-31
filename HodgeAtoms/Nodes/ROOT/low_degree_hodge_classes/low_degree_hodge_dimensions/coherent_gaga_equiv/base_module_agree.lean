module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Analytification.GAGA.CohomologyComparisonLinear
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex

/-!
# The two complex structures on coherent cohomology agree

On the cohomology of a sheaf of modules on a scheme `X` over `Spec ℂ` there are two `ℂ`-module
structures: TauCeti's `Scheme.Modules.cohomologyBaseModule` (through
`baseRingToGlobalSections ℂ X`) and Oka's `SchemeLFTℂ.moduleH` (through
`SchemeLFTℂ.algebraMap`, for the scheme viewed in `SchemeLFTℂ`). Both are restriction of scalars
along the ring map `ℂ → Γ(X, ⊤)` of the structure morphism; this bridge lets Oka's GAGA
(`ComplexAnalytic.gaga₁`) be read with TauCeti's complex structure.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- TauCeti's multiplication by a global function on a sheaf of modules on a scheme is Oka's
multiplication by the same global function, for the underlying locally ringed space. -/
private theorem globalSectionsSmul_eq_modulesSMul (X : Scheme.{0}) (M : X.Modules)
    (r : Γ(X, ⊤)) :
    M.globalSectionsSmul r = LocallyRingedSpace.modulesSMul (Y := X.toLocallyRingedSpace)
      (M : SheafOfModules.{0} X.toLocallyRingedSpace.ringSheaf) r := by
  ext U m
  exact (ConcreteCategory.congr_hom (Scheme.Modules.globalSectionsSmul_app M r U) m).trans
    ((Scheme.Modules.smul_apply (M := M) (U := U) _ m).trans
      (LocallyRingedSpace.modulesSMul_val_app_apply _ _ _ _).symm)

/-- A global function acts on TauCeti cohomology by the map induced on Oka's `H` by
multiplication by that global function. -/
private theorem gamma_smul_cohomology_eq_H (X : Scheme.{0}) (M : X.Modules) (q : ℕ)
    (r : Γ(X, ⊤))
    (x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M q) :
    (r • x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M q) =
      LocallyRingedSpace.H.map (Y := X.toLocallyRingedSpace)
        (LocallyRingedSpace.modulesSMul (Y := X.toLocallyRingedSpace)
          (M : SheafOfModules.{0} X.toLocallyRingedSpace.ringSheaf) r) q x := by
  have h2 : (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor X q).map
        (M.globalSectionsSmul r) x =
      LocallyRingedSpace.H.map (Y := X.toLocallyRingedSpace)
        (LocallyRingedSpace.modulesSMul (Y := X.toLocallyRingedSpace)
          (M : SheafOfModules.{0} X.toLocallyRingedSpace.ringSheaf) r) q x := by
    rw [globalSectionsSmul_eq_modulesSMul]
    rfl
  exact (Scheme.Modules.cohomology_smul M q r x).trans h2

/-- Oka's `ULift ℂ`-algebra map on a scheme over `Spec ℂ` is the map induced by its structure
morphism from `Spec (ULift ℂ)`. -/
private theorem algebraMapULift_eq (X : Over (Spec (CommRingCat.of ℂ)))
    (hLFT : LocallyOfFiniteType X.hom) :
    ComplexAnalytic.SchemeLFTℂ.algebraMapULift (schemeLFTOfOverComplex X hLFT) =
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv ≫
        (schemeLFTOfOverComplex X hLFT).obj.hom.appTop).hom := by
  have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
    ((ΓSpec.adjunction.homEquiv _ (Opposite.op (CommRingCat.of (ULift.{0} ℂ)))).symm
      (schemeLFTOfOverComplex X hLFT).obj.hom).unop
  have hop : (((ΓSpec.adjunction.homEquiv (schemeLFTOfOverComplex X hLFT).obj.left
        (Opposite.op (CommRingCat.of (ULift.{0} ℂ)))).symm
      (schemeLFTOfOverComplex X hLFT).obj.hom).unop).op =
      (ΓSpec.adjunction.homEquiv (schemeLFTOfOverComplex X hLFT).obj.left
        (Opposite.op (CommRingCat.of (ULift.{0} ℂ)))).symm
      (schemeLFTOfOverComplex X hLFT).obj.hom :=
    Quiver.Hom.op_unop _
  have hhom := (congrArg (ΓSpec.adjunction.homEquiv _ (Opposite.op
      (CommRingCat.of (ULift.{0} ℂ)))) hop).trans (Equiv.apply_symm_apply _ _)
  have h2 := (congrArg (fun ψ => (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv ≫
    ψ.appTop) hhom).symm.trans h
  exact ((congrArg CommRingCat.Hom.hom h2).trans
    (congrArg (fun ψ => ψ.unop.hom)
      (ΓSpec.adjunction_homEquiv_symm_apply (schemeLFTOfOverComplex X hLFT).obj.hom))).symm

/-- Identifying `ULift ℂ` with `ℂ`, then applying `(ΓSpecIso ℂ).inv` and pulling back along the
structure morphism to `Spec ℂ`, gives the same map to global sections of `X` as applying
`(ΓSpecIso (ULift ℂ)).inv` and pulling back along the structure morphism of `X` viewed over
`ULift ℂ`. -/
private theorem uliftComp_eq (X : Over (Spec (CommRingCat.of ℂ)))
    (hLFT : LocallyOfFiniteType X.hom) :
    CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv ≫
        (schemeLFTOfOverComplex X hLFT).obj.hom.appTop := by
  change _ = _ ≫ (X.hom ≫ Spec.map _).appTop
  conv_rhs =>
    rw [Scheme.Hom.comp_appTop, ← CategoryTheory.Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, CategoryTheory.Category.assoc]

/-- TauCeti's ring map `ℂ → Γ(X, ⊤)` for a scheme over `Spec ℂ` is Oka's algebra map for the
same scheme viewed as a scheme locally of finite type over `ℂ`. -/
private theorem baseRingToGlobalSections_eq_algebraMap
    (X : Over (Spec (CommRingCat.of ℂ))) (hLFT : LocallyOfFiniteType X.hom) (c : ℂ) :
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections ℂ X.left c =
      ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c := by
  letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  rw [AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply,
    ComplexAnalytic.SchemeLFTℂ.algebraMap, RingHom.comp_apply,
    algebraMapULift_eq X hLFT, ← uliftComp_eq X hLFT]
  rfl

/-- TauCeti's and Oka's scalar actions of `ℂ` on the cohomology of a sheaf of modules on a scheme
over `Spec ℂ` agree. -/
@[blueprint "coherent_gaga_equiv.base_module_agree"]
theorem cohomologyBaseModule_smul_eq_moduleH_smul
    (X : Over (Spec (CommRingCat.of ℂ))) (hLFT : LocallyOfFiniteType X.hom)
    (F : X.left.Modules) (q : ℕ) (c : ℂ)
    (x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) :
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    letI := AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left F q
    letI := ComplexAnalytic.SchemeLFTℂ.moduleH (schemeLFTOfOverComplex X hLFT)
      (F : SheafOfModules.{0}
        (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf) q
    (c • x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) =
      (c • (x : LocallyRingedSpace.H (F : SheafOfModules.{0}
        (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf) q)) := by
  letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  have hlast := (LocallyRingedSpace.H.smul_def
        (M := (F : SheafOfModules.{0}
          (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf))
        (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) x).trans
      ((gamma_smul_cohomology_eq_H X.left F q
          (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) x).symm.trans
        ((congrArg (fun r : Γ(X.left, ⊤) =>
            (r • x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q))
          (baseRingToGlobalSections_eq_algebraMap X hLFT c).symm).trans
          (Scheme.Modules.base_smul_cohomology ℂ X.left F q c x).symm))
  exact (Scheme.Modules.base_smul_cohomology ℂ X.left F q c x).trans <|
    (congrArg (fun r : Γ(X.left, ⊤) =>
        (r • x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q))
      (baseRingToGlobalSections_eq_algebraMap X hLFT c)).trans <|
    (gamma_smul_cohomology_eq_H X.left F q
      (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) x).trans <|
    (LocallyRingedSpace.H.smul_def
        (M := (F : SheafOfModules.{0}
          (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf))
        (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) x).symm.trans
      hlast

/-- TauCeti's `ℂ`-action on the cohomology of a sheaf of modules on a scheme over `Spec ℂ` is
the map induced on Oka's `H` by multiplication by the corresponding global function, through
Oka's algebra map. -/
theorem cohomologyBaseModule_smul_eq_H_map
    (X : Over (Spec (CommRingCat.of ℂ))) (hLFT : LocallyOfFiniteType X.hom)
    (F : X.left.Modules) (q : ℕ) (c : ℂ)
    (x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) :
    letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
    letI := AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left F q
    ((c • x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q) :
      LocallyRingedSpace.H (F : SheafOfModules.{0}
        (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf) q) =
      LocallyRingedSpace.H.map
        (LocallyRingedSpace.modulesSMul (Y :=
          (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace)
          (F : SheafOfModules.{0}
            (schemeLFTOfOverComplex X hLFT).obj.left.toLocallyRingedSpace.ringSheaf)
          (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c)) q x := by
  letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  exact (Scheme.Modules.base_smul_cohomology ℂ X.left F q c x).trans <|
    (congrArg (fun r : Γ(X.left, ⊤) =>
        (r • x : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q))
      (baseRingToGlobalSections_eq_algebraMap X hLFT c)).trans <|
    (gamma_smul_cohomology_eq_H X.left F q
      (ComplexAnalytic.SchemeLFTℂ.algebraMap (schemeLFTOfOverComplex X hLFT) c) x)

end HodgeAtoms

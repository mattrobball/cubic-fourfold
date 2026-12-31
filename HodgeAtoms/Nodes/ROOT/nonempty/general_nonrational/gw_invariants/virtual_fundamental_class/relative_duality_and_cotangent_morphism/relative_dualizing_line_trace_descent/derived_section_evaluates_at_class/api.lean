module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_evaluation_derived_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_evaluation_ext_bijective
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import StacksFrontier.CategoryTheory.Sites.Cohomology.DegreeZeroTerminal
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.Modules (derivedAdjunction derivedPullbackStructureSheafIso
  derivedStructureSheaf pullbackObjUnitIso)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

set_option quotPrecheck false in
local notation "σ[" S ", " g "]" =>
  (DerivedCategory.singleFunctor (Scheme.Modules S) 0).map
    (Scheme.Modules.globalSectionsSmul (X := S) (SheafOfModules.unit (Scheme.ringCatSheaf S)) g)

/-- If the adjunct of `ξ`, evaluated at the constant unit of `O_P` as in
`derivedSectionEvaluatesAtClass`, equals the Ext image of `c`, then that
equality of morphisms in the derived category of abelian sheaves holds. -/
theorem derivedSectionEvaluatesAtClass.evaluation
    {S P : Scheme.{u}} {p : P ⟶ S} {T : P.Modules} {n : ℕ}
    {c : Cohomology T n}
    {ξ : derivedStructureSheaf S ⟶
      R[p].obj ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)}
    (h : derivedSectionEvaluatesAtClass p T n c ξ) :
    let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
    let OP := SheafOfModules.unit P.ringCatSheaf
    let F := SheafOfModules.toSheaf P.ringCatSheaf
    let unitSection : (F.obj OP).obj.obj (op ⊤) := by
      change (P.presheaf.obj (op ⊤) : Type u)
      exact 1
    let constantUnit := Abelian.Ext.homEquiv₀
      ((Sheaf.H.equiv₀ (F.obj OP) isTerminalTop).symm unitSection)
    let topClass := Abelian.Ext.hom c
    let ξP := (derivedPullbackStructureSheafIso p).inv ≫
      ((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ
    (DerivedCategory.singleFunctor _ 0).map constantUnit ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app OP ≫
        F.mapDerivedCategory.map ξP ≫
        (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫
        ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).inv.app (F.obj T) = topClass := by
  exact h

/-- Conversely, if the evaluated adjunct of `ξ` equals the Ext image of `c`
(as in `derivedSectionEvaluatesAtClass.evaluation`), then `ξ` evaluates to
`c`. -/
theorem derivedSectionEvaluatesAtClass.of_evaluation
    {S P : Scheme.{u}} {p : P ⟶ S} {T : P.Modules} {n : ℕ}
    {c : Cohomology T n}
    {ξ : derivedStructureSheaf S ⟶
      R[p].obj ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)}
    (h : let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
    let OP := SheafOfModules.unit P.ringCatSheaf
    let F := SheafOfModules.toSheaf P.ringCatSheaf
    let unitSection : (F.obj OP).obj.obj (op ⊤) := by
      change (P.presheaf.obj (op ⊤) : Type u)
      exact 1
    let constantUnit := Abelian.Ext.homEquiv₀
      ((Sheaf.H.equiv₀ (F.obj OP) isTerminalTop).symm unitSection)
    let topClass := Abelian.Ext.hom c
    let ξP := (derivedPullbackStructureSheafIso p).inv ≫
      ((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ
    (DerivedCategory.singleFunctor _ 0).map constantUnit ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app OP ≫
        F.mapDerivedCategory.map ξP ≫
        (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫
        ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).inv.app (F.obj T) = topClass) :
    derivedSectionEvaluatesAtClass p T n c ξ := h

/-- A derived map out of `𝒪_P` intertwines multiplication by a global
function on the source and target: precomposing with the scalar
endomorphism of `𝒪_P` equals postcomposing with the scalar endomorphism
of the target sheaf. -/
private theorem derivedMap_single_globalSectionsSmul_intertwine {P : Scheme.{u}}
    (T : P.Modules) (n : ℕ) (gP : Γ(P, ⊤))
    (a : (DerivedCategory.singleFunctor P.Modules 0).obj
        (MonoidalCategoryStruct.tensorUnit P.Modules) ⟶
      (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T) :
    (DerivedCategory.singleFunctor P.Modules 0).map
        ((MonoidalCategoryStruct.tensorUnit P.Modules).globalSectionsSmul gP) ≫ a =
      a ≫ (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).map
        (T.globalSectionsSmul gP) := by
  classical
  let _ : HasExt.{u} P.Modules :=
    hasExt_of_enoughInjectives.{u} (SheafOfModules.{u} P.ringCatSheaf)
  set R := InjectiveResolution.of T with hR
  set eM := (DerivedCategory.singleFunctors P.Modules).shiftIso (n : ℤ) (-(n : ℤ)) 0
    (add_neg_cancel _) with heM
  set x : Abelian.Ext (MonoidalCategoryStruct.tensorUnit P.Modules) T n :=
    Abelian.Ext.homEquiv.symm (a ≫ eM.inv.app T) with hx
  set hσ : InjectiveResolution.Hom R R (T.globalSectionsSmul gP) := by
    refine ⟨{ f := fun i => (R.cocomplex.X i).globalSectionsSmul gP, comm' := ?_ }, ?_⟩
    · intro i j _
      exact AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_naturality
        (R.cocomplex.d i j) gP
    · dsimp only
      exact (AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_naturality
        (R.ι.f 0) gP).symm
  obtain ⟨f, hf, hxeq⟩ := R.extMk_surjective x (n + 1) rfl
  have hxL : (Abelian.Ext.mk₀
        ((MonoidalCategoryStruct.tensorUnit P.Modules).globalSectionsSmul gP)).comp x
        (zero_add n) =
      R.extMk (((MonoidalCategoryStruct.tensorUnit P.Modules).globalSectionsSmul gP) ≫ f)
        (n + 1) rfl (by simp [hf]) := by
    rw [← hxeq]
    exact R.mk₀_comp_extMk f (n + 1) rfl hf _
  have hxR : x.comp (Abelian.Ext.mk₀ (T.globalSectionsSmul gP)) (add_zero n) =
      R.extMk (f ≫ hσ.hom.f n) (n + 1) rfl (by simp [reassoc_of% hf]) := by
    rw [← hxeq]
    exact R.extMk_comp_mk₀ f (n + 1) rfl hf hσ
  have hnat : ((MonoidalCategoryStruct.tensorUnit P.Modules).globalSectionsSmul gP) ≫ f =
      f ≫ hσ.hom.f n :=
    AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_naturality f gP
  have hEq : (Abelian.Ext.mk₀
        ((MonoidalCategoryStruct.tensorUnit P.Modules).globalSectionsSmul gP)).comp x
        (zero_add n) =
      x.comp (Abelian.Ext.mk₀ (T.globalSectionsSmul gP)) (add_zero n) := by
    rw [hxL, hxR]
    congr 1
  have hhom := congrArg Abelian.Ext.hom hEq
  have hxhom : x.hom = a ≫ eM.inv.app T := by
    rw [hx]
    exact Equiv.apply_symm_apply _ _
  have hL : Abelian.Ext.hom ((Abelian.Ext.mk₀
        ((MonoidalCategoryStruct.tensorUnit P.Modules).globalSectionsSmul gP)).comp x
        (zero_add n)) =
      (DerivedCategory.singleFunctor P.Modules 0).map
        ((MonoidalCategoryStruct.tensorUnit P.Modules).globalSectionsSmul gP) ≫
        (a ≫ eM.inv.app T) := by
    simp [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp, hxhom]
  have hR2 : Abelian.Ext.hom (x.comp (Abelian.Ext.mk₀ (T.globalSectionsSmul gP))
      (add_zero n)) =
      (a ≫ eM.inv.app T) ≫
        ((DerivedCategory.singleFunctor P.Modules 0).map
          (T.globalSectionsSmul gP))⟦(n : ℤ)⟧' := by
    simp [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀, hxhom]
  rw [hL, hR2] at hhom
  have hnat2 : (a ≫ eM.inv.app T) ≫
        ((DerivedCategory.singleFunctor P.Modules 0).map
          (T.globalSectionsSmul gP))⟦(n : ℤ)⟧' =
      (a ≫ (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).map
        (T.globalSectionsSmul gP)) ≫ eM.inv.app T := by
    have hnat := eM.inv.naturality (T.globalSectionsSmul gP)
    simp only [Functor.comp_map, CategoryTheory.Category.assoc] at hnat ⊢
    rw [hnat]
  rw [hnat2] at hhom
  have hhom2 : ((DerivedCategory.singleFunctor P.Modules 0).map
        ((MonoidalCategoryStruct.tensorUnit P.Modules).globalSectionsSmul gP) ≫ a) ≫
        eM.inv.app T =
      (a ≫ (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).map
        (T.globalSectionsSmul gP)) ≫ eM.inv.app T := by
    simpa only [CategoryTheory.Category.assoc] using hhom
  exact (cancel_mono (eM.inv.app T)).1 hhom2

/-- The pullback-structure-sheaf isomorphism intertwines multiplication by a global function on
the base with multiplication by its pullback. -/
private theorem derivedPullbackStructureSheafIso_hom_intertwine {S P : Scheme.{u}}
    (p : P ⟶ S) (g : Γ(S, ⊤)) :
    L[p].map σ[S, g] ≫ (derivedPullbackStructureSheafIso p).hom =
      (derivedPullbackStructureSheafIso p).hom ≫ σ[P, p.appTop g] := by
  let _ := (AlgebraicGeometry.Scheme.Modules.hasAbsoluteLeftDerivedPullback p).choose
  have hmod : (Scheme.Modules.pullback p).map
        (Scheme.Modules.globalSectionsSmul (X := S) (SheafOfModules.unit S.ringCatSheaf) g) ≫
        (pullbackObjUnitIso p).hom =
      (pullbackObjUnitIso p).hom ≫
        Scheme.Modules.globalSectionsSmul (X := P) (SheafOfModules.unit P.ringCatSheaf)
          (p.appTop g) := by
    refine (congrArg (· ≫ (pullbackObjUnitIso p).hom)
      (Scheme.Modules.pullback_map_globalSectionsSmul p
        (SheafOfModules.unit S.ringCatSheaf : S.Modules) g)).trans ?_
    exact Scheme.Modules.globalSectionsSmul_naturality (pullbackObjUnitIso p).hom _
  set OS : S.Modules := SheafOfModules.unit S.ringCatSheaf with hOS
  set sc := HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pullback p) (ComplexShape.up ℤ) 0 with hsc
  have hcomplex : ((Scheme.Modules.pullback p).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((CochainComplex.singleFunctor S.Modules 0).map (OS.globalSectionsSmul g)) ≫
        ((sc.app OS).hom ≫
          (CochainComplex.singleFunctor P.Modules 0).map (pullbackObjUnitIso p).hom) =
      ((sc.app OS).hom ≫
          (CochainComplex.singleFunctor P.Modules 0).map (pullbackObjUnitIso p).hom) ≫
        (CochainComplex.singleFunctor P.Modules 0).map
          (Scheme.Modules.globalSectionsSmul (X := P) (SheafOfModules.unit P.ringCatSheaf)
            (p.appTop g)) := by
    have hn := sc.hom.naturality (OS.globalSectionsSmul g)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg _ ?_
    exact ((CochainComplex.singleFunctor P.Modules 0).map_comp _ _).symm.trans
      ((congrArg _ hmod).trans ((CochainComplex.singleFunctor P.Modules 0).map_comp _ _))
  rw [AlgebraicGeometry.Scheme.Modules.derivedPullbackStructureSheafIso_hom]
  have hα := (Functor.totalLeftDerivedCounit
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback p) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
      DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).naturality
    ((CochainComplex.singleFunctor S.Modules 0).map (OS.globalSectionsSmul g))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hα).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg _ ?_
  exact (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg _ hcomplex).trans (DerivedCategory.Q.map_comp _ _))

/-- Evaluating through an exact functor commutes with an endomorphism of the coefficient. -/
private theorem evaluation_comp_map_single {A B : Type*} [Category A] [Category B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℕ) {T : A} (φ : T ⟶ T)
    {X : DerivedCategory A} {Y : DerivedCategory B}
    (u : Y ⟶ F.mapDerivedCategory.obj X)
    (a : X ⟶ (DerivedCategory.singleFunctor A (-(n : ℤ))).obj T) :
    u ≫ F.mapDerivedCategory.map (a ≫ (DerivedCategory.singleFunctor A (-(n : ℤ))).map φ) ≫
        (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫
        ((DerivedCategory.singleFunctors B).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).inv.app (F.obj T) =
      (u ≫ F.mapDerivedCategory.map a ≫
        (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫
        ((DerivedCategory.singleFunctors B).shiftIso (n : ℤ) (-(n : ℤ)) 0
          (add_neg_cancel _)).inv.app (F.obj T)) ≫
        ((DerivedCategory.singleFunctor B 0).map (F.map φ))⟦(n : ℤ)⟧' := by
  have h1 := (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.naturality φ
  have h2 := ((DerivedCategory.singleFunctors B).shiftIso (n : ℤ) (-(n : ℤ)) 0
    (add_neg_cancel _)).inv.naturality (F.map φ)
  simp only [Functor.comp_map] at h1 h2
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h1]
  exact congrArg (fun z ↦ u ≫ F.mapDerivedCategory.map a ≫
    (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫ z) h2

/-- Multiplying a section by a global function on the base multiplies its evaluation class by the
pulled-back function. -/
theorem derivedSectionEvaluatesAtClass.smul
    {S P : Scheme.{u}} {p : P ⟶ S} {T : P.Modules} {n : ℕ} {d : Cohomology T n}
    {ξ : derivedStructureSheaf S ⟶
      R[p].obj ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)}
    (g : Γ(S, ⊤)) (hξ : derivedSectionEvaluatesAtClass p T n d ξ) :
    derivedSectionEvaluatesAtClass p T n (p.appTop g • d) (σ[S, g] ≫ ξ) := by
  have hadj : ((derivedAdjunction p).homEquiv (derivedStructureSheaf S)
        ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)).symm (σ[S, g] ≫ ξ) =
      L[p].map σ[S, g] ≫
        ((derivedAdjunction p).homEquiv (derivedStructureSheaf S)
          ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)).symm ξ :=
    (derivedAdjunction p).homEquiv_naturality_left_symm _ _
  have hpull : (derivedPullbackStructureSheafIso p).inv ≫ L[p].map σ[S, g] =
      σ[P, p.appTop g] ≫ (derivedPullbackStructureSheafIso p).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact derivedPullbackStructureSheafIso_hom_intertwine p g
  have hξP : (derivedPullbackStructureSheafIso p).inv ≫
        ((derivedAdjunction p).homEquiv (derivedStructureSheaf S)
          ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)).symm (σ[S, g] ≫ ξ) =
      ((derivedPullbackStructureSheafIso p).inv ≫
          ((derivedAdjunction p).homEquiv (derivedStructureSheaf S)
            ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)).symm ξ) ≫
        (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).map
          (T.globalSectionsSmul (p.appTop g)) := by
    rw [hadj, ← Category.assoc, hpull, Category.assoc]
    exact derivedMap_single_globalSectionsSmul_intertwine T n (p.appTop g) _
  have hsmul : p.appTop g • d = d.comp (Abelian.Ext.mk₀
      ((SheafOfModules.toSheaf P.ringCatSheaf).map (T.globalSectionsSmul (p.appTop g))))
      (add_zero n) := by
    rw [AlgebraicGeometry.Scheme.Modules.cohomology_smul]
    rfl
  have htop : Abelian.Ext.hom (p.appTop g • d) = Abelian.Ext.hom d ≫
      ((DerivedCategory.singleFunctor _ 0).map
        ((SheafOfModules.toSheaf P.ringCatSheaf).map
          (T.globalSectionsSmul (p.appTop g))))⟦(n : ℤ)⟧' := by
    rw [hsmul, Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  have hev := derivedSectionEvaluatesAtClass.evaluation hξ
  apply derivedSectionEvaluatesAtClass.of_evaluation
  dsimp only at hev ⊢
  rw [hξP, htop, ← hev]
  have h := evaluation_comp_map_single (SheafOfModules.toSheaf P.ringCatSheaf) n
    (T.globalSectionsSmul (p.appTop g))
    (((SheafOfModules.toSheaf P.ringCatSheaf).mapDerivedCategorySingleFunctor 0).inv.app
      (SheafOfModules.unit P.ringCatSheaf))
    ((derivedPullbackStructureSheafIso p).inv ≫
      ((derivedAdjunction p).homEquiv (derivedStructureSheaf S)
        ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)).symm ξ)
  exact (congrArg (fun z ↦ _ ≫ z) h).trans (Category.assoc _ _ _).symm

/-- The constant unit of `O_P` sends `1` to the unit section. -/
private theorem constantUnit_apply (P : Scheme.{u})
    (s : ((SheafOfModules.toSheaf P.ringCatSheaf).obj
      (SheafOfModules.unit P.ringCatSheaf)).obj.obj (op ⊤)) :
    ConcreteCategory.hom ((constantSheafAdj _ AddCommGrpCat.{u} isTerminalTop).homEquiv
        _ _ (Abelian.Ext.homEquiv₀ ((Sheaf.H.equiv₀ ((SheafOfModules.toSheaf P.ringCatSheaf).obj
          (SheafOfModules.unit P.ringCatSheaf)) isTerminalTop).symm s))) (ULift.up 1) = s := by
  have h := Stacks.CategoryTheory.Sheaf.H.equiv₀_mk₀ isTerminalTop
    (Abelian.Ext.homEquiv₀ ((Sheaf.H.equiv₀ ((SheafOfModules.toSheaf P.ringCatSheaf).obj
      (SheafOfModules.unit P.ringCatSheaf)) isTerminalTop).symm s))
  rw [← Abelian.Ext.homEquiv₀_symm_apply, Equiv.symm_apply_apply,
    AddEquiv.apply_symm_apply, AddCommGrpCat.uliftZMultiplesAddEquiv_apply_eq] at h
  exact h.symm

/-- A section evaluating to a given class is unique. -/
theorem derivedSectionEvaluatesAtClass.unique
    {S P : Scheme.{u}} {p : P ⟶ S} {T : P.Modules} {n : ℕ} {c : Cohomology T n}
    {ξ₁ ξ₂ : derivedStructureSheaf S ⟶
      R[p].obj ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)}
    (h₁ : derivedSectionEvaluatesAtClass p T n c ξ₁)
    (h₂ : derivedSectionEvaluatesAtClass p T n c ξ₂) : ξ₁ = ξ₂ := by
  have h := (derivedSectionEvaluatesAtClass.evaluation h₁).trans
    (derivedSectionEvaluatesAtClass.evaluation h₂).symm
  have hinj := projectiveSpaceEvaluation_derived_injective T n _
    (constantUnit_apply P (1 : P.presheaf.obj (op ⊤)))
  exact ((derivedAdjunction p).homEquiv (derivedStructureSheaf S) _).symm.injective
    ((Iso.cancel_iso_inv_left (derivedPullbackStructureSheafIso p) _ _).1 (hinj h))

/-- Every section evaluates to some cohomology class. -/
theorem derivedSectionEvaluatesAtClass.exists_class
    {S P : Scheme.{u}} (p : P ⟶ S) (T : P.Modules) (n : ℕ)
    (ξ : derivedStructureSheaf S ⟶
      R[p].obj ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)) :
    ∃ d : Cohomology T n, derivedSectionEvaluatesAtClass p T n d ξ := by
  refine ⟨Abelian.Ext.homEquiv.symm ?_, derivedSectionEvaluatesAtClass.of_evaluation ?_⟩
  rotate_left
  · exact (Equiv.apply_symm_apply _ _).symm

/-- Every cohomology class is the evaluation class of some section. -/
theorem derivedSectionEvaluatesAtClass.exists_section
    {S P : Scheme.{u}} (p : P ⟶ S) (T : P.Modules) (n : ℕ) (c : Cohomology T n) :
    ∃ ξ : derivedStructureSheaf S ⟶
        R[p].obj ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T),
      derivedSectionEvaluatesAtClass p T n c ξ := by
  let _ : HasExt.{u} (SheafOfModules.{u} P.ringCatSheaf) :=
    hasExt_of_enoughInjectives.{u} (SheafOfModules.{u} P.ringCatSheaf)
  let F := SheafOfModules.toSheaf P.ringCatSheaf
  let ρ := Abelian.Ext.homEquiv₀ ((Sheaf.H.equiv₀ (F.obj (SheafOfModules.unit P.ringCatSheaf))
    isTerminalTop).symm (show (F.obj (SheafOfModules.unit P.ringCatSheaf)).obj.obj (op ⊤) from
      (1 : P.presheaf.obj (op ⊤))))
  have hbij : Function.Bijective (Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor F ρ T n) :=
    projectiveSpaceEvaluation_ext_bijective T n ρ (constantUnit_apply P _)
  let eM := (DerivedCategory.singleFunctors (SheafOfModules.{u} P.ringCatSheaf)).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (add_neg_cancel _)
  let eA := (DerivedCategory.singleFunctors
    (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})).shiftIso (n : ℤ) (-(n : ℤ)) 0
    (add_neg_cancel _)
  let ψ := eA.hom.app (F.obj T) ≫ (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).inv.app T ≫
    F.mapDerivedCategory.map (eM.inv.app T) ≫
    (F.mapDerivedCategory.commShiftIso (n : ℤ)).hom.app _ ≫
    ((F.mapDerivedCategorySingleFunctor 0).hom.app T)⟦(n : ℤ)⟧'
  have key : ∀ a : (DerivedCategory.singleFunctor (SheafOfModules.{u} P.ringCatSheaf) 0).obj
        (SheafOfModules.unit P.ringCatSheaf) ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{u} P.ringCatSheaf) (-(n : ℤ))).obj T,
      ((DerivedCategory.singleFunctor _ 0).map ρ ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app (SheafOfModules.unit P.ringCatSheaf) ≫
        F.mapDerivedCategory.map a ≫
        (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫
        eA.inv.app (F.obj T)) ≫ ψ =
      (Stacks.CategoryTheory.Abelian.mk₀CompMapExactFunctor F ρ T n
        (Abelian.Ext.homEquiv.symm (a ≫ eM.inv.app T))).hom := by
    intro a
    change _ = ((Abelian.Ext.mk₀ ρ).comp
      ((Abelian.Ext.homEquiv.symm (a ≫ eM.inv.app T)).mapExactFunctor F) (zero_add n)).hom
    rw [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp]
    refine Eq.trans ?_ (congrArg (fun y ↦ _ ≫ y)
      (Abelian.Ext.mapExactFunctor_hom F
        (Abelian.Ext.homEquiv.symm (a ≫ eM.inv.app T)))).symm
    have hz : (Abelian.Ext.homEquiv.symm (a ≫ eM.inv.app T)).hom = a ≫ eM.inv.app T :=
      Equiv.apply_symm_apply _ _
    rw [hz, ShiftedHom.map]
    simp only [ψ, Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]
    exact congrArg (fun z ↦ (DerivedCategory.singleFunctor _ 0).map ρ ≫
      (F.mapDerivedCategorySingleFunctor 0).inv.app (SheafOfModules.unit P.ringCatSheaf) ≫
      F.mapDerivedCategory.map a ≫ z)
      (Iso.hom_inv_id_app_assoc (F.mapDerivedCategorySingleFunctor (-(n : ℤ))) T _)
  have : IsIso ψ := by
    exact IsIso.comp_isIso' (eA.app (F.obj T)).isIso_hom (IsIso.comp_isIso'
      ((F.mapDerivedCategorySingleFunctor (-(n : ℤ))).app T).isIso_inv (IsIso.comp_isIso'
      (F.mapDerivedCategory.mapIso (eM.symm.app T)).isIso_hom (IsIso.comp_isIso'
      ((F.mapDerivedCategory.commShiftIso (n : ℤ)).app _).isIso_hom
      ((shiftFunctor _ (n : ℤ)).mapIso
        ((F.mapDerivedCategorySingleFunctor 0).app T)).isIso_hom)))
  obtain ⟨y, hy⟩ := hbij.2 (Abelian.Ext.homEquiv.symm (Abelian.Ext.hom c ≫ ψ))
  let a := y.hom ≫ eM.hom.app T
  have ha : Abelian.Ext.homEquiv.symm (a ≫ eM.inv.app T) = y := by
    rw [Equiv.symm_apply_eq]
    exact (Category.assoc _ _ _).trans ((congrArg (y.hom ≫ ·)
      (eM.hom_inv_id_app T)).trans (Category.comp_id _))
  refine ⟨(derivedAdjunction p).homEquiv _ _ ((derivedPullbackStructureSheafIso p).hom ≫ a),
    derivedSectionEvaluatesAtClass.of_evaluation ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply]
  refine (cancel_mono ψ).1 ?_
  refine (congrArg (fun z ↦ ((DerivedCategory.singleFunctor _ 0).map ρ ≫
      (F.mapDerivedCategorySingleFunctor 0).inv.app (SheafOfModules.unit P.ringCatSheaf) ≫
      F.mapDerivedCategory.map z ≫ (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫
      eA.inv.app (F.obj T)) ≫ ψ)
    (Iso.inv_hom_id_assoc (derivedPullbackStructureSheafIso p) a)).trans ?_
  refine (key a).trans ?_
  rw [ha, hy]
  exact Equiv.apply_symm_apply _ _

end HodgeAtoms

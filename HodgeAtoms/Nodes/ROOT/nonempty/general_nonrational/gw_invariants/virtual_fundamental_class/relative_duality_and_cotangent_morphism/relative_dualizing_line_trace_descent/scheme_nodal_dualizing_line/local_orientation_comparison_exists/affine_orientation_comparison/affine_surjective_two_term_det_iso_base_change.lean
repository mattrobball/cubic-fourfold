module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso_scalar_extension
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import StacksFrontier.Homology.TwoTermComplex.DeterminantLineBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso_congr

public section

open CategoryTheory Module TensorProduct
open scoped ChangeOfRings

universe u

namespace HodgeAtoms

/-- Degreewise extension-of-scalars functor on integer cochain complexes. -/
noncomputable abbrev cochainComplexExtendScalars (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} B) ℤ :=
  (ModuleCat.extendScalars (algebraMap R B)).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Canonical identification of the extended-scalars determinant space with the
determinant space of the extended-scalars complex. -/
noncomputable def affineTwoTermDetSpaceBaseChange
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁) :
    letI := hK.finite₀
    letI := hK.projective₀
    letI := hK.finite₁
    letI := hK.projective₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hK.rank₁
    B ⊗[R] ((⋀[R]^k₀ ↑(K.X 0)) ⊗[R] Dual R ↑(⋀[R]^k₁ ↑(K.X (-1)))) ≃ₗ[B]
      (⋀[B]^k₀ ↑(((cochainComplexExtendScalars R B).obj K).X 0)) ⊗[B]
        Dual B ↑(⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) :=
  letI := hK.finite₀
  letI := hK.projective₀
  letI := hK.finite₁
  letI := hK.projective₁
  letI := hKB.finite₀
  letI := hKB.projective₀
  letI := hKB.finite₁
  letI := hKB.projective₁
  letI := exteriorPower.invertible_of_rankAtStalk_eq hK.rank₁
  letI := exteriorPower.invertible_of_rankAtStalk_eq hKB.rank₁
  letI : Module.Finite R ↑(⋀[R]^k₁ ↑(K.X (-1))) := inferInstance
  letI : Module.Projective R ↑(⋀[R]^k₁ ↑(K.X (-1))) := inferInstance
  let c₀ := (ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv
  let c₁ := (ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv
  let e₀ := (exteriorPower.baseChangeEquiv R ↑(K.X 0) B k₀).trans (c₀.symm.exteriorPower k₀)
  let e₁ := (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans (c₁.symm.exteriorPower k₁)
  let eDual := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := B)
    (M := ↑(⋀[R]^k₁ ↑(K.X (-1))))
  (AlgebraTensorModule.distribBaseChange R B
      (⋀[R]^k₀ ↑(K.X 0)) (Dual R ↑(⋀[R]^k₁ ↑(K.X (-1))))).trans
    (TensorProduct.congr e₀ (eDual.trans (Module.Dual.congr e₁)))

/-- Degree-zero factor of `affineSurjectiveTwoTermDetIso_baseChange_tmul`: the
scalar-extended degree-zero determinant identification, transported along the
kernel equivalence `κB`, agrees with the base change of the degree-zero
short-exact determinant isomorphism. -/
@[blueprint "HodgeAtoms.affineSurjectiveTwoTermDetIso_baseChange_tmul_deg0"]
theorem affineSurjectiveTwoTermDetIso_baseChange_tmul_deg0
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R] [Nontrivial B]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) (hL : HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁)
    (hLB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj L) l₀ l₁)
    [QuasiIso ((cochainComplexExtendScalars R B).map f)] :
    let M := LinearMap.ker (f.f (-1)).hom
    let hker := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
    letI : Module.Finite R M := hker.1
    letI : Module.Projective R M := hker.2.1
    let m := Classical.choose hker.2.2.2.2
    let hspec := Classical.choose_spec hker.2.2.2.2
    letI : Module.Finite R ↑(L.X 0) := hL.finite₀
    letI : Module.Projective R ↑(L.X 0) := hL.projective₀
    let w₀ := sesDetIso hspec.2.2 hL.rank₀ ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom
      hker.2.2.1 hker.2.2.2.1 hs₀
    let cast₀ := LinearEquiv.ofEq (⋀[R]^k₀ ↑(K.X 0)) (⋀[R]^(m + l₀) ↑(K.X 0))
      (congrArg (fun n => ⋀[R]^n ↑(K.X 0)) hspec.1.symm)
    let fB := (cochainComplexExtendScalars R B).map f
    let hs₀B : Function.Surjective (fB.f 0).hom :=
      cochainComplex_extendScalars_map_surjective f 0 hs₀
    let hs₁B : Function.Surjective (fB.f (-1)).hom :=
      cochainComplex_extendScalars_map_surjective f (-1) hs₁
    let hBK := affineSurjectiveTwoTermKernel hKB hLB fB hs₀B hs₁B
    letI : Module.Finite B (LinearMap.ker (fB.f (-1)).hom) := hBK.1
    letI : Module.Projective B (LinearMap.ker (fB.f (-1)).hom) := hBK.2.1
    letI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj L).X 0) := hLB.finite₀
    letI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj L).X 0) := hLB.projective₀
    let mB := Classical.choose hBK.2.2.2.2
    let hspecB := Classical.choose_spec hBK.2.2.2.2
    let hmB : mB = m := by have h1 := hspec.1; have h2 := hspecB.1; omega
    let w0B := sesDetIso hspecB.2.2 hLB.rank₀
      ((((cochainComplexExtendScalars R B).obj K).d (-1) 0).hom.comp
        (LinearMap.ker (fB.f (-1)).hom).subtype)
      (fB.f 0).hom hBK.2.2.1 hBK.2.2.2.1 hs₀B
    let cast0B := LinearEquiv.ofEq (⋀[B]^k₀ ↑(((cochainComplexExtendScalars R B).obj K).X 0))
      (⋀[B]^(mB + l₀) ↑(((cochainComplexExtendScalars R B).obj K).X 0))
      (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X 0)) hspecB.1.symm)
    let e0K := (exteriorPower.baseChangeEquiv R ↑(K.X 0) B k₀).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm).exteriorPower k₀)
    ∀ (κB : (B ⊗[R] M) ≃ₗ[B] (LinearMap.ker (fB.f (-1)).hom))
      (hκB : ∀ t, ((κB t : LinearMap.ker (fB.f (-1)).hom) :
          ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm)
          ((LinearMap.ker (f.f (-1)).hom).subtype.baseChange B t))
      (x₀ : ⋀[R]^m M) (z₀ : ⋀[R]^l₀ ↑(L.X 0)),
      cast0B (e0K (1 ⊗ₜ[R] (cast₀.symm (w₀ (x₀ ⊗ₜ[R] z₀))))) =
        w0B (((LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
            (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
            (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))
          (exteriorPower.map m κB (exteriorPower.baseChangeEquiv R M B m (1 ⊗ₜ[R] x₀)))) ⊗ₜ[B]
        (((exteriorPower.baseChangeEquiv R ↑(L.X 0) B l₀).trans
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X 0)).toLinearEquiv.symm).exteriorPower l₀))
          (1 ⊗ₜ[R] z₀))) := by
  intro M hker m hspec w₀ cast₀ fB hs₀B hs₁B hBK mB hspecB hmB w0B cast0B e0K κB hκB x₀ z₀
  haveI : Module.Finite R M := hker.1
  haveI : Module.Projective R M := hker.2.1
  haveI : Module.Finite R ↑(L.X 0) := hL.finite₀
  haveI : Module.Projective R ↑(L.X 0) := hL.projective₀
  haveI : Module.Finite B (LinearMap.ker (fB.f (-1)).hom) := hBK.1
  haveI : Module.Projective B (LinearMap.ker (fB.f (-1)).hom) := hBK.2.1
  haveI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj L).X 0) := hLB.finite₀
  haveI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj L).X 0) := hLB.projective₀
  haveI : Module.Finite R ↑(K.X 0) := hK.finite₀
  haveI : Module.Projective R ↑(K.X 0) := hK.projective₀
  haveI : Module.Finite R ↑(K.X (-1)) := hK.finite₁
  haveI : Module.Projective R ↑(K.X (-1)) := hK.projective₁
  haveI : Module.Finite R ↑(L.X (-1)) := hL.finite₁
  haveI : Module.Projective R ↑(L.X (-1)) := hL.projective₁
  have hmBrank : ∀ p, Module.rankAtStalk (R := B) (LinearMap.ker (fB.f (-1)).hom) p = mB :=
    hspecB.2.2
  have hw₀def : w₀ = HodgeAtoms.sesDetIso hspec.2.2 hL.rank₀
      ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom hker.2.2.1 hker.2.2.2.1 hs₀ := rfl
  have hw0Bdef : w0B = HodgeAtoms.sesDetIso hspecB.2.2 hLB.rank₀
      ((((cochainComplexExtendScalars R B).obj K).d (-1) 0).hom.comp
        (LinearMap.ker (fB.f (-1)).hom).subtype)
      (fB.f 0).hom hBK.2.2.1 hBK.2.2.2.1 hs₀B := rfl
  have hcast0Bdef : cast0B = LinearEquiv.ofEq
      (⋀[B]^k₀ ↑(((cochainComplexExtendScalars R B).obj K).X 0))
      (⋀[B]^(mB + l₀) ↑(((cochainComplexExtendScalars R B).obj K).X 0))
      (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X 0))
        hspecB.1.symm) := rfl
  have he0Kdef : e0K = (exteriorPower.baseChangeEquiv R ↑(K.X 0) B k₀).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm).exteriorPower k₀) := rfl
  have hmapTmul : ∀ (i : ℤ) (a : B) (x : ↑(K.X i)),
      (fB.f i).hom (a ⊗ₜ[R] x) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X i)).toLinearEquiv.symm)
          (a ⊗ₜ[R] ((f.f i).hom x)) := by
    intro i a x
    show ((ModuleCat.extendScalars (algebraMap R B)).map (f.f i)) (a ⊗ₜ[R] x) =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X i)).inv) (a ⊗ₜ[R] ((f.f i).hom x))
    erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
  have hdTmul : ∀ (a : B) (x : ↑(K.X (-1))),
      (((cochainComplexExtendScalars R B).obj K).d (-1) 0).hom (a ⊗ₜ[R] x) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm)
          (a ⊗ₜ[R] ((K.d (-1) 0).hom x)) := by
    intro a x
    show ((ModuleCat.extendScalars (algebraMap R B)).map (K.d (-1) 0)) (a ⊗ₜ[R] x) =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).inv)
        (a ⊗ₜ[R] ((K.d (-1) 0).hom x))
    erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
  set xB : ⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom) :=
    (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
      (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
      (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))
      (exteriorPower.map m κB (exteriorPower.baseChangeEquiv R M B m (1 ⊗ₜ[R] x₀))) with hxBdef
  set zB : ⋀[B]^l₀ ↑(((cochainComplexExtendScalars R B).obj L).X 0) :=
    ((exteriorPower.baseChangeEquiv R ↑(L.X 0) B l₀).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X 0)).toLinearEquiv.symm).exteriorPower l₀))
      (1 ⊗ₜ[R] z₀) with hzBdef
  have hhyps0 := sesDetBaseChange_hyps (B := B) ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom
    hker.2.2.1 hker.2.2.2.1 hs₀
  have haB : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] M) p = m := by
    intro p
    rw [Module.rankAtStalk_baseChange]
    exact hspec.2.2 _
  have hbB0 : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] ↑(L.X 0)) p = l₀ := by
    intro p
    rw [Module.rankAtStalk_baseChange]
    exact hL.rank₀ _
  have hexp : ∀ {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
      (e : X ≃ₗ[B] Y) (n : ℕ) (y : ⋀[B]^n X),
      (e.exteriorPower n) y = exteriorPower.map n e.toLinearMap y := by
    intro X Y _ _ _ _ e n y
    exact LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap e n) y
  have hA : cast0B (e0K (1 ⊗ₜ[R] (cast₀.symm (w₀ (x₀ ⊗ₜ[R] z₀))))) = w0B (xB ⊗ₜ[B] zB) := by
    have hcast0s : cast₀.symm (w₀ (x₀ ⊗ₜ[R] z₀)) =
        (LinearEquiv.ofEq (⋀[R]^(m + l₀) ↑(K.X 0)) (⋀[R]^k₀ ↑(K.X 0))
          (congrArg (fun n => ⋀[R]^n ↑(K.X 0)) hspec.1)) (w₀ (x₀ ⊗ₜ[R] z₀)) := rfl
    have hofEqT : ∀ {n n' n'' : ℕ} (h : n = n') (h' : n' = n'')
        (y : ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X 0)),
        (LinearEquiv.ofEq (⋀[B]^n' ↑(((cochainComplexExtendScalars R B).obj K).X 0))
            (⋀[B]^n'' ↑(((cochainComplexExtendScalars R B).obj K).X 0))
            (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X 0)) h'))
          ((LinearEquiv.ofEq (⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X 0))
            (⋀[B]^n' ↑(((cochainComplexExtendScalars R B).obj K).X 0))
            (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X 0)) h)) y) =
          (LinearEquiv.ofEq (⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X 0))
            (⋀[B]^n'' ↑(((cochainComplexExtendScalars R B).obj K).X 0))
            (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X 0))
              (h.trans h'))) y := by
      intro n n' n'' h h' y
      subst h
      subst h'
      rfl
    have hLHS : cast0B (e0K (1 ⊗ₜ[R] (cast₀.symm (w₀ (x₀ ⊗ₜ[R] z₀))))) =
        (LinearEquiv.ofEq (⋀[B]^(m + l₀) ↑(((cochainComplexExtendScalars R B).obj K).X 0))
          (⋀[B]^(mB + l₀) ↑(((cochainComplexExtendScalars R B).obj K).X 0))
          (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X 0))
            (congrArg₂ (· + ·) hmB.symm rfl)))
          ((exteriorPower.map (m + l₀)
              ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm.toLinearMap))
            (exteriorPower.baseChangeEquiv R ↑(K.X 0) B (m + l₀)
              (1 ⊗ₜ[R] (w₀ (x₀ ⊗ₜ[R] z₀))))) := by
      have hexp0 : (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm).exteriorPower k₀)
          (exteriorPower.baseChangeEquiv R ↑(K.X 0) B k₀
            (1 ⊗ₜ[R] ((LinearEquiv.ofEq (⋀[R]^(m + l₀) ↑(K.X 0)) (⋀[R]^k₀ ↑(K.X 0))
              (congrArg (fun n => ⋀[R]^n ↑(K.X 0)) hspec.1)) (w₀ (x₀ ⊗ₜ[R] z₀))))) =
          exteriorPower.map k₀
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm.toLinearMap)
            (exteriorPower.baseChangeEquiv R ↑(K.X 0) B k₀
              (1 ⊗ₜ[R] ((LinearEquiv.ofEq (⋀[R]^(m + l₀) ↑(K.X 0)) (⋀[R]^k₀ ↑(K.X 0))
                (congrArg (fun n => ⋀[R]^n ↑(K.X 0)) hspec.1)) (w₀ (x₀ ⊗ₜ[R] z₀))))) :=
        hexp _ _ _
      rw [he0Kdef, hcast0Bdef, hcast0s, LinearEquiv.trans_apply, hexp0,
        exteriorPower_baseChangeEquiv_ofEq_tmul _ _ hspec.1,
        exteriorPower_map_ofEq _ _ _ hspec.1, hofEqT hspec.1 hspecB.1.symm]
    have hRHS : w0B (xB ⊗ₜ[B] zB) =
        (LinearEquiv.ofEq (⋀[B]^(m + l₀) ↑(((cochainComplexExtendScalars R B).obj K).X 0))
          (⋀[B]^(mB + l₀) ↑(((cochainComplexExtendScalars R B).obj K).X 0))
          (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X 0))
            (congrArg₂ (· + ·) hmB.symm rfl)))
          ((exteriorPower.map (m + l₀)
              ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm.toLinearMap))
            (exteriorPower.baseChangeEquiv R ↑(K.X 0) B (m + l₀)
              (1 ⊗ₜ[R] (w₀ (x₀ ⊗ₜ[R] z₀))))) := by
      have hcompat1 : ((((cochainComplexExtendScalars R B).obj K).d (-1) 0).hom.comp
            (LinearMap.ker (fB.f (-1)).hom).subtype).comp κB.toLinearMap =
          ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm.toLinearMap).comp
            (((K.d (-1) 0).hom.comp M.subtype).baseChange B) := by
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul a m =>
            simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype,
              LinearEquiv.coe_toLinearMap]
            rw [hκB]
            erw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul, hdTmul]
            rfl
        | add t₁ t₂ h₁ h₂ =>
            rw [map_add, map_add, h₁, h₂]
      have hcompat2 : (fB.f 0).hom.comp
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm.toLinearMap) =
          ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X 0)).toLinearEquiv.symm.toLinearMap).comp
            ((f.f 0).hom.baseChange B) := by
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul a x =>
            simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
            erw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul, hmapTmul]
            rfl
        | add t₁ t₂ h₁ h₂ =>
            rw [map_add, map_add, h₁, h₂]
      have hS := sesDetIso_congrMapCast (S := B) hmB.symm rfl haB hbB0 hmBrank hLB.rank₀
        (((K.d (-1) 0).hom.comp M.subtype).baseChange B) ((f.f 0).hom.baseChange B)
        hhyps0.1 hhyps0.2.1 hhyps0.2.2
        ((((cochainComplexExtendScalars R B).obj K).d (-1) 0).hom.comp
          (LinearMap.ker (fB.f (-1)).hom).subtype)
        (fB.f 0).hom hBK.2.2.1 hBK.2.2.2.1 hs₀B
        κB ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm)
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X 0)).toLinearEquiv.symm)
        hcompat1 hcompat2
        (exteriorPower.baseChangeEquiv R M B m (1 ⊗ₜ[R] x₀))
        (exteriorPower.baseChangeEquiv R ↑(L.X 0) B l₀ (1 ⊗ₜ[R] z₀))
      have hscal := HodgeAtoms.sesDetIso_scalar_extension (R := R) (B := B) hspec.2.2 hL.rank₀
        ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom hker.2.2.1 hker.2.2.2.1 hs₀
        haB hbB0 hhyps0.1 hhyps0.2.1 hhyps0.2.2 x₀ z₀
      rw [hw0Bdef, hxBdef, hzBdef, LinearEquiv.trans_apply]
      simp only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply] at hS
      rw [hexp]
      exact hS.trans (by rw [hscal, ← hw₀def])
    rw [hLHS, hRHS]
  exact hA

/-- Inner computation for the equivariance of the scalar-extended dual factor:
the regraded exterior-power transport of a pure tensor, cast and uncast along the
kernel equivalence, is the pure tensor of the cast. -/
@[blueprint "HodgeAtoms.affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1a1"]
theorem affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1a1
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R] [Nontrivial B]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) (hL : HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁)
    (hLB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj L) l₀ l₁)
    [QuasiIso ((cochainComplexExtendScalars R B).map f)] :
    let M := LinearMap.ker (f.f (-1)).hom
    let hker := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
    let m := Classical.choose hker.2.2.2.2
    let hspec := Classical.choose_spec hker.2.2.2.2
    let cast₁ := LinearEquiv.ofEq (⋀[R]^(m + l₁) ↑(K.X (-1))) (⋀[R]^k₁ ↑(K.X (-1)))
      (congrArg (fun n => ⋀[R]^n ↑(K.X (-1))) hspec.2.1)
    let fB := (cochainComplexExtendScalars R B).map f
    let hs₀B : Function.Surjective (fB.f 0).hom :=
      cochainComplex_extendScalars_map_surjective f 0 hs₀
    let hs₁B : Function.Surjective (fB.f (-1)).hom :=
      cochainComplex_extendScalars_map_surjective f (-1) hs₁
    let hBK := affineSurjectiveTwoTermKernel hKB hLB fB hs₀B hs₁B
    let mB := Classical.choose hBK.2.2.2.2
    let hspecB := Classical.choose_spec hBK.2.2.2.2
    let hmB : mB = m := by have h1 := hspec.1; have h2 := hspecB.1; omega
    let cast1B := LinearEquiv.ofEq (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) hspecB.2.1)
    let e1K := (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower k₁)
    let e1K' := (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower
        (m + l₁)) ≪≫ₗ
      (LinearEquiv.ofEq (⋀[B]^(m + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg₂ (· + ·) hmB.symm rfl)))
    ∀ (b : B) (s : ⋀[R]^(m + l₁) ↑(K.X (-1))),
      e1K.symm (cast1B (e1K' (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁) (b ⊗ₜ[R] s)))) =
        b ⊗ₜ[R] (cast₁ s) := by
  intro M hker m hspec cast₁ fB hs₀B hs₁B hBK mB hspecB hmB cast1B e1K e1K' b s
  have hcast₁def : cast₁ = LinearEquiv.ofEq (⋀[R]^(m + l₁) ↑(K.X (-1))) (⋀[R]^k₁ ↑(K.X (-1)))
      (congrArg (fun n => ⋀[R]^n ↑(K.X (-1))) hspec.2.1) := rfl
  have he1Kdef : e1K = (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower k₁) := rfl
  have hexp : ∀ {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
      (e : X ≃ₗ[B] Y) (n : ℕ) (y : ⋀[B]^n X),
      (e.exteriorPower n) y = exteriorPower.map n e.toLinearMap y := by
    intro X Y _ _ _ _ e n y
    exact LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap e n) y
  have hofEqT1 : ∀ {n n' n'' : ℕ} (h : n = n') (h' : n' = n'')
      (y : ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1))),
      (LinearEquiv.ofEq (⋀[B]^n' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (⋀[B]^n'' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) h'))
        ((LinearEquiv.ofEq (⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (⋀[B]^n' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) h)) y) =
        (LinearEquiv.ofEq (⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (⋀[B]^n'' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
            (h.trans h'))) y := by
    intro n n' n'' h h' y
    subst h
    subst h'
    rfl
  have hexpK1symm : ∀ (y : ⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1))),
                  (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower k₁).symm y =
                    exteriorPower.map k₁
                      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.toLinearMap) y := by
                intro y
                rw [LinearEquiv.exteriorPower_symm]
                simp only [LinearEquiv.symm_symm]
                exact hexp _ _ _
  calc e1K.symm (cast1B (e1K'
          (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁) (b ⊗ₜ[R] s))))
      = (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).symm
          (exteriorPower.map k₁
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.toLinearMap)
            (cast1B (e1K' (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁)
              (b ⊗ₜ[R] s))))) := by
        rw [he1Kdef]
        simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, hexpK1symm]
    _ = (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).symm
          (exteriorPower.map k₁
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.toLinearMap)
            ((LinearEquiv.ofEq (⋀[B]^(m + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
                (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
                (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
                  hspec.2.1))
              ((((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower (m + l₁))
                (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁) (b ⊗ₜ[R] s))))) := by
        congr 2
    _ = (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).symm
          ((LinearEquiv.ofEq (⋀[B]^(m + l₁) (B ⊗[R] ↑(K.X (-1))))
              (⋀[B]^k₁ (B ⊗[R] ↑(K.X (-1))))
              (congrArg (fun n => ⋀[B]^n (B ⊗[R] ↑(K.X (-1)))) hspec.2.1))
            (exteriorPower.map (m + l₁)
              ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.toLinearMap)
              ((((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower (m + l₁))
                (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁) (b ⊗ₜ[R] s))))) := by
        congr 1
        rw [hexp, exteriorPower_map_ofEq _ _ _ hspec.2.1]
    _ = (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).symm
          ((LinearEquiv.ofEq (⋀[B]^(m + l₁) (B ⊗[R] ↑(K.X (-1))))
              (⋀[B]^k₁ (B ⊗[R] ↑(K.X (-1))))
              (congrArg (fun n => ⋀[B]^n (B ⊗[R] ↑(K.X (-1)))) hspec.2.1))
            (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁) (b ⊗ₜ[R] s))) := by
        congr 1
        rw [hexp]
        congr 1
        exact exteriorPower.map_symm_map
          ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm) _
    _ = b ⊗ₜ[R] (cast₁ s) := by
        have hbs : (b ⊗ₜ[R] s) = b • (1 ⊗ₜ[R] s) := by
          rw [TensorProduct.smul_tmul']
          simp
        rw [hbs]
        simp only [map_smul]
        rw [← exteriorPower_baseChangeEquiv_ofEq_tmul _ _ hspec.2.1]
        simp only [map_smul, LinearEquiv.symm_apply_apply]
        rw [← hcast₁def]
        simp [TensorProduct.smul_tmul']

/-- Equivariance of the scalar-extended dual factor under regrading casts:
the degree-minus-one dual factor composed with the cast dual map equals the
base-changed cast dual map composed with the regraded dual factor and the
exterior-power transport. -/
@[blueprint "HodgeAtoms.affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1a"]
theorem affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1a
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R] [Nontrivial B]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) (hL : HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁)
    (hLB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj L) l₀ l₁)
    [QuasiIso ((cochainComplexExtendScalars R B).map f)] :
    let M := LinearMap.ker (f.f (-1)).hom
    let hker := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
    letI : Module.Finite R M := hker.1
    letI : Module.Projective R M := hker.2.1
    let m := Classical.choose hker.2.2.2.2
    let hspec := Classical.choose_spec hker.2.2.2.2
    let cast₁ := LinearEquiv.ofEq (⋀[R]^(m + l₁) ↑(K.X (-1))) (⋀[R]^k₁ ↑(K.X (-1)))
      (congrArg (fun n => ⋀[R]^n ↑(K.X (-1))) hspec.2.1)
    let fB := (cochainComplexExtendScalars R B).map f
    let hs₀B : Function.Surjective (fB.f 0).hom :=
      cochainComplex_extendScalars_map_surjective f 0 hs₀
    let hs₁B : Function.Surjective (fB.f (-1)).hom :=
      cochainComplex_extendScalars_map_surjective f (-1) hs₁
    let hBK := affineSurjectiveTwoTermKernel hKB hLB fB hs₀B hs₁B
    let mB := Classical.choose hBK.2.2.2.2
    let hspecB := Classical.choose_spec hBK.2.2.2.2
    let hmB : mB = m := by have h1 := hspec.1; have h2 := hspecB.1; omega
    let cast1B := LinearEquiv.ofEq (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) hspecB.2.1)
    letI : Module.Finite R ↑(K.X (-1)) := hK.finite₁
    letI : Module.Projective R ↑(K.X (-1)) := hK.projective₁
    let e1K := (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower k₁)
    let dualFactorK := TauCeti.Module.Dual.baseChangeEvaluationEquiv ≪≫ₗ Module.Dual.congr e1K
    let dualFactorK2 := TauCeti.Module.Dual.baseChangeEvaluationEquiv ≪≫ₗ
      Module.Dual.congr (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁))
    let e1K' := (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower
        (m + l₁)) ≪≫ₗ
      (LinearEquiv.ofEq (⋀[B]^(m + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg₂ (· + ·) hmB.symm rfl)))
    dualFactorK ≪≫ₗ cast1B.dualMap =
      (cast₁.dualMap.baseChange R B) ≪≫ₗ dualFactorK2 ≪≫ₗ Module.Dual.congr e1K' := by
  intro M hker m hspec cast₁ fB hs₀B hs₁B hBK mB hspecB hmB cast1B e1K dualFactorK dualFactorK2 e1K'
  have hcast₁def : cast₁ = LinearEquiv.ofEq (⋀[R]^(m + l₁) ↑(K.X (-1))) (⋀[R]^k₁ ↑(K.X (-1)))
      (congrArg (fun n => ⋀[R]^n ↑(K.X (-1))) hspec.2.1) := rfl
  have hcast1Bdef : cast1B = LinearEquiv.ofEq
      (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        hspecB.2.1) := rfl
  have he1Kdef : e1K = (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower k₁) := rfl
  have he1K'def : e1K' = (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower
        (m + l₁)) ≪≫ₗ
      (LinearEquiv.ofEq (⋀[B]^(m + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg₂ (· + ·) hmB.symm rfl))) := rfl
  have hexp : ∀ {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
      (e : X ≃ₗ[B] Y) (n : ℕ) (y : ⋀[B]^n X),
      (e.exteriorPower n) y = exteriorPower.map n e.toLinearMap y := by
    intro X Y _ _ _ _ e n y
    exact LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap e n) y
  have hofEqT1 : ∀ {n n' n'' : ℕ} (h : n = n') (h' : n' = n'')
      (y : ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1))),
      (LinearEquiv.ofEq (⋀[B]^n' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (⋀[B]^n'' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) h'))
        ((LinearEquiv.ofEq (⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (⋀[B]^n' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) h)) y) =
        (LinearEquiv.ofEq (⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (⋀[B]^n'' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
            (h.trans h'))) y := by
    intro n n' n'' h h' y
    subst h
    subst h'
    rfl
  have hE1 : dualFactorK ≪≫ₗ cast1B.dualMap =
      (cast₁.dualMap.baseChange R B) ≪≫ₗ dualFactorK2 ≪≫ₗ Module.Dual.congr e1K' := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
        simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply]
        apply LinearMap.ext
        intro ξ
        obtain ⟨s', hs'⟩ : ∃ s' : B ⊗[R] (⋀[R]^(m + l₁) ↑(K.X (-1))),
            ξ = e1K' (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁) s') :=
          ⟨(exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁)).symm (e1K'.symm ξ), by simp⟩
        rw [hs']
        clear hs' ξ
        induction s' using TensorProduct.inductionOn with
        | tmul b s =>
            have h1 := affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1a1 hK hL f hs₀ hs₁ hKB hLB b s
            have h1' : e1K.symm (cast1B (e1K'
                  (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁) (b ⊗ₜ[R] s)))) =
                b ⊗ₜ[R] cast₁ s := h1
            simp only [LinearEquiv.dualMap_apply, dualFactorK, LinearEquiv.trans_apply,
              Module.Dual.congr_apply_apply, LinearEquiv.symm_apply_apply,
              LinearEquiv.baseChange_tmul]
            rw [h1']
            simp only [dualFactorK2]
            simp only [LinearEquiv.trans_apply, Module.Dual.congr_apply_apply,
              LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
              TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
              TauCeti.Module.Dual.baseChangeEvaluation_tmul, LinearEquiv.dualMap_apply]
        | add s₁ s₂ h₁ h₂ =>
            simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | add t₁ t₂ h₁ h₂ =>
        simp only [map_add, h₁, h₂]
  exact hE1

/-- Scalar-dual form of the degree-minus-one short-exact determinant
isomorphism: its dual applied to the scalar-extended dual factor equals the
tensor product of the scalar-extended kernel and quotient duals. -/
@[blueprint "HodgeAtoms.affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1b"]
theorem affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1b
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R] [Nontrivial B]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) (hL : HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom) :
    let M := LinearMap.ker (f.f (-1)).hom
    let hker := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
    letI : Module.Finite R M := hker.1
    letI : Module.Projective R M := hker.2.1
    let m := Classical.choose hker.2.2.2.2
    let hspec := Classical.choose_spec hker.2.2.2.2
    letI : Module.Finite R ↑(L.X (-1)) := hL.finite₁
    letI : Module.Projective R ↑(L.X (-1)) := hL.projective₁
    letI : Module.Invertible R (⋀[R]^m M) := exteriorPower.invertible_of_rankAtStalk_eq hspec.2.2
    letI : Module.Invertible R (⋀[R]^l₁ ↑(L.X (-1))) :=
      exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
    let w₁ := sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom
      Subtype.val_injective (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
    letI : Module.Finite R ↑(K.X (-1)) := hK.finite₁
    letI : Module.Projective R ↑(K.X (-1)) := hK.projective₁
    let dualFactorK2 := TauCeti.Module.Dual.baseChangeEvaluationEquiv ≪≫ₗ
      Module.Dual.congr (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁))
    ∀ (α : Module.Dual R (⋀[R]^m M)) (β : Module.Dual R (⋀[R]^l₁ ↑(L.X (-1)))),
      let θ : Module.Dual R ((⋀[R]^m M) ⊗[R] (⋀[R]^l₁ ↑(L.X (-1)))) :=
        (TensorProduct.dualDistribEquiv R (⋀[R]^m M) (⋀[R]^l₁ ↑(L.X (-1)))) (α ⊗ₜ[R] β)
      let αB0 : Module.Dual B (⋀[B]^m (B ⊗[R] M)) :=
        Module.Dual.congr (exteriorPower.baseChangeEquiv R M B m)
          (TauCeti.Module.Dual.baseChangeEvaluationEquiv (1 ⊗ₜ[R] α))
      let βB0 : Module.Dual B (⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1)))) :=
        Module.Dual.congr (exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B l₁)
          (TauCeti.Module.Dual.baseChangeEvaluationEquiv (1 ⊗ₜ[R] β))
      (sesDetIso (by intro p; rw [Module.rankAtStalk_baseChange]; exact hspec.2.2 _)
          (by intro p; rw [Module.rankAtStalk_baseChange]; exact hL.rank₁ _)
          (M.subtype.baseChange B) ((f.f (-1)).hom.baseChange B)
          (sesDetBaseChange_hyps (B := B) M.subtype (f.f (-1)).hom Subtype.val_injective
            (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁).1
          (sesDetBaseChange_hyps (B := B) M.subtype (f.f (-1)).hom Subtype.val_injective
            (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁).2.1
          (sesDetBaseChange_hyps (B := B) M.subtype (f.f (-1)).hom Subtype.val_injective
            (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁).2.2).dualMap
        (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ))) =
      (TensorProduct.dualDistribEquiv B (⋀[B]^m (B ⊗[R] M)) (⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1)))))
        (αB0 ⊗ₜ[B] βB0) := by
  intro M hker m hspec w₁ dualFactorK2 α β θ αB0 βB0
  have hm : ∀ p, Module.rankAtStalk (R := R) M p = m := hspec.2.2
  haveI : Module.Finite R M := hker.1
  haveI : Module.Projective R M := hker.2.1
  haveI : Module.Finite R ↑(L.X (-1)) := hL.finite₁
  haveI : Module.Projective R ↑(L.X (-1)) := hL.projective₁
  have hmdef : m = Classical.choose (affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁).2.2.2.2 := rfl
  have hw₁def : w₁ = HodgeAtoms.sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom
      Subtype.val_injective (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁ := rfl
  have hhyps1 := sesDetBaseChange_hyps (B := B) M.subtype (f.f (-1)).hom Subtype.val_injective
    (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
  have haB : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] M) p = m := by
    intro p
    rw [Module.rankAtStalk_baseChange]
    exact hm _
  have hbB1 : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] ↑(L.X (-1))) p = l₁ := by
    intro p
    rw [Module.rankAtStalk_baseChange]
    exact hL.rank₁ _
  have hB2a : (HodgeAtoms.sesDetIso haB hbB1 (M.subtype.baseChange B)
        ((f.f (-1)).hom.baseChange B) hhyps1.1 hhyps1.2.1 hhyps1.2.2).dualMap
        (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ))) =
      (TensorProduct.dualDistribEquiv B (⋀[B]^m (B ⊗[R] M)) (⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1)))))
        (αB0 ⊗ₜ[B] βB0) := by
    have hmem : ∀ ξ : ⋀[B]^m (B ⊗[R] M), ξ ∈ Submodule.span B
        (Set.range fun x0 : ⋀[R]^m M =>
          exteriorPower.baseChangeEquiv R M B m (1 ⊗ₜ[R] x0)) := by
      intro ξ
      rw [← LinearEquiv.apply_symm_apply (exteriorPower.baseChangeEquiv R M B m) ξ]
      induction (exteriorPower.baseChangeEquiv R M B m).symm ξ using TensorProduct.inductionOn with
      | tmul a x0 =>
          have h1 : exteriorPower.baseChangeEquiv R M B m (a ⊗ₜ[R] x0) =
              a • exteriorPower.baseChangeEquiv R M B m (1 ⊗ₜ[R] x0) := by
            have h2 : (a ⊗ₜ[R] x0) = a • (1 ⊗ₜ[R] x0) := by
              rw [TensorProduct.smul_tmul']
              simp
            rw [h2, map_smul]
          rw [h1]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x0, rfl⟩)
      | add y z hy hz =>
          rw [map_add]
          exact Submodule.add_mem _ hy hz
    have hmemL : ∀ ζ : ⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1))), ζ ∈ Submodule.span B
        (Set.range fun z0 : ⋀[R]^l₁ ↑(L.X (-1)) =>
          exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B l₁ (1 ⊗ₜ[R] z0)) := by
      intro ζ
      rw [← LinearEquiv.apply_symm_apply (exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B l₁) ζ]
      induction (exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B l₁).symm ζ using
        TensorProduct.inductionOn with
      | tmul a z0 =>
          have h1 : exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B l₁ (a ⊗ₜ[R] z0) =
              a • exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B l₁ (1 ⊗ₜ[R] z0) := by
            have h2 : (a ⊗ₜ[R] z0) = a • (1 ⊗ₜ[R] z0) := by
              rw [TensorProduct.smul_tmul']
              simp
            rw [h2, map_smul]
          rw [h1]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z0, rfl⟩)
      | add y z hy hz =>
          rw [map_add]
          exact Submodule.add_mem _ hy hz
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul ξ ζ =>
        refine Submodule.span_induction₂ (p := fun ξ ζ _ _ =>
          ((HodgeAtoms.sesDetIso haB hbB1 (M.subtype.baseChange B)
              ((f.f (-1)).hom.baseChange B) hhyps1.1 hhyps1.2.1 hhyps1.2.2).dualMap
            (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ)))) (ξ ⊗ₜ[B] ζ) =
            ((TensorProduct.dualDistribEquiv B (⋀[B]^m (B ⊗[R] M))
              (⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1))))) (αB0 ⊗ₜ[B] βB0)) (ξ ⊗ₜ[B] ζ))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hmem ξ) (hmemL ζ)
        · intro ξ ζ hξ hζ
          obtain ⟨x0, rfl⟩ := hξ
          obtain ⟨z0, rfl⟩ := hζ
          have hscal1 := HodgeAtoms.sesDetIso_scalar_extension (R := R) (B := B) hm hL.rank₁
            M.subtype (f.f (-1)).hom Subtype.val_injective
            (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
            haB hbB1 hhyps1.1 hhyps1.2.1 hhyps1.2.2 x0 z0
          have hφ : (w₁.dualMap.symm θ) (w₁ (x0 ⊗ₜ[R] z0)) = θ (x0 ⊗ₜ[R] z0) := by
            have h := LinearMap.congr_fun (LinearEquiv.apply_symm_apply w₁.dualMap θ)
              (x0 ⊗ₜ[R] z0)
            simpa [LinearEquiv.dualMap_apply] using h
          simp only [dualFactorK2]
          rw [LinearEquiv.dualMap_apply, LinearEquiv.trans_apply,
            Module.Dual.congr_apply_apply, hscal1]
          erw [← hw₁def]
          simp only [LinearEquiv.symm_apply_apply,
            TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
            TauCeti.Module.Dual.baseChangeEvaluation_tmul, hφ, θ,
            TensorProduct.dualDistribEquiv_tmul_tmul, αB0, βB0, Module.Dual.congr_apply_apply,
            map_mul, mul_one, one_mul]
        · intro ζ _
          simp only [TensorProduct.zero_tmul, LinearMap.map_zero]
        · intro ξ _
          simp only [TensorProduct.tmul_zero, LinearMap.map_zero]
        · intro ξ₁ ξ₂ ζ _ _ _ ih₁ ih₂
          simp only [TensorProduct.add_tmul, map_add]
          rw [ih₁, ih₂]
        · intro ξ ζ₁ ζ₂ _ _ _ ih₁ ih₂
          simp only [TensorProduct.tmul_add, map_add]
          rw [ih₁, ih₂]
        · intro r ξ ζ _ _ ih
          simp only [← TensorProduct.smul_tmul', map_smul, ih]
        · intro r ξ ζ _ _ ih
          simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, ih]
    | add t₁ t₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂]
  exact hB2a

/-- Degree-minus-one factor of `affineSurjectiveTwoTermDetIso_baseChange_tmul`:
the scalar-extended dual factor, transported along the kernel equivalence `κB`,
agrees with the base change of the dual transport, and evaluates compatibly. -/
@[blueprint "HodgeAtoms.affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1"]
theorem affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R] [Nontrivial B]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) (hL : HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom) (hs₁ : Function.Surjective (f.f (-1)).hom)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁)
    (hLB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj L) l₀ l₁)
    [QuasiIso ((cochainComplexExtendScalars R B).map f)] :
    let M := LinearMap.ker (f.f (-1)).hom
    let hker := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
    letI : Module.Finite R M := hker.1
    letI : Module.Projective R M := hker.2.1
    let m := Classical.choose hker.2.2.2.2
    let hspec := Classical.choose_spec hker.2.2.2.2
    letI : Module.Finite R ↑(L.X (-1)) := hL.finite₁
    letI : Module.Projective R ↑(L.X (-1)) := hL.projective₁
    letI : Module.Invertible R (⋀[R]^m M) := exteriorPower.invertible_of_rankAtStalk_eq hspec.2.2
    letI : Module.Invertible R (⋀[R]^l₁ ↑(L.X (-1))) :=
      exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
    let w₁ := sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom
      Subtype.val_injective (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
    let cast₁ := LinearEquiv.ofEq (⋀[R]^(m + l₁) ↑(K.X (-1))) (⋀[R]^k₁ ↑(K.X (-1)))
      (congrArg (fun n => ⋀[R]^n ↑(K.X (-1))) hspec.2.1)
    let dualTransport := cast₁.dualMap ≪≫ₗ w₁.dualMap ≪≫ₗ
      (TensorProduct.dualDistribEquiv R (⋀[R]^m M) (⋀[R]^l₁ ↑(L.X (-1)))).symm
    let fB := (cochainComplexExtendScalars R B).map f
    let hs₀B : Function.Surjective (fB.f 0).hom :=
      cochainComplex_extendScalars_map_surjective f 0 hs₀
    let hs₁B : Function.Surjective (fB.f (-1)).hom :=
      cochainComplex_extendScalars_map_surjective f (-1) hs₁
    let hBK := affineSurjectiveTwoTermKernel hKB hLB fB hs₀B hs₁B
    letI : Module.Finite B (LinearMap.ker (fB.f (-1)).hom) := hBK.1
    letI : Module.Projective B (LinearMap.ker (fB.f (-1)).hom) := hBK.2.1
    letI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj L).X (-1)) := hLB.finite₁
    letI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj L).X (-1)) := hLB.projective₁
    let mB := Classical.choose hBK.2.2.2.2
    let hspecB := Classical.choose_spec hBK.2.2.2.2
    letI : Module.Invertible B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom)) :=
      exteriorPower.invertible_of_rankAtStalk_eq hspecB.2.2
    letI : Module.Invertible B (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1))) :=
      exteriorPower.invertible_of_rankAtStalk_eq hLB.rank₁
    let hmB : mB = m := by have h1 := hspec.1; have h2 := hspecB.1; omega
    let w1B := sesDetIso hspecB.2.2 hLB.rank₁ (LinearMap.ker (fB.f (-1)).hom).subtype
      (fB.f (-1)).hom Subtype.val_injective
      (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm) hs₁B
    let cast1B := LinearEquiv.ofEq (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) hspecB.2.1)
    let dualTransportB := cast1B.dualMap ≪≫ₗ w1B.dualMap ≪≫ₗ
      (TensorProduct.dualDistribEquiv B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
        (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1)))).symm
    letI : Module.Finite R ↑(K.X (-1)) := hK.finite₁
    letI : Module.Projective R ↑(K.X (-1)) := hK.projective₁
    let e1K := (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower k₁)
    let dualFactorK := TauCeti.Module.Dual.baseChangeEvaluationEquiv ≪≫ₗ Module.Dual.congr e1K
    let dualFactorK2 := TauCeti.Module.Dual.baseChangeEvaluationEquiv ≪≫ₗ
      Module.Dual.congr (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (m + l₁))
    let e1K' := (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower
        (m + l₁)) ≪≫ₗ
      (LinearEquiv.ofEq (⋀[B]^(m + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg₂ (· + ·) hmB.symm rfl)))
    ∀ (κB : (B ⊗[R] M) ≃ₗ[B] (LinearMap.ker (fB.f (-1)).hom))
      (hκB : ∀ t, ((κB t : LinearMap.ker (fB.f (-1)).hom) :
          ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm)
          ((LinearMap.ker (f.f (-1)).hom).subtype.baseChange B t))
      (x₀ : ⋀[R]^m M) (α : Module.Dual R (⋀[R]^m M)) (β : Module.Dual R (⋀[R]^l₁ ↑(L.X (-1)))),
      let αB0 : Module.Dual B (⋀[B]^m (B ⊗[R] M)) :=
        Module.Dual.congr (exteriorPower.baseChangeEquiv R M B m)
          (TauCeti.Module.Dual.baseChangeEvaluationEquiv (1 ⊗ₜ[R] α))
      let αB : Module.Dual B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom)) :=
        Module.Dual.congr
          ((κB.exteriorPower m) ≪≫ₗ
            (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
              (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
              (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))) αB0
      let βB0 : Module.Dual B (⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1)))) :=
        Module.Dual.congr (exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B l₁)
          (TauCeti.Module.Dual.baseChangeEvaluationEquiv (1 ⊗ₜ[R] β))
      let βB : Module.Dual B (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1))) :=
        Module.Dual.congr
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁) βB0
      let xB : ⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom) :=
        (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
          (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
          (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))
          (exteriorPower.map m κB (exteriorPower.baseChangeEquiv R M B m (1 ⊗ₜ[R] x₀)))
      dualFactorK (1 ⊗ₜ[R] (dualTransport.symm (α ⊗ₜ[R] β))) =
        dualTransportB.symm (αB ⊗ₜ[B] βB) ∧
        αB xB = algebraMap R B (α x₀) := by
  intro M hker m hspec w₁ cast₁ dualTransport fB hs₀B hs₁B hBK mB hspecB hmB w1B cast1B dualTransportB
    e1K dualFactorK dualFactorK2 e1K' κB hκB x₀ α β αB0 αB βB0 βB xB

  have hm : ∀ p, Module.rankAtStalk (R := R) M p = m := hspec.2.2
  have hmBrank : ∀ p, Module.rankAtStalk (R := B) (LinearMap.ker (fB.f (-1)).hom) p = mB :=
    hspecB.2.2
  haveI : Module.Finite R M := hker.1
  haveI : Module.Projective R M := hker.2.1
  haveI : Module.Finite B (LinearMap.ker (fB.f (-1)).hom) := hBK.1
  haveI : Module.Projective B (LinearMap.ker (fB.f (-1)).hom) := hBK.2.1
  haveI : Module.Finite R ↑(K.X 0) := hK.finite₀
  haveI : Module.Projective R ↑(K.X 0) := hK.projective₀
  haveI : Module.Finite R ↑(L.X 0) := hL.finite₀
  haveI : Module.Projective R ↑(L.X 0) := hL.projective₀
  haveI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj K).X 0) := hKB.finite₀
  haveI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj K).X 0) := hKB.projective₀
  haveI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj K).X (-1)) := hKB.finite₁
  haveI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj K).X (-1)) := hKB.projective₁
  haveI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj L).X 0) := hLB.finite₀
  haveI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj L).X 0) := hLB.projective₀
  haveI : Module.Finite R ↑(L.X (-1)) := hL.finite₁
  haveI : Module.Projective R ↑(L.X (-1)) := hL.projective₁
  haveI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj L).X (-1)) := hLB.finite₁
  haveI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj L).X (-1)) := hLB.projective₁
  haveI : Module.Invertible B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom)) :=
    exteriorPower.invertible_of_rankAtStalk_eq hmBrank
  haveI : Module.Invertible B (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1))) :=
    exteriorPower.invertible_of_rankAtStalk_eq hLB.rank₁
  have hw₁def : w₁ = HodgeAtoms.sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom
      Subtype.val_injective (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁ := rfl
  have hw1Bdef : w1B = HodgeAtoms.sesDetIso hspecB.2.2 hLB.rank₁
      (LinearMap.ker (fB.f (-1)).hom).subtype (fB.f (-1)).hom Subtype.val_injective
      (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm) hs₁B := rfl
  have hcast1Bdef : cast1B = LinearEquiv.ofEq
      (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        hspecB.2.1) := rfl
  have hcast₁def : cast₁ = LinearEquiv.ofEq (⋀[R]^(m + l₁) ↑(K.X (-1))) (⋀[R]^k₁ ↑(K.X (-1)))
      (congrArg (fun n => ⋀[R]^n ↑(K.X (-1))) hspec.2.1) := rfl
  have hdualTransportBdef : dualTransportB = cast1B.dualMap ≪≫ₗ w1B.dualMap ≪≫ₗ
      (TensorProduct.dualDistribEquiv B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
        (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1)))).symm := rfl
  have he1Kdef : e1K = (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower k₁) := rfl
  have he1K'def : e1K' = (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower
        (m + l₁)) ≪≫ₗ
      (LinearEquiv.ofEq (⋀[B]^(m + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        (congrArg (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg₂ (· + ·) hmB.symm rfl))) := rfl
  have hαBdef : αB = Module.Dual.congr
      ((κB.exteriorPower m) ≪≫ₗ
        (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
          (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
          (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))) αB0 := rfl
  have hβBdef : βB = Module.Dual.congr
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁) βB0 := rfl
  have hxBdef : xB = (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
      (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
      (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))
      (exteriorPower.map m κB (exteriorPower.baseChangeEquiv R M B m (1 ⊗ₜ[R] x₀))) := rfl
  have hmapTmul : ∀ (i : ℤ) (a : B) (x : ↑(K.X i)),
      (fB.f i).hom (a ⊗ₜ[R] x) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X i)).toLinearEquiv.symm)
          (a ⊗ₜ[R] ((f.f i).hom x)) := by
    intro i a x
    show ((ModuleCat.extendScalars (algebraMap R B)).map (f.f i)) (a ⊗ₜ[R] x) =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X i)).inv) (a ⊗ₜ[R] ((f.f i).hom x))
    erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
  have hdTmul : ∀ (a : B) (x : ↑(K.X (-1))),
      (((cochainComplexExtendScalars R B).obj K).d (-1) 0).hom (a ⊗ₜ[R] x) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm)
          (a ⊗ₜ[R] ((K.d (-1) 0).hom x)) := by
    intro a x
    show ((ModuleCat.extendScalars (algebraMap R B)).map (K.d (-1) 0)) (a ⊗ₜ[R] x) =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).inv)
        (a ⊗ₜ[R] ((K.d (-1) 0).hom x))
    erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
  have hhyps1 := sesDetBaseChange_hyps (B := B) M.subtype (f.f (-1)).hom Subtype.val_injective
    (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
  have haB : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] M) p = m := by
    intro p
    rw [Module.rankAtStalk_baseChange]
    exact hm _
  have hbB1 : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] ↑(L.X (-1))) p = l₁ := by
    intro p
    rw [Module.rankAtStalk_baseChange]
    exact hL.rank₁ _
  have hexp : ∀ {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
      (e : X ≃ₗ[B] Y) (n : ℕ) (y : ⋀[B]^n X),
      (e.exteriorPower n) y = exteriorPower.map n e.toLinearMap y := by
    intro X Y _ _ _ _ e n y
    exact LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap e n) y
  set θ : Module.Dual R ((⋀[R]^m M) ⊗[R] (⋀[R]^l₁ ↑(L.X (-1)))) :=
    (TensorProduct.dualDistribEquiv R (⋀[R]^m M) (⋀[R]^l₁ ↑(L.X (-1)))) (α ⊗ₜ[R] β) with hθdef
  have hcc : ∀ y : Module.Dual R (⋀[R]^(m + l₁) ↑(K.X (-1))),
      cast₁.dualMap (cast₁.symm.dualMap y) = y := by
    intro y
    calc cast₁.dualMap (cast₁.symm.dualMap y) = ((cast₁ ≪≫ₗ cast₁.symm).dualMap) y := by
          simp only [← LinearEquiv.dualMap_trans, LinearEquiv.trans_apply]
      _ = y := by simp
  have hθ : cast₁.dualMap (dualTransport.symm (α ⊗ₜ[R] β)) = w₁.dualMap.symm θ := by
    rw [hθdef]
    simp only [dualTransport, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, LinearEquiv.dualMap_symm]
    exact hcc _
  have hofEqT1 : ∀ {n n' n'' : ℕ} (h : n = n') (h' : n' = n'')
      (y : ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1))),
      (LinearEquiv.ofEq (⋀[B]^n' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (⋀[B]^n'' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) h'))
        ((LinearEquiv.ofEq (⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (⋀[B]^n' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) h)) y) =
        (LinearEquiv.ofEq (⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (⋀[B]^n'' ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
          (congrArg (fun k => ⋀[B]^k ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
            (h.trans h'))) y := by
    intro n n' n'' h h' y
    subst h
    subst h'
    rfl
  have hE1 := affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1a hK hL f hs₀ hs₁ hKB hLB
  have hB1 : cast1B.dualMap (dualFactorK (1 ⊗ₜ[R] (dualTransport.symm (α ⊗ₜ[R] β)))) =
      Module.Dual.congr e1K' (dualFactorK2 (1 ⊗ₜ[R] (cast₁.dualMap (dualTransport.symm (α ⊗ₜ[R] β))))) := by
    rw [← LinearEquiv.trans_apply]
    erw [hE1]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  have hB2a := affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1b (B := B) hK hL f hs₀ hs₁ α β
  have hcompat1' : (LinearMap.ker (fB.f (-1)).hom).subtype.comp κB.toLinearMap =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm.toLinearMap).comp
        (M.subtype.baseChange B) := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a m =>
        have h := hκB (a ⊗ₜ[R] m)
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype,
          LinearEquiv.coe_toLinearMap]
        exact h
    | add t₁ t₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂]
  have hcompat2' : (fB.f (-1)).hom.comp
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm.toLinearMap) =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm.toLinearMap).comp
        ((f.f (-1)).hom.baseChange B) := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
        erw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul, hmapTmul]
        rfl
    | add t₁ t₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂]
  have htrans : (TensorProduct.congr
        ((κB.exteriorPower m) ≪≫ₗ
          (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
            (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
            (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
        (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)) ≪≫ₗ
      w1B =
      (HodgeAtoms.sesDetIso haB hbB1 (M.subtype.baseChange B) ((f.f (-1)).hom.baseChange B)
        hhyps1.1 hhyps1.2.1 hhyps1.2.2) ≪≫ₗ e1K' := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul ξ ζ =>
        have hS := sesDetIso_congrMapCast (S := B) hmB.symm rfl haB hbB1 hmBrank hLB.rank₁
          (M.subtype.baseChange B) ((f.f (-1)).hom.baseChange B) hhyps1.1 hhyps1.2.1 hhyps1.2.2
          (LinearMap.ker (fB.f (-1)).hom).subtype (fB.f (-1)).hom Subtype.val_injective
          (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm) hs₁B
          κB ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm)
          ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm)
          hcompat1' hcompat2' ξ ζ
        simp only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply] at hS
        rw [hw1Bdef]
        simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul, hexp]
        rw [he1K'def, LinearEquiv.trans_apply]
        simp only [hexp]
        exact hS
    | add t₁ t₂ h₁ h₂ =>
        simp [map_add, h₁, h₂]
  have hdual1 : (TensorProduct.dualDistribEquiv B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
        (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1)))).symm
      (w1B.dualMap (Module.Dual.congr e1K' (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ))))) =
      αB ⊗ₜ[B] βB := by
    have hstep1 : w1B.dualMap (Module.Dual.congr e1K'
          (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ)))) =
        ((TensorProduct.congr
          ((κB.exteriorPower m) ≪≫ₗ
            (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
              (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
              (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).symm).dualMap
          ((HodgeAtoms.sesDetIso haB hbB1 (M.subtype.baseChange B) ((f.f (-1)).hom.baseChange B)
            hhyps1.1 hhyps1.2.1 hhyps1.2.2).dualMap
            (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ)))) := by
      have h1 : Module.Dual.congr e1K' = e1K'.symm.dualMap := rfl
      have h2 : w1B ≪≫ₗ e1K'.symm =
          (TensorProduct.congr
            ((κB.exteriorPower m) ≪≫ₗ
              (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).symm ≪≫ₗ
            (HodgeAtoms.sesDetIso haB hbB1 (M.subtype.baseChange B) ((f.f (-1)).hom.baseChange B)
              hhyps1.1 hhyps1.2.1 hhyps1.2.2) := by
        calc w1B ≪≫ₗ e1K'.symm
            = (TensorProduct.congr
                ((κB.exteriorPower m) ≪≫ₗ
                  (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                    (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                    (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
                (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).symm ≪≫ₗ
              ((TensorProduct.congr
                ((κB.exteriorPower m) ≪≫ₗ
                  (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                    (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                    (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
                (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)) ≪≫ₗ
                w1B) ≪≫ₗ e1K'.symm := by
              ext t
              simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
          _ = (TensorProduct.congr
                ((κB.exteriorPower m) ≪≫ₗ
                  (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                    (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                    (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
                (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).symm ≪≫ₗ
              ((HodgeAtoms.sesDetIso haB hbB1 (M.subtype.baseChange B) ((f.f (-1)).hom.baseChange B)
                hhyps1.1 hhyps1.2.1 hhyps1.2.2) ≪≫ₗ e1K') ≪≫ₗ e1K'.symm := by
              rw [htrans]
          _ = (TensorProduct.congr
                ((κB.exteriorPower m) ≪≫ₗ
                  (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                    (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                    (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
                (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).symm ≪≫ₗ
              (HodgeAtoms.sesDetIso haB hbB1 (M.subtype.baseChange B) ((f.f (-1)).hom.baseChange B)
                hhyps1.1 hhyps1.2.1 hhyps1.2.2) := by
              ext t
              simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
                LinearEquiv.symm_apply_apply]
      calc w1B.dualMap (Module.Dual.congr e1K' (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ))))
          = ((w1B ≪≫ₗ e1K'.symm).dualMap) (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ))) := by
            rw [h1, ← LinearEquiv.dualMap_trans]
            rfl
        _ = ((TensorProduct.congr
              ((κB.exteriorPower m) ≪≫ₗ
                (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                  (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                  (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
              (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).symm ≪≫ₗ
              (HodgeAtoms.sesDetIso haB hbB1 (M.subtype.baseChange B) ((f.f (-1)).hom.baseChange B)
                hhyps1.1 hhyps1.2.1 hhyps1.2.2)).dualMap
              (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ))) := by
            rw [h2]
        _ = ((TensorProduct.congr
              ((κB.exteriorPower m) ≪≫ₗ
                (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                  (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                  (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
              (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).symm).dualMap
              ((HodgeAtoms.sesDetIso haB hbB1 (M.subtype.baseChange B) ((f.f (-1)).hom.baseChange B)
                hhyps1.1 hhyps1.2.1 hhyps1.2.2).dualMap
                (dualFactorK2 (1 ⊗ₜ[R] (w₁.dualMap.symm θ)))) := by
            rw [← LinearEquiv.dualMap_trans]
            rfl
    rw [hstep1]
    erw [hB2a]
    have hdist : (TensorProduct.congr
          ((κB.exteriorPower m) ≪≫ₗ
            (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
              (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
              (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))).dualMap
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁).dualMap) ≪≫ₗ
          (TensorProduct.dualDistribEquiv B (⋀[B]^m (B ⊗[R] M))
            (⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1))))) =
        (TensorProduct.dualDistribEquiv B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
          (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1)))) ≪≫ₗ
          (TensorProduct.congr
            ((κB.exteriorPower m) ≪≫ₗ
              (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).dualMap :=
      dualDistribEquiv_congr_dualMap _ _
    have hdual_cancel : ∀ {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y]
        [Module B Y] (e : X ≃ₗ[B] Y) (φ : Module.Dual B X), e.dualMap (e.symm.dualMap φ) = φ := by
      intro X Y _ _ _ _ e φ
      calc e.dualMap (e.symm.dualMap φ) = ((e ≪≫ₗ e.symm).dualMap) φ := by
            simp only [← LinearEquiv.dualMap_trans, LinearEquiv.trans_apply]
        _ = φ := by simp
    have hα : (((κB.exteriorPower m) ≪≫ₗ
          (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
            (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
            (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))).dualMap) αB = αB0 := by
      rw [hαBdef]
      exact hdual_cancel _ αB0
    have hβ : ((((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁).dualMap) βB = βB0 := by
      rw [hβBdef]
      exact hdual_cancel _ βB0
    have hmid : ((TensorProduct.congr
          ((κB.exteriorPower m) ≪≫ₗ
            (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
              (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
              (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).symm).dualMap
          ((TensorProduct.dualDistribEquiv B (⋀[B]^m (B ⊗[R] M))
            (⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1))))) (αB0 ⊗ₜ[B] βB0)) =
        (TensorProduct.dualDistribEquiv B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
          (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1)))) (αB ⊗ₜ[B] βB) := by
      have h1 : ((TensorProduct.congr
            ((κB.exteriorPower m) ≪≫ₗ
              (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).dualMap)
          ((TensorProduct.dualDistribEquiv B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
            (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1)))) (αB ⊗ₜ[B] βB)) =
          (TensorProduct.dualDistribEquiv B (⋀[B]^m (B ⊗[R] M))
            (⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1))))) (αB0 ⊗ₜ[B] βB0) := by
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul ξ ζ =>
            simp only [LinearEquiv.dualMap_apply, TensorProduct.congr_tmul,
              TensorProduct.dualDistribEquiv_tmul_tmul]
            congr 1
            · have hζ := LinearMap.congr_fun hβ ζ
              simpa only [LinearEquiv.dualMap_apply] using hζ
            · have hξ := LinearMap.congr_fun hα ξ
              simpa only [LinearEquiv.dualMap_apply] using hξ
        | add t₁ t₂ h₁ h₂ =>
            rw [map_add, map_add, h₁, h₂]
      have h2 : ((TensorProduct.congr
            ((κB.exteriorPower m) ≪≫ₗ
              (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).symm).dualMap =
          ((TensorProduct.congr
            ((κB.exteriorPower m) ≪≫ₗ
              (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
                (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
                (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁)).dualMap).symm :=
        LinearEquiv.dualMap_symm
      rw [h2, ← h1]
      exact LinearEquiv.symm_apply_apply _ _
    rw [hmid]
    simp
  have hB2 : dualTransportB (dualFactorK (1 ⊗ₜ[R] (dualTransport.symm (α ⊗ₜ[R] β)))) =
      αB ⊗ₜ[B] βB := by
    rw [hdualTransportBdef, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hB1, hθ]
    exact hdual1
  have hC : αB xB = algebraMap R B (α x₀) := by
    have hxBeq : xB = ((κB.exteriorPower m) ≪≫ₗ
        (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
          (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
          (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm)))
        (exteriorPower.baseChangeEquiv R M B m (1 ⊗ₜ[R] x₀)) := by
      rw [hxBdef, LinearEquiv.trans_apply, hexp]
    rw [hxBeq, hαBdef]
    simp only [Module.Dual.congr_apply_apply, LinearEquiv.symm_apply_apply, αB0,
      TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
      TauCeti.Module.Dual.baseChangeEvaluation_tmul, mul_one, one_mul]
  refine ⟨?_, hC⟩
  rw [← hB2]
  simp

/-- On SES pure tensors, the affine surjective two-term determinant isomorphism
commutes with scalar extension under the canonical determinant-space base-change
identifications. -/
@[blueprint "HodgeAtoms.affineSurjectiveTwoTermDetIso_baseChange_tmul"]
theorem affineSurjectiveTwoTermDetIso_baseChange_tmul
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Nontrivial R] [Nontrivial B]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom)
    (hs₁ : Function.Surjective (f.f (-1)).hom)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁)
    (hLB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj L) l₀ l₁)
    [QuasiIso ((cochainComplexExtendScalars R B).map f)] :
    letI := hK.finite₀
    letI := hK.projective₀
    letI := hK.finite₁
    letI := hK.projective₁
    letI := hL.finite₀
    letI := hL.projective₀
    letI := hL.finite₁
    letI := hL.projective₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hK.rank₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
    let M := LinearMap.ker (f.f (-1)).hom
    let hker := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
    letI : Module.Finite R M := hker.1
    letI : Module.Projective R M := hker.2.1
    let m := Classical.choose hker.2.2.2.2
    let hspec := Classical.choose_spec hker.2.2.2.2
    let w₀ := sesDetIso hspec.2.2 hL.rank₀
      ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom hker.2.2.1 hker.2.2.2.1 hs₀
    let w₁ := sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom
      Subtype.val_injective (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
    let cast₀ : (⋀[R]^k₀ ↑(K.X 0)) ≃ₗ[R] (⋀[R]^(m + l₀) ↑(K.X 0)) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[R]^n ↑(K.X 0))) hspec.1.symm)
    let cast₁ : (⋀[R]^(m + l₁) ↑(K.X (-1))) ≃ₗ[R] (⋀[R]^k₁ ↑(K.X (-1))) :=
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[R]^n ↑(K.X (-1)))) hspec.2.1)
    letI := exteriorPower.invertible_of_rankAtStalk_eq hspec.2.2
    let dualTransport :=
      cast₁.dualMap ≪≫ₗ w₁.dualMap ≪≫ₗ
        (TensorProduct.dualDistribEquiv R (⋀[R]^m M) (⋀[R]^l₁ ↑(L.X (-1)))).symm
    let fB := (cochainComplexExtendScalars R B).map f
    let hs₀B : Function.Surjective (fB.f 0).hom :=
      cochainComplex_extendScalars_map_surjective f 0 hs₀
    let hs₁B : Function.Surjective (fB.f (-1)).hom :=
      cochainComplex_extendScalars_map_surjective f (-1) hs₁
    let eB := affineSurjectiveTwoTermDetIso hKB hLB fB hs₀B hs₁B
    let φK := affineTwoTermDetSpaceBaseChange hK hKB
    let φL := affineTwoTermDetSpaceBaseChange hL hLB
    ∀ (x₀ : ⋀[R]^m M) (z₀ : ⋀[R]^l₀ ↑(L.X 0))
      (α : Dual R (⋀[R]^m M)) (β : Dual R (⋀[R]^l₁ ↑(L.X (-1)))),
      eB (φK ((1 : B) ⊗ₜ
          (cast₀.symm (w₀ (x₀ ⊗ₜ z₀)) ⊗ₜ dualTransport.symm (α ⊗ₜ β)))) =
        φL ((1 : B) ⊗ₜ ((α x₀) • (z₀ ⊗ₜ β))) := by
  -- Route: sesDetIso_scalar_extension on each SES factor, Dual.baseChangeEvaluationEquiv
  -- on the dual factor, then B-side affineSurjectiveTwoTermDetIso_tmul.
  intro M hker m hspec w₀ w₁ cast₀ cast₁ dualTransport fB hs₀B hs₁B eB φK φL x₀ z₀ α β
  have hk₀ : m + l₀ = k₀ := hspec.1
  have hk₁ : m + l₁ = k₁ := hspec.2.1
  have hm : ∀ p, Module.rankAtStalk (R := R) M p = m := hspec.2.2
  haveI : Module.Finite R M := hker.1
  haveI : Module.Projective R M := hker.2.1
  haveI : Module.Finite R ↑(K.X 0) := hK.finite₀
  haveI : Module.Projective R ↑(K.X 0) := hK.projective₀
  haveI : Module.Finite R ↑(K.X (-1)) := hK.finite₁
  haveI : Module.Projective R ↑(K.X (-1)) := hK.projective₁
  haveI : Module.Finite R ↑(L.X 0) := hL.finite₀
  haveI : Module.Projective R ↑(L.X 0) := hL.projective₀
  haveI : Module.Finite R ↑(L.X (-1)) := hL.finite₁
  haveI : Module.Projective R ↑(L.X (-1)) := hL.projective₁
  haveI : Module.Invertible R (⋀[R]^m M) := exteriorPower.invertible_of_rankAtStalk_eq hm
  haveI : Module.Invertible R (⋀[R]^l₁ ↑(L.X (-1))) :=
    exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
  have hw₀def : w₀ = HodgeAtoms.sesDetIso hspec.2.2 hL.rank₀
      ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom hker.2.2.1 hker.2.2.2.1 hs₀ := rfl
  have hw₁def : w₁ = HodgeAtoms.sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom
      Subtype.val_injective (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁ := rfl
  have hBK := affineSurjectiveTwoTermKernel hKB hLB fB hs₀B hs₁B
  set mB := Classical.choose hBK.2.2.2.2 with hmBdef
  have hspecB := Classical.choose_spec hBK.2.2.2.2
  have hk0B : mB + l₀ = k₀ := hspecB.1
  have hk1B : mB + l₁ = k₁ := hspecB.2.1
  have hmBrank : ∀ p, Module.rankAtStalk (R := B) (LinearMap.ker (fB.f (-1)).hom) p = mB :=
    hspecB.2.2
  have hmB : mB = m := by omega
  let κ := Stacks.TwoTermComplex.kernelBaseChangeEquiv B (f.f (-1)).hom hs₁
  have hκ : ∀ t, ((κ t : LinearMap.ker ((f.f (-1)).hom.baseChange B)) : B ⊗[R] ↑(K.X (-1))) =
      (LinearMap.ker (f.f (-1)).hom).subtype.baseChange B t :=
    Stacks.TwoTermComplex.coe_kernelBaseChangeEquiv B (f.f (-1)).hom hs₁
  have hmapTmul : ∀ (i : ℤ) (a : B) (x : ↑(K.X i)),
      (fB.f i).hom (a ⊗ₜ[R] x) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X i)).toLinearEquiv.symm)
          (a ⊗ₜ[R] ((f.f i).hom x)) := by
    intro i a x
    show ((ModuleCat.extendScalars (algebraMap R B)).map (f.f i)) (a ⊗ₜ[R] x) =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X i)).inv) (a ⊗ₜ[R] ((f.f i).hom x))
    erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
  have hdTmul : ∀ (a : B) (x : ↑(K.X (-1))),
      (((cochainComplexExtendScalars R B).obj K).d (-1) 0).hom (a ⊗ₜ[R] x) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm)
          (a ⊗ₜ[R] ((K.d (-1) 0).hom x)) := by
    intro a x
    show ((ModuleCat.extendScalars (algebraMap R B)).map (K.d (-1) 0)) (a ⊗ₜ[R] x) =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).inv)
        (a ⊗ₜ[R] ((K.d (-1) 0).hom x))
    erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
  have hkerCongr1 : ∀ t : B ⊗[R] ↑(K.X (-1)),
      (fB.f (-1)).hom
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm) t) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm)
          (((f.f (-1)).hom.baseChange B) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
        have h1 : ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm)
            (a ⊗ₜ[R] x) = a ⊗ₜ[R, algebraMap R B] x := by
          show ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).inv) (a ⊗ₜ[R] x) =
            a ⊗ₜ[R, algebraMap R B] x
          exact ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ _ _
        rw [h1]
        erw [hmapTmul]
        rw [LinearMap.baseChange_tmul]
    | add t₁ t₂ h₁ h₂ =>
        simp [map_add, h₁, h₂]
  have hkerCongr2 : ∀ t : ↑(((cochainComplexExtendScalars R B).obj K).X (-1)),
      ((f.f (-1)).hom.baseChange B)
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv) t) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv)
          ((fB.f (-1)).hom t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
        erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul, LinearMap.baseChange_tmul, hmapTmul]
        simp
    | add t₁ t₂ h₁ h₂ =>
        have e1 : ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv)
            (t₁ + t₂) =
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv) t₁ +
              ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv) t₂ :=
          map_add _ _ _
        have e2 : (fB.f (-1)).hom (t₁ + t₂) = (fB.f (-1)).hom t₁ + (fB.f (-1)).hom t₂ :=
          map_add _ _ _
        have e3 : ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv)
            ((fB.f (-1)).hom t₁ + (fB.f (-1)).hom t₂) =
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv)
              ((fB.f (-1)).hom t₁) +
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv)
              ((fB.f (-1)).hom t₂) :=
          map_add _ _ _
        have e4 : ((f.f (-1)).hom.baseChange B)
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv) t₁ +
              ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv) t₂) =
            ((f.f (-1)).hom.baseChange B)
                (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv) t₁) +
              ((f.f (-1)).hom.baseChange B)
                (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv) t₂) :=
          map_add _ _ _
        rw [e1, e4, e2, e3, h₁, h₂]
  let kerCongr : (LinearMap.ker ((f.f (-1)).hom.baseChange B)) ≃ₗ[B]
      (LinearMap.ker (fB.f (-1)).hom) :=
    LinearEquiv.ofLinearMap
      (LinearMap.codRestrict _
        (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).toLinearMap.comp
          (LinearMap.ker ((f.f (-1)).hom.baseChange B)).subtype) (by
        intro y
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
        show (fB.f (-1)).hom
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm)
              (y : B ⊗[R] ↑(K.X (-1)))) = 0
        rw [hkerCongr1]
        have hy : ((f.f (-1)).hom.baseChange B) (y : B ⊗[R] ↑(K.X (-1))) = 0 :=
          LinearMap.mem_ker.mp y.2
        simp [hy]))
      (LinearMap.codRestrict _
        (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv).toLinearMap.comp
          (LinearMap.ker (fB.f (-1)).hom).subtype) (by
        intro y
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
        show ((f.f (-1)).hom.baseChange B)
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv)
              (y : ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))) = 0
        rw [hkerCongr2]
        have hy : (fB.f (-1)).hom (y : ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) = 0 :=
          LinearMap.mem_ker.mp y.2
        simp [hy]))
      (by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        show ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm)
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv)
              (y : ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))) =
          (y : ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
        simp)
      (by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        show ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv)
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm)
              (y : B ⊗[R] ↑(K.X (-1)))) =
          (y : B ⊗[R] ↑(K.X (-1)))
        simp)
  let κB : (B ⊗[R] M) ≃ₗ[B] (LinearMap.ker (fB.f (-1)).hom) := κ ≪≫ₗ kerCongr
  have hκB : ∀ t, ((κB t : LinearMap.ker (fB.f (-1)).hom) :
      ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm)
        ((LinearMap.ker (f.f (-1)).hom).subtype.baseChange B t) := by
    intro t
    simp [κB, kerCongr, hκ t]
  have hφK : ∀ (u : ⋀[R]^k₀ ↑(K.X 0)) (v : Module.Dual R (⋀[R]^k₁ ↑(K.X (-1)))),
      φK (1 ⊗ₜ[R] (u ⊗ₜ[R] v)) =
        (((exteriorPower.baseChangeEquiv R ↑(K.X 0) B k₀).trans
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm).exteriorPower
              k₀)) (1 ⊗ₜ[R] u)) ⊗ₜ[B]
        ((Module.Dual.congr
            ((exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans
              (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower
                k₁)))
          (TauCeti.Module.Dual.baseChangeEvaluationEquiv (1 ⊗ₜ[R] v))) := by
    intro u v
    simp [φK, affineTwoTermDetSpaceBaseChange, TensorProduct.congr_tmul]
  have hφL : ∀ (u : ⋀[R]^l₀ ↑(L.X 0)) (v : Module.Dual R (⋀[R]^l₁ ↑(L.X (-1)))),
      φL (1 ⊗ₜ[R] (u ⊗ₜ[R] v)) =
        (((exteriorPower.baseChangeEquiv R ↑(L.X 0) B l₀).trans
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X 0)).toLinearEquiv.symm).exteriorPower
              l₀)) (1 ⊗ₜ[R] u)) ⊗ₜ[B]
        ((Module.Dual.congr
            ((exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B l₁).trans
              (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower
                l₁)))
          (TauCeti.Module.Dual.baseChangeEvaluationEquiv (1 ⊗ₜ[R] v))) := by
    intro u v
    simp [φL, affineTwoTermDetSpaceBaseChange, TensorProduct.congr_tmul]
  haveI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj K).X 0) := hKB.finite₀
  haveI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj K).X 0) := hKB.projective₀
  haveI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj K).X (-1)) := hKB.finite₁
  haveI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj K).X (-1)) := hKB.projective₁
  haveI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj L).X 0) := hLB.finite₀
  haveI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj L).X 0) := hLB.projective₀
  haveI : Module.Finite B ↑(((cochainComplexExtendScalars R B).obj L).X (-1)) := hLB.finite₁
  haveI : Module.Projective B ↑(((cochainComplexExtendScalars R B).obj L).X (-1)) := hLB.projective₁
  haveI : Module.Finite B (LinearMap.ker (fB.f (-1)).hom) := hBK.1
  haveI : Module.Projective B (LinearMap.ker (fB.f (-1)).hom) := hBK.2.1
  haveI : Module.Invertible B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom)) :=
    exteriorPower.invertible_of_rankAtStalk_eq hmBrank
  haveI : Module.Invertible B (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1))) :=
    exteriorPower.invertible_of_rankAtStalk_eq hLB.rank₁
  set w0B : (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom)) ⊗[B]
        (⋀[B]^l₀ ↑(((cochainComplexExtendScalars R B).obj L).X 0)) ≃ₗ[B]
      ⋀[B]^(mB + l₀) ↑(((cochainComplexExtendScalars R B).obj K).X 0) :=
    HodgeAtoms.sesDetIso hspecB.2.2 hLB.rank₀
      ((((cochainComplexExtendScalars R B).obj K).d (-1) 0).hom.comp
        (LinearMap.ker (fB.f (-1)).hom).subtype)
      (fB.f 0).hom hBK.2.2.1 hBK.2.2.2.1 hs₀B with hw0Bdef
  set w1B : (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom)) ⊗[B]
        (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1))) ≃ₗ[B]
      ⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1)) :=
    HodgeAtoms.sesDetIso hspecB.2.2 hLB.rank₁
      (LinearMap.ker (fB.f (-1)).hom).subtype
      (fB.f (-1)).hom Subtype.val_injective
      (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm) hs₁B with hw1Bdef
  set cast0B : (⋀[B]^k₀ ↑(((cochainComplexExtendScalars R B).obj K).X 0)) ≃ₗ[B]
      (⋀[B]^(mB + l₀) ↑(((cochainComplexExtendScalars R B).obj K).X 0)) :=
    LinearEquiv.ofEq _ _ (congrArg
      (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X 0)) hspecB.1.symm) with hcast0Bdef
  set cast1B : (⋀[B]^(mB + l₁) ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) ≃ₗ[B]
      (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) :=
    LinearEquiv.ofEq _ _ (congrArg
      (fun n => ⋀[B]^n ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) hspecB.2.1) with hcast1Bdef
  set dualTransportB : Module.Dual B (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))
      ≃ₗ[B] (Module.Dual B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))) ⊗[B]
        (Module.Dual B (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1)))) :=
    cast1B.dualMap ≪≫ₗ w1B.dualMap ≪≫ₗ
      (TensorProduct.dualDistribEquiv B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
        (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1)))).symm with hdualTransportBdef
  set e0K : (B ⊗[R] (⋀[R]^k₀ ↑(K.X 0))) ≃ₗ[B]
      (⋀[B]^k₀ ↑(((cochainComplexExtendScalars R B).obj K).X 0)) :=
    (exteriorPower.baseChangeEquiv R ↑(K.X 0) B k₀).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm).exteriorPower k₀)
    with he0Kdef
  set e1K : (B ⊗[R] (⋀[R]^k₁ ↑(K.X (-1)))) ≃ₗ[B]
      (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1))) :=
    (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm).exteriorPower k₁)
    with he1Kdef
  set dualFactorK : (B ⊗[R] (Module.Dual R (⋀[R]^k₁ ↑(K.X (-1))))) ≃ₗ[B]
      (Module.Dual B (⋀[B]^k₁ ↑(((cochainComplexExtendScalars R B).obj K).X (-1)))) :=
    TauCeti.Module.Dual.baseChangeEvaluationEquiv ≪≫ₗ Module.Dual.congr e1K with hdualFactorKdef
  set xB : ⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom) :=
    (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
      (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
      (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))
      (exteriorPower.map m κB (exteriorPower.baseChangeEquiv R M B m (1 ⊗ₜ[R] x₀))) with hxBdef
  set zB : ⋀[B]^l₀ ↑(((cochainComplexExtendScalars R B).obj L).X 0) :=
    ((exteriorPower.baseChangeEquiv R ↑(L.X 0) B l₀).trans
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X 0)).toLinearEquiv.symm).exteriorPower l₀))
      (1 ⊗ₜ[R] z₀) with hzBdef
  set αB0 : Module.Dual B (⋀[B]^m (B ⊗[R] M)) :=
    Module.Dual.congr (exteriorPower.baseChangeEquiv R M B m)
      (TauCeti.Module.Dual.baseChangeEvaluationEquiv (1 ⊗ₜ[R] α)) with hαB0def
  set αB : Module.Dual B (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom)) :=
    Module.Dual.congr
      ((κB.exteriorPower m) ≪≫ₗ
        (LinearEquiv.ofEq (⋀[B]^m (LinearMap.ker (fB.f (-1)).hom))
          (⋀[B]^mB (LinearMap.ker (fB.f (-1)).hom))
          (congrArg (fun n => ⋀[B]^n (LinearMap.ker (fB.f (-1)).hom)) hmB.symm))) αB0 with hαBdef
  set βB0 : Module.Dual B (⋀[B]^l₁ (B ⊗[R] ↑(L.X (-1)))) :=
    Module.Dual.congr (exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B l₁)
      (TauCeti.Module.Dual.baseChangeEvaluationEquiv (1 ⊗ₜ[R] β)) with hβB0def
  set βB : Module.Dual B (⋀[B]^l₁ ↑(((cochainComplexExtendScalars R B).obj L).X (-1))) :=
    Module.Dual.congr
      (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1))).toLinearEquiv.symm).exteriorPower l₁) βB0 with hβBdef
  have hhyps0 := sesDetBaseChange_hyps (B := B) ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom
    hker.2.2.1 hker.2.2.2.1 hs₀
  have hhyps1 := sesDetBaseChange_hyps (B := B) M.subtype (f.f (-1)).hom Subtype.val_injective
    (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
  have haB : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] M) p = m := by
    intro p
    rw [Module.rankAtStalk_baseChange]
    exact hm _
  have hbB0 : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] ↑(L.X 0)) p = l₀ := by
    intro p
    rw [Module.rankAtStalk_baseChange]
    exact hL.rank₀ _
  have hbB1 : ∀ p, Module.rankAtStalk (R := B) (B ⊗[R] ↑(L.X (-1))) p = l₁ := by
    intro p
    rw [Module.rankAtStalk_baseChange]
    exact hL.rank₁ _
  have hexp : ∀ {X Y : Type u} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
      (e : X ≃ₗ[B] Y) (n : ℕ) (y : ⋀[B]^n X),
      (e.exteriorPower n) y = exteriorPower.map n e.toLinearMap y := by
    intro X Y _ _ _ _ e n y
    exact LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap e n) y
  have hA : cast0B (e0K (1 ⊗ₜ[R] (cast₀.symm (w₀ (x₀ ⊗ₜ[R] z₀))))) = w0B (xB ⊗ₜ[B] zB) :=
    affineSurjectiveTwoTermDetIso_baseChange_tmul_deg0 hK hL f hs₀ hs₁ hKB hLB κB hκB x₀ z₀
  have hB := affineSurjectiveTwoTermDetIso_baseChange_tmul_deg1 hK hL f hs₀ hs₁ hKB hLB
    κB hκB x₀ α β
  obtain ⟨hB1, hB2⟩ := hB
  have hA' : e0K (1 ⊗ₜ[R] (cast₀.symm (w₀ (x₀ ⊗ₜ[R] z₀)))) =
      cast0B.symm (w0B (xB ⊗ₜ[B] zB)) :=
    ((LinearEquiv.symm_apply_eq cast0B).mpr hA.symm).symm
  have hφLHS : φL (1 ⊗ₜ[R] ((α x₀) • (z₀ ⊗ₜ[R] β))) =
      algebraMap R B (α x₀) • (zB ⊗ₜ[B] βB) := by
    have hw : ((α x₀) • (z₀ ⊗ₜ[R] β)) = ((α x₀) • z₀) ⊗ₜ[R] β := by
      rw [TensorProduct.smul_tmul']
    rw [hw, hφL]
    have h1 : ((1 : B) ⊗ₜ[R] ((α x₀) • z₀)) =
        algebraMap R B (α x₀) • ((1 : B) ⊗ₜ[R] z₀) := by
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      simp [Algebra.smul_def]
    have hz : (((exteriorPower.baseChangeEquiv R ↑(L.X 0) B l₀).trans
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X 0)).toLinearEquiv.symm).exteriorPower
            l₀)) (1 ⊗ₜ[R] ((α x₀) • z₀))) = algebraMap R B (α x₀) • zB := by
      rw [h1, map_smul, hzBdef]
    rw [hz]
    show (algebraMap R B (α x₀) • zB) ⊗ₜ[B] βB = algebraMap R B (α x₀) • (zB ⊗ₜ[B] βB)
    rw [TensorProduct.smul_tmul']
  calc eB (φK (1 ⊗ₜ[R] (cast₀.symm (w₀ (x₀ ⊗ₜ[R] z₀)) ⊗ₜ dualTransport.symm (α ⊗ₜ β))))
      = eB ((cast0B.symm (w0B (xB ⊗ₜ[B] zB))) ⊗ₜ[B]
          dualTransportB.symm (αB ⊗ₜ[B] βB)) := by
        rw [hφK, hA']
        congr 1
        congr 1
    _ = (αB xB) • (zB ⊗ₜ[B] βB) :=
        affineSurjectiveTwoTermDetIso_tmul hKB hLB fB hs₀B hs₁B xB zB αB βB
    _ = algebraMap R B (α x₀) • (zB ⊗ₜ[B] βB) :=
        congrArg (· • (zB ⊗ₜ[B] βB)) hB2
    _ = φL (1 ⊗ₜ[R] ((α x₀) • (z₀ ⊗ₜ[R] β))) := hφLHS.symm

/-- The affine surjective two-term determinant isomorphism commutes with scalar
extension under the canonical determinant-space base-change identifications.
Proved from `sesDetIso_scalar_extension` and
`affineSurjectiveTwoTermDetIso_baseChange_tmul`. -/
@[blueprint "HodgeAtoms.affineSurjectiveTwoTermDetIso_baseChange"]
theorem affineSurjectiveTwoTermDetIso_baseChange
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Nontrivial R] [Nontrivial B]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ l₀ l₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁)
    (hL : HasTwoTermProjectiveRanks L l₀ l₁)
    (f : K ⟶ L) [QuasiIso f]
    (hs₀ : Function.Surjective (f.f 0).hom)
    (hs₁ : Function.Surjective (f.f (-1)).hom)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁)
    (hLB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj L) l₀ l₁)
    [QuasiIso ((cochainComplexExtendScalars R B).map f)] :
    letI := hK.finite₀
    letI := hK.projective₀
    letI := hK.finite₁
    letI := hK.projective₁
    letI := hL.finite₀
    letI := hL.projective₀
    letI := hL.finite₁
    letI := hL.projective₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hK.rank₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
    let fB := (cochainComplexExtendScalars R B).map f
    let hs₀B : Function.Surjective (fB.f 0).hom :=
      cochainComplex_extendScalars_map_surjective f 0 hs₀
    let hs₁B : Function.Surjective (fB.f (-1)).hom :=
      cochainComplex_extendScalars_map_surjective f (-1) hs₁
    affineTwoTermDetSpaceBaseChange hK hKB ≪≫ₗ
        affineSurjectiveTwoTermDetIso hKB hLB fB hs₀B hs₁B ≪≫ₗ
        (affineTwoTermDetSpaceBaseChange hL hLB).symm =
      (affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁).baseChange R B := by
  classical
  let e := affineSurjectiveTwoTermDetIso hK hL f hs₀ hs₁
  let fB := (cochainComplexExtendScalars R B).map f
  let hs₀B : Function.Surjective (fB.f 0).hom :=
    cochainComplex_extendScalars_map_surjective f 0 hs₀
  let hs₁B : Function.Surjective (fB.f (-1)).hom :=
    cochainComplex_extendScalars_map_surjective f (-1) hs₁
  let eB := affineSurjectiveTwoTermDetIso hKB hLB fB hs₀B hs₁B
  let φK := affineTwoTermDetSpaceBaseChange hK hKB
  let φL := affineTwoTermDetSpaceBaseChange hL hLB
  refine LinearEquiv.toLinearMap_injective ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b ξ ↦ ?_
  rw [show b ⊗ₜ[R] ξ = b • ((1 : B) ⊗ₜ[R] ξ) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, map_smul]
  refine congrArg (b • ·) ?_
  change (φK ≪≫ₗ eB ≪≫ₗ φL.symm) ((1 : B) ⊗ₜ ξ) =
    (e.baseChange R B) ((1 : B) ⊗ₜ ξ)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul (e := e) (a := (1 : B)) (m := ξ),
    LinearEquiv.symm_apply_eq]
  let M := LinearMap.ker (f.f (-1)).hom
  have hker := affineSurjectiveTwoTermKernel hK hL f hs₀ hs₁
  let : Module.Finite R M := hker.1
  let : Module.Projective R M := hker.2.1
  let m := Classical.choose hker.2.2.2.2
  let hspec := Classical.choose_spec hker.2.2.2.2
  let : Module.Finite R ↑(L.X 0) := hL.finite₀
  let : Module.Projective R ↑(L.X 0) := hL.projective₀
  let : Module.Finite R ↑(L.X (-1)) := hL.finite₁
  let : Module.Projective R ↑(L.X (-1)) := hL.projective₁
  let w₀ := sesDetIso hspec.2.2 hL.rank₀
    ((K.d (-1) 0).hom.comp M.subtype) (f.f 0).hom hker.2.2.1 hker.2.2.2.1 hs₀
  let w₁ := sesDetIso hspec.2.2 hL.rank₁ M.subtype (f.f (-1)).hom
    Subtype.val_injective (LinearMap.exact_iff.mpr (Submodule.range_subtype M).symm) hs₁
  let cast₀ : (⋀[R]^k₀ ↑(K.X 0)) ≃ₗ[R] (⋀[R]^(m + l₀) ↑(K.X 0)) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[R]^n ↑(K.X 0))) hspec.1.symm)
  let cast₁ : (⋀[R]^(m + l₁) ↑(K.X (-1))) ≃ₗ[R] (⋀[R]^k₁ ↑(K.X (-1))) :=
    LinearEquiv.ofEq _ _ (congrArg (fun n ↦ (⋀[R]^n ↑(K.X (-1)))) hspec.2.1)
  let : Module.Invertible R (⋀[R]^m M) :=
    exteriorPower.invertible_of_rankAtStalk_eq hspec.2.2
  let : Module.Invertible R (⋀[R]^l₁ ↑(L.X (-1))) :=
    exteriorPower.invertible_of_rankAtStalk_eq hL.rank₁
  let dualTransport :=
    cast₁.dualMap ≪≫ₗ w₁.dualMap ≪≫ₗ
      (TensorProduct.dualDistribEquiv R (⋀[R]^m M) (⋀[R]^l₁ ↑(L.X (-1)))).symm
  let sesCoord :
      ((⋀[R]^m M) ⊗[R] (⋀[R]^l₀ ↑(L.X 0))) ⊗[R]
        (Dual R (⋀[R]^m M) ⊗[R] Dual R (⋀[R]^l₁ ↑(L.X (-1)))) ≃ₗ[R]
      (⋀[R]^k₀ ↑(K.X 0)) ⊗[R] Dual R (⋀[R]^k₁ ↑(K.X (-1))) :=
    TensorProduct.congr (w₀ ≪≫ₗ cast₀.symm) dualTransport.symm
  have htmul := affineSurjectiveTwoTermDetIso_baseChange_tmul
    hK hL f hs₀ hs₁ hKB hLB
  have hpure := affineSurjectiveTwoTermDetIso_tmul hK hL f hs₀ hs₁
  suffices hη : ∀ η,
      eB (φK ((1 : B) ⊗ₜ sesCoord η)) =
        φL ((1 : B) ⊗ₜ e (sesCoord η)) by
    simpa [LinearEquiv.apply_symm_apply] using hη (sesCoord.symm ξ)
  intro η
  induction η using TensorProduct.inductionOn with
  | tmul xz αβ =>
    induction xz using TensorProduct.inductionOn with
    | tmul x₀ z₀ =>
      induction αβ using TensorProduct.inductionOn with
      | tmul α β =>
        have hcoord :
            sesCoord ((x₀ ⊗ₜ z₀) ⊗ₜ (α ⊗ₜ β)) =
              cast₀.symm (w₀ (x₀ ⊗ₜ z₀)) ⊗ₜ dualTransport.symm (α ⊗ₜ β) := by
          simp [sesCoord, TensorProduct.congr_tmul, LinearEquiv.trans_apply]
        rw [hcoord]
        have hL : e (cast₀.symm (w₀ (x₀ ⊗ₜ z₀)) ⊗ₜ dualTransport.symm (α ⊗ₜ β)) =
            (α x₀) • (z₀ ⊗ₜ β) := hpure x₀ z₀ α β
        rw [hL]
        exact htmul x₀ z₀ α β
      | add u v hu hv =>
        simp [map_add, TensorProduct.tmul_add, hu, hv]
    | add u v hu hv =>
      simp [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hu, hv]
  | add u v hu hv =>
    simp [map_add, TensorProduct.tmul_add, hu, hv]

end HodgeAtoms

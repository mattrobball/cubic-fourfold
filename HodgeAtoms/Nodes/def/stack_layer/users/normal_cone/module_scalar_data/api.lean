module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.module_scalar_data
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.module_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity.sum_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity_sum_contracted

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}

/-- The scalar action uses pushforward along the commuting square for multiplication by the scalar. -/
@[blueprint "module_scalar_eq_pushforward"]
theorem moduleScalar_eq_pushforward (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U)) :
    moduleScalar δ U s = QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
      (sliceSMul_comm δ U s) := by
  rfl

/-- The unit comparison `h(1) ≅ id` sends the generator `[p, 0]` for scalar `1` back to `p`. -/
@[blueprint "module_scalar_one_hom_gen"]
theorem moduleScalarOne_hom_gen (δ : M ⟶ N) (U : C)
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W)) :
    ((moduleScalarOne δ U).hom.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen δ U 1 x W p) = p := by
  have hEq : ∀ {A B A' B' : Sheaf (J.over U) AddCommGrpCat.{w}}
      {d : A ⟶ B} {d' : A' ⟶ B'} {φ₀ φ₀' : A ⟶ A'} {φ₁ φ₁' : B ⟶ B'}
      (h₀ : φ₀ = φ₀') (h₁ : φ₁ = φ₁')
      (c : d ≫ φ₁ = φ₀ ≫ d') (c' : d ≫ φ₁' = φ₀' ≫ d')
      (y : QuotientObject (J.over U) A B d) (X : Over U)
      (q : y.torsor.sheaf.obj.obj (op X)),
      (((eqToIso (QuotientObject.pushforward_congr h₀ h₁ c c')).hom.app y).toIso.hom.hom.hom.app
          (op X)
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op X) q)) =
        (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀')).hom.app (op X) q := by
    intro A B A' B' d d' φ₀ φ₀' φ₁ φ₁' h₀ h₁ c c' y X q
    subst h₀
    subst h₁
    rfl
  obtain ⟨hA1, hA2, hA3, hA4, hIota, hA6⟩ := Classical.choose_spec
    (Classical.choose_spec (QuotientObject.pushforward_coherence (J := J.over U)))
  have hinv := hIota ((J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ)) x W p
  have hhom : (((Classical.choose (QuotientObject.pushforward_coherence
        (J := J.over U))) ((J.overPullback AddCommGrpCat U).map
          ((SheafOfModules.toSheaf O).map δ))).hom.app x).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (𝟙 (((SheafOfModules.toSheaf O).obj M).over U)))).hom.app (op W) p) = p := by
    rw [← hinv]
    show ((((Classical.choose (QuotientObject.pushforward_coherence (J := J.over U)))
        ((J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ))).inv.app x ≫
      ((Classical.choose (QuotientObject.pushforward_coherence (J := J.over U)))
        ((J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ))).hom.app
        x).toIso.hom.hom.hom.app (op W)) p = p
    rw [Iso.inv_hom_id_app]
    rfl
  simp only [moduleScalarOne, Iso.trans_hom]
  show (((Classical.choose (QuotientObject.pushforward_coherence (J := J.over U)))
        ((J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map δ))).hom.app
      x).toIso.hom.hom.hom.app (op W)
    (((eqToIso (QuotientObject.pushforward_congr (sliceSMul_one M U) (sliceSMul_one N U) _
        (by simp))).hom.app x).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M U 1))).hom.app (op W) p)) = p
  rw [hEq (sliceSMul_one M U) (sliceSMul_one N U) _ _ x W p]
  exact hhom

/-- The product comparison `h(st) ≅ h(t) ⋙ h(s)` sends the generator `[p, 0]` for scalar
`s * t` to the generator for scalar `s` of the generator for scalar `t`. -/
@[blueprint "module_scalar_mul_hom_gen"]
theorem moduleScalarMul_hom_gen (δ : M ⟶ N) (U : C) (s t : O.obj.obj (op U))
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W)) :
    ((moduleScalarMul δ U s t).hom.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen δ U (s * t) x W p) =
      moduleScalarGen δ U s ((moduleScalar δ U t).obj x) W
        (moduleScalarGen δ U t x W p) := by
  have hEq : ∀ {A B A' B' : Sheaf (J.over U) AddCommGrpCat.{w}}
      {d : A ⟶ B} {d' : A' ⟶ B'} {φ₀ φ₀' : A ⟶ A'} {φ₁ φ₁' : B ⟶ B'}
      (h₀ : φ₀ = φ₀') (h₁ : φ₁ = φ₁')
      (c : d ≫ φ₁ = φ₀ ≫ d') (c' : d ≫ φ₁' = φ₀' ≫ d')
      (y : QuotientObject (J.over U) A B d) (X : Over U)
      (q : y.torsor.sheaf.obj.obj (op X)),
      (((eqToIso (QuotientObject.pushforward_congr h₀ h₁ c c')).hom.app y).toIso.hom.hom.hom.app
          (op X)
          ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op X) q)) =
        (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀')).hom.app (op X) q := by
    intro A B A' B' d d' φ₀ φ₀' φ₁ φ₁' h₀ h₁ c c' y X q
    subst h₀
    subst h₁
    rfl
  obtain ⟨hA1, hA2, hA3, hA4, hIota, hA6⟩ := Classical.choose_spec
    (Classical.choose_spec (QuotientObject.pushforward_coherence (J := J.over U)))
  have hinv := hA6 (_root_.SheafOfModules.sliceSMul M U t)
    (_root_.SheafOfModules.sliceSMul N U t) (sliceSMul_comm δ U t)
    (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
    (sliceSMul_comm δ U s) x W p 0 0
  simp only [ofAdd_zero, map_one, one_smul, map_zero, add_zero] at hinv
  have hhom : (((Classical.choose (Classical.choose_spec
        (QuotientObject.pushforward_coherence (J := J.over U))))
      (_root_.SheafOfModules.sliceSMul M U t) (_root_.SheafOfModules.sliceSMul N U t)
      (sliceSMul_comm δ U t)
      (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
      (sliceSMul_comm δ U s)).hom.app x).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M U t ≫ _root_.SheafOfModules.sliceSMul M U s))).hom.app
          (op W) p) =
      moduleScalarGen δ U s ((moduleScalar δ U t).obj x) W
        (moduleScalarGen δ U t x W p) := by
    rw [← hinv]
    show ((((Classical.choose (Classical.choose_spec
        (QuotientObject.pushforward_coherence (J := J.over U))))
        (_root_.SheafOfModules.sliceSMul M U t) (_root_.SheafOfModules.sliceSMul N U t)
        (sliceSMul_comm δ U t)
        (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
        (sliceSMul_comm δ U s)).inv.app x ≫
      ((Classical.choose (Classical.choose_spec
        (QuotientObject.pushforward_coherence (J := J.over U))))
        (_root_.SheafOfModules.sliceSMul M U t) (_root_.SheafOfModules.sliceSMul N U t)
        (sliceSMul_comm δ U t)
        (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
        (sliceSMul_comm δ U s)).hom.app x).toIso.hom.hom.hom.app (op W))
      (moduleScalarGen δ U s ((moduleScalar δ U t).obj x) W
        (moduleScalarGen δ U t x W p)) =
      moduleScalarGen δ U s ((moduleScalar δ U t).obj x) W
        (moduleScalarGen δ U t x W p)
    rw [Iso.inv_hom_id_app]
    rfl
  simp only [moduleScalarMul, Iso.trans_hom]
  show (((Classical.choose (Classical.choose_spec
        (QuotientObject.pushforward_coherence (J := J.over U))))
      (_root_.SheafOfModules.sliceSMul M U t) (_root_.SheafOfModules.sliceSMul N U t)
      (sliceSMul_comm δ U t)
      (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul N U s)
      (sliceSMul_comm δ U s)).hom.app x).toIso.hom.hom.hom.app (op W)
    (((eqToIso (QuotientObject.pushforward_congr (sliceSMul_mul M U s t)
        (sliceSMul_mul N U s t) _ _)).hom.app x).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M U (s * t)))).hom.app (op W) p)) =
    moduleScalarGen δ U s ((moduleScalar δ U t).obj x) W
      (moduleScalarGen δ U t x W p)
  rw [hEq (sliceSMul_mul M U s t) (sliceSMul_mul N U s t) _ _ x W p]
  exact hhom

/-- The sum comparison `h(s + t) ≅ h(s) ⊗ h(t)` sends the generator `[p, 0]` for scalar
`s + t` to the contracted-product class of the generators for scalars `s` and `t`. -/
@[blueprint "module_scalar_add_hom_gen"]
theorem moduleScalarAdd_hom_gen (δ : M ⟶ N) (U : C) (s t : O.obj.obj (op U))
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W)) :
    ((moduleScalarAdd δ U s t).hom.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen δ U (s + t) x W p) =
      sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
        (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t x W p) := by
  letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
    sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map δ) U
  have hEqPush : ∀ {A B A' B' : Sheaf (J.over U) AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
      {φ₀ ψ₀ : A ⟶ A'} {φ₁ ψ₁ : B ⟶ B'} (h₀ : φ₀ = ψ₀) (h₁ : φ₁ = ψ₁)
      (c : d ≫ φ₁ = φ₀ ≫ d') (c' : d ≫ ψ₁ = ψ₀ ≫ d')
      (x : QuotientObject (J.over U) A B d) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      ((eqToIso (QuotientObject.pushforward_congr h₀ h₁ c c')).hom.app x).toIso.hom.hom.hom.app
          (op W) ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p) =
        (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p := by
    intro A B A' B' d d' φ₀ ψ₀ φ₁ ψ₁ h₀ h₁ c c' x W p
    subst h₀
    subst h₁
    rfl
  have huniq : ∃! e : QuotientObject.pushforward
        (_root_.SheafOfModules.sliceSMul M U s + _root_.SheafOfModules.sliceSMul M U t)
        (_root_.SheafOfModules.sliceSMul N U s + _root_.SheafOfModules.sliceSMul N U t)
        (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
          sliceSMul_comm δ U t]) ≅
        (moduleScalar δ U s).prod' (moduleScalar δ U t) ⋙ MonoidalCategory.tensor _,
      ∀ (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W))
        (ν ν' : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)),
        (e.inv.app x).toIso.hom.hom.hom.app (op W)
            (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
              (abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv
                  (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd ν') •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
                  (_root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p)) =
          abelianSheafToGrpSheafObjEquiv
              (((SheafOfModules.toSheaf O).obj M).over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U s +
                _root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p := by
    have h := QuotientObject.pushforward_local_additive_sum_contracted
      (d := (SheafOfModules.toSheaf O).map δ) (d' := (SheafOfModules.toSheaf O).map δ) U
      (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul M U t)
      (_root_.SheafOfModules.sliceSMul N U s) (_root_.SheafOfModules.sliceSMul N U t)
      (sliceSMul_comm δ U s) (sliceSMul_comm δ U t)
    refine ⟨Classical.choose h, Classical.choose_spec h, fun e he => ?_⟩
    refine QuotientObject.pushforward_local_additive_sum_unique U
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U)
      _ _ _ _ _ _ e (Classical.choose h) ?_
    intro x W p
    have h1 := he x W p 0 0
    have h2 := Classical.choose_spec h x W p 0 0
    simp only [ofAdd_zero, map_one, one_smul] at h1 h2
    exact h1.trans h2.symm
  have hspec := (Classical.choose_spec huniq).1 x W p 0 0
  simp only [ofAdd_zero, map_one, one_smul, add_zero] at hspec
  have hAddEq : moduleScalarAdd δ U s t =
      eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t)
          (sliceSMul_add N U s t) _
          (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
            sliceSMul_comm δ U t])) ≪≫
        Classical.choose huniq := by rfl
  have key : ((moduleScalarAdd δ U s t).inv.app x).toIso.hom.hom.hom.app (op W)
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
        (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t x W p)) =
      moduleScalarGen δ U (s + t) x W p := by
    rw [hAddEq]
    show ((eqToIso (QuotientObject.pushforward_congr (sliceSMul_add M U s t)
            (sliceSMul_add N U s t) (sliceSMul_comm δ U (s + t))
            (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
              sliceSMul_comm δ U t]))).inv.app x).toIso.hom.hom.hom.app (op W)
        (((Classical.choose huniq).inv.app x).toIso.hom.hom.hom.app (op W)
          (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U s))).hom.app (op W) p)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (_root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p))) =
      (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M U (s + t)))).hom.app (op W) p
    rw [hspec]
    exact hEqPush (sliceSMul_add M U s t).symm (sliceSMul_add N U s t).symm
      (by rw [Preadditive.comp_add, Preadditive.add_comp, sliceSMul_comm δ U s,
        sliceSMul_comm δ U t]) (sliceSMul_comm δ U (s + t)) x W p
  rw [← key]
  have hcomp0 := congrArg (fun η => η.app x) ((moduleScalarAdd δ U s t).inv_hom_id)
  have hcomp := congrArg (fun η => η.toIso.hom.hom.hom.app (op W)
      (sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map δ) U _ _ W
        (moduleScalarGen δ U s x W p) (moduleScalarGen δ U t x W p))) hcomp0
  simp only [NatTrans.comp_app, NatTrans.id_app] at hcomp
  exact hcomp

end HodgeAtoms.Stack

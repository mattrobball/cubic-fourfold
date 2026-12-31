module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.SchemeModuleRightDerivedPushforward.api
public import StacksFrontier.CategoryTheory.Functor.Derived.LocalizationLeftKanExtension
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.Exactness
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import all HodgeAtoms.Nodes.def.SchemeModuleRightDerivedPushforward.api

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The project unit of the Stacks derived pushforward is the cochain-level right derived
unit built from the degreewise pushforward-to-homotopy-category comparison and the
homotopy-level unit. -/
theorem rightDerivedPushforwardUnit_eq_cochainRightDerivedUnit
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    AlgebraicGeometry.Scheme.Modules.rightDerivedPushforwardUnit f =
      Stacks.CategoryTheory.Functor.cochainRightDerivedUnit
        (Functor.isoWhiskerLeft
            (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f) (ComplexShape.up ℤ))
            (Iso.symm (DerivedCategory.quotientCompQhIso (C := Y.Modules))) ≪≫
          Iso.symm (Functor.associator _ _ _) ≪≫
          Functor.isoWhiskerRight
            (Iso.symm (Functor.mapHomotopyCategoryFactors
              (Scheme.Modules.pushforward f) (ComplexShape.up ℤ)))
            (DerivedCategory.Qh (C := Y.Modules)) ≪≫
          Functor.associator _ _ _).hom
        ((Stacks.Duality.homotopyPushforward f).totalRightDerivedUnit
          (DerivedCategory.Qh (C := X.Modules))
          (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))) := by
  rfl

/-- The commutation-isomorphism of the project's shift structure on the Stacks derived
pushforward agrees with the Stacks shift structure on the same functor. -/
theorem rightDerivedPushforward_commShiftIso_eq_stacks
    {X Y : Scheme.{u}} (f : X ⟶ Y) (a : ℤ) :
    @Functor.commShiftIso _ _ _ _ (Stacks.Duality.derivedPushforward f) ℤ _ _ _
      (AlgebraicGeometry.Scheme.Modules.rightDerivedPushforward_commShift f) a =
    @Functor.commShiftIso _ _ _ _ (Stacks.Duality.derivedPushforward f) ℤ _ _ _
      (Stacks.Duality.DerivedPushforward.commShift_derivedPushforward f) a := by
  let RF := Stacks.Duality.derivedPushforward f
  let W₂ := HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)
  let W₁ := HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)
  let QX := DerivedCategory.Q (C := X.Modules)
  let QY := DerivedCategory.Q (C := Y.Modules)
  let QhX := DerivedCategory.Qh (C := X.Modules)
  let QhY := DerivedCategory.Qh (C := Y.Modules)
  let qX := HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)
  let P := Functor.mapHomologicalComplex (Scheme.Modules.pushforward f) (ComplexShape.up ℤ)
  let F₂ := P ⋙ QY
  let F₁ := Stacks.Duality.homotopyPushforward f
  let α₂ := AlgebraicGeometry.Scheme.Modules.rightDerivedPushforwardUnit f
  let α₁ := (Stacks.Duality.homotopyPushforward f).totalRightDerivedUnit
    (DerivedCategory.Qh (C := X.Modules)) W₁
  let τ := (DerivedCategory.quotientCompQhIso (C := X.Modules)).hom
  let e1 := Functor.isoWhiskerLeft P
    (Iso.symm (DerivedCategory.quotientCompQhIso (C := Y.Modules)))
  let e2 := Iso.symm (Functor.associator P
    (HomotopyCategory.quotient Y.Modules (ComplexShape.up ℤ)) QhY)
  let e3 := Functor.isoWhiskerRight
    (Iso.symm (Functor.mapHomotopyCategoryFactors
      (Scheme.Modules.pushforward f) (ComplexShape.up ℤ))) QhY
  let e4 := Functor.associator qX
    ((Scheme.Modules.pushforward f).mapHomotopyCategory (ComplexShape.up ℤ)) QhY
  let αc : F₂ ⟶ qX ⋙ F₁ := (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4).hom
  haveI hder₂ : RF.IsRightDerivedFunctor α₂ W₂ :=
    AlgebraicGeometry.Scheme.Modules.rightDerivedPushforward_isRightDerivedFunctor f
  haveI hder₁ : RF.IsRightDerivedFunctor α₁ W₁ := by
    dsimp only [RF, α₁, W₁]
    infer_instance
  letI h₂ : RF.CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift RF α₂ W₂ ℤ
  letI h₁ : RF.CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift RF α₁ W₁ ℤ
  change @Functor.commShiftIso _ _ _ _ RF ℤ _ _ _ h₂ a =
    @Functor.commShiftIso _ _ _ _ RF ℤ _ _ _ h₁ a
  have hτcomm : NatTrans.CommShift τ ℤ := by
    dsimp only [τ]
    exact DerivedCategory.instCommShiftHomologicalComplexIntUpHomFunctorQuotientCompQhIso
  haveI : NatTrans.CommShift τ ℤ := hτcomm
  have h_e1 : NatTrans.CommShift e1.hom ℤ := by
    dsimp only [e1]
    simp only [Functor.isoWhiskerLeft_hom, Iso.symm_hom]
    infer_instance
  have h_e2 : NatTrans.CommShift e2.hom ℤ := by
    dsimp only [e2]
    simp only [Iso.symm_hom]
    infer_instance
  have h_e3 : NatTrans.CommShift e3.hom ℤ := by
    dsimp only [e3]
    simp only [Functor.isoWhiskerRight_hom, Iso.symm_hom]
    infer_instance
  have h_e4 : NatTrans.CommShift e4.hom ℤ := by
    dsimp only [e4]
    infer_instance
  have h34 : NatTrans.CommShift (e3.hom ≫ e4.hom) ℤ := by
    haveI := h_e3
    haveI := h_e4
    exact NatTrans.CommShift.comp e3.hom e4.hom ℤ
  have h234 : NatTrans.CommShift (e2.hom ≫ e3.hom ≫ e4.hom) ℤ := by
    haveI := h_e2
    haveI := h34
    exact NatTrans.CommShift.comp e2.hom (e3.hom ≫ e4.hom) ℤ
  have h1234 : NatTrans.CommShift (e1.hom ≫ e2.hom ≫ e3.hom ≫ e4.hom) ℤ := by
    haveI := h_e1
    haveI := h234
    exact NatTrans.CommShift.comp e1.hom (e2.hom ≫ e3.hom ≫ e4.hom) ℤ
  have hαc : NatTrans.CommShift αc ℤ := by
    dsimp only [αc]
    simp only [Iso.trans_hom, Category.assoc]
    exact h1234
  haveI : NatTrans.CommShift αc ℤ := hαc
  have hα₂_eq : ∀ K : CochainComplex X.Modules ℤ,
      α₂.app K = αc.app K ≫ α₁.app (qX.obj K) ≫ RF.map (τ.app K) := by
    intro K
    dsimp only [α₂, α₁, αc, e1, e2, e3, e4, W₁, RF, τ, qX, QX, QY, QhX, QhY,
      P, F₂, F₁, Stacks.Duality.derivedPushforward, Stacks.Duality.homotopyPushforward]
    rw [rightDerivedPushforwardUnit_eq_cochainRightDerivedUnit f]
    exact Stacks.CategoryTheory.Functor.cochainRightDerivedUnit_app _ _ K
  refine Iso.ext ?_
  let γ₂ := (@Functor.commShiftIso _ _ _ _ RF ℤ _ _ _ h₂ a).hom
  let γ₁ := (@Functor.commShiftIso _ _ _ _ RF ℤ _ _ _ h₁ a).hom
  change γ₂ = γ₁
  haveI : (shiftFunctor (DerivedCategory X.Modules) a ⋙ RF).IsRightDerivedFunctor
      (Functor.IsRightDerivedFunctor.precomposeShiftNatTrans RF α₂ a) W₂ := inferInstance
  refine Functor.rightDerived_ext (RF := shiftFunctor (DerivedCategory X.Modules) a ⋙ RF)
    (α := Functor.IsRightDerivedFunctor.precomposeShiftNatTrans RF α₂ a) (W := W₂)
    (G := RF ⋙ shiftFunctor (DerivedCategory Y.Modules) a)
    (γ₁ := γ₂) (γ₂ := γ₁) ?_
  ext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.IsRightDerivedFunctor.precomposeShiftNatTrans_app]
  have h₂_eq : α₂.app (K⟦a⟧) ≫ RF.map ((QX.commShiftIso a).hom.app K) ≫
      γ₂.app (QX.obj K) = ((P ⋙ QY).commShiftIso a).hom.app K ≫ (α₂.app K)⟦a⟧' := by
    have h := Functor.IsRightDerivedFunctor.comp_map_commShiftIso_hom_app RF α₂ W₂ ℤ a K
    dsimp only [γ₂, h₂, P, QY, QX, F₂] at h ⊢
    simpa only [Category.assoc] using h
  have h₁_eq : α₂.app (K⟦a⟧) ≫ RF.map ((QX.commShiftIso a).hom.app K) ≫
      γ₁.app (QX.obj K) = ((P ⋙ QY).commShiftIso a).hom.app K ≫ (α₂.app K)⟦a⟧' := by
    have hτ_nat := NatTrans.shift_comm τ a
    have hτ := congrArg (fun θ => θ.app K) hτ_nat
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj] at hτ
    rw [Functor.commShiftIso_comp_hom_app] at hτ
    have hτ' : τ.app (K⟦a⟧) ≫ (QX.commShiftIso a).hom.app K =
        (QhX.map ((qX.commShiftIso a).hom.app K) ≫
          (QhX.commShiftIso a).hom.app (qX.obj K)) ≫ (τ.app K)⟦a⟧' := hτ.symm
    have hγ₁_nat : RF.map ((τ.app K)⟦a⟧') ≫ γ₁.app (QX.obj K) =
        γ₁.app (QhX.obj (qX.obj K)) ≫ (RF.map (τ.app K))⟦a⟧' := by
      have h := γ₁.naturality (τ.app K)
      dsimp only [γ₁, h₁, QX, QhX, qX, τ, RF, F₁, W₁,
        Stacks.Duality.derivedPushforward, Stacks.Duality.homotopyPushforward] at h ⊢
      simpa only [Functor.comp_obj, Functor.comp_map] using h
    have hα₁_nat : α₁.app (qX.obj (K⟦a⟧)) ≫
        RF.map (QhX.map ((qX.commShiftIso a).hom.app K)) =
        F₁.map ((qX.commShiftIso a).hom.app K) ≫
          α₁.app ((qX.obj K)⟦a⟧) := by
      have h := α₁.naturality ((qX.commShiftIso a).hom.app K)
      dsimp only [α₁, F₁, RF, QX, QhX, qX, τ, W₁,
        Stacks.Duality.derivedPushforward, Stacks.Duality.homotopyPushforward] at h ⊢
      simpa only [Functor.comp_obj, Functor.comp_map] using h.symm
    have h₁comp : α₁.app ((qX.obj K)⟦a⟧) ≫
        RF.map ((QhX.commShiftIso a).hom.app (qX.obj K)) ≫
        γ₁.app (QhX.obj (qX.obj K)) =
        (F₁.commShiftIso a).hom.app (qX.obj K) ≫ (α₁.app (qX.obj K))⟦a⟧' := by
      have h := Functor.IsRightDerivedFunctor.comp_map_commShiftIso_hom_app
        RF α₁ W₁ ℤ a (qX.obj K)
      dsimp only [γ₁, h₁, RF, F₁, QhX, qX, Stacks.Duality.derivedPushforward,
        Stacks.Duality.homotopyPushforward] at h ⊢
      exact h
    have hαc_shift : ((P ⋙ QY).commShiftIso a).hom.app K ≫ (αc.app K)⟦a⟧' =
        αc.app (K⟦a⟧) ≫ F₁.map ((qX.commShiftIso a).hom.app K) ≫
          (F₁.commShiftIso a).hom.app (qX.obj K) := by
      have h := NatTrans.shift_comm αc a
      have hK := congrArg (fun θ => θ.app K) h
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.comp_obj] at hK
      have hcomp : (Functor.commShiftIso (qX ⋙ F₁) a).hom.app K =
          F₁.map ((Functor.commShiftIso qX a).hom.app K) ≫
            (Functor.commShiftIso F₁ a).hom.app (qX.obj K) :=
        Functor.commShiftIso_comp_hom_app (F := qX) (G := F₁) (a := a) (X := K)
      rw [hcomp] at hK
      dsimp only [F₂] at hK
      exact hK
    calc
      α₂.app (K⟦a⟧) ≫ RF.map ((QX.commShiftIso a).hom.app K) ≫ γ₁.app (QX.obj K)
          = (αc.app (K⟦a⟧) ≫ α₁.app (qX.obj (K⟦a⟧)) ≫ RF.map (τ.app (K⟦a⟧))) ≫
              RF.map ((QX.commShiftIso a).hom.app K) ≫ γ₁.app (QX.obj K) := by
                rw [hα₂_eq (K⟦a⟧)]
      _ = αc.app (K⟦a⟧) ≫ α₁.app (qX.obj (K⟦a⟧)) ≫
            (RF.map (τ.app (K⟦a⟧)) ≫ RF.map ((QX.commShiftIso a).hom.app K)) ≫
            γ₁.app (QX.obj K) := by
              simp only [Category.assoc]
      _ = αc.app (K⟦a⟧) ≫ α₁.app (qX.obj (K⟦a⟧)) ≫
            RF.map (τ.app (K⟦a⟧) ≫ (QX.commShiftIso a).hom.app K) ≫
            γ₁.app (QX.obj K) := by
              rw [← Functor.map_comp]
      _ = αc.app (K⟦a⟧) ≫ α₁.app (qX.obj (K⟦a⟧)) ≫
            RF.map ((QhX.map ((qX.commShiftIso a).hom.app K) ≫
              (QhX.commShiftIso a).hom.app (qX.obj K)) ≫ (τ.app K)⟦a⟧') ≫
            γ₁.app (QX.obj K) := by rw [hτ']
      _ = αc.app (K⟦a⟧) ≫ α₁.app (qX.obj (K⟦a⟧)) ≫
            RF.map (QhX.map ((qX.commShiftIso a).hom.app K)) ≫
            RF.map ((QhX.commShiftIso a).hom.app (qX.obj K)) ≫
            RF.map ((τ.app K)⟦a⟧') ≫ γ₁.app (QX.obj K) := by
              simp only [Functor.map_comp, Category.assoc]
      _ = αc.app (K⟦a⟧) ≫
            (α₁.app (qX.obj (K⟦a⟧)) ≫
              RF.map (QhX.map ((qX.commShiftIso a).hom.app K))) ≫
            RF.map ((QhX.commShiftIso a).hom.app (qX.obj K)) ≫
            RF.map ((τ.app K)⟦a⟧') ≫ γ₁.app (QX.obj K) := by
              simp only [Category.assoc]
      _ = αc.app (K⟦a⟧) ≫
            (F₁.map ((qX.commShiftIso a).hom.app K) ≫ α₁.app ((qX.obj K)⟦a⟧)) ≫
            RF.map ((QhX.commShiftIso a).hom.app (qX.obj K)) ≫
            RF.map ((τ.app K)⟦a⟧') ≫ γ₁.app (QX.obj K) := by
              rw [hα₁_nat]
      _ = αc.app (K⟦a⟧) ≫ F₁.map ((qX.commShiftIso a).hom.app K) ≫
            α₁.app ((qX.obj K)⟦a⟧) ≫
            RF.map ((QhX.commShiftIso a).hom.app (qX.obj K)) ≫
            RF.map ((τ.app K)⟦a⟧') ≫ γ₁.app (QX.obj K) := by
              simp only [Category.assoc]
      _ = αc.app (K⟦a⟧) ≫ F₁.map ((qX.commShiftIso a).hom.app K) ≫
            α₁.app ((qX.obj K)⟦a⟧) ≫
            RF.map ((QhX.commShiftIso a).hom.app (qX.obj K)) ≫
            (RF.map ((τ.app K)⟦a⟧') ≫ γ₁.app (QX.obj K)) := by
              simp only [Category.assoc]
      _ = αc.app (K⟦a⟧) ≫ F₁.map ((qX.commShiftIso a).hom.app K) ≫
            α₁.app ((qX.obj K)⟦a⟧) ≫
            RF.map ((QhX.commShiftIso a).hom.app (qX.obj K)) ≫
            (γ₁.app (QhX.obj (qX.obj K)) ≫ (RF.map (τ.app K))⟦a⟧') := by
              rw [hγ₁_nat]
      _ = αc.app (K⟦a⟧) ≫ F₁.map ((qX.commShiftIso a).hom.app K) ≫
            ((α₁.app ((qX.obj K)⟦a⟧) ≫
              RF.map ((QhX.commShiftIso a).hom.app (qX.obj K)) ≫
              γ₁.app (QhX.obj (qX.obj K))) ≫ (RF.map (τ.app K))⟦a⟧') := by
              simp only [Category.assoc]
      _ = αc.app (K⟦a⟧) ≫ F₁.map ((qX.commShiftIso a).hom.app K) ≫
            (((F₁.commShiftIso a).hom.app (qX.obj K) ≫
              (α₁.app (qX.obj K))⟦a⟧') ≫ (RF.map (τ.app K))⟦a⟧') := by
              rw [h₁comp]
      _ = αc.app (K⟦a⟧) ≫ F₁.map ((qX.commShiftIso a).hom.app K) ≫
            (F₁.commShiftIso a).hom.app (qX.obj K) ≫
            (α₁.app (qX.obj K))⟦a⟧' ≫ (RF.map (τ.app K))⟦a⟧' := by
              simp only [Category.assoc]
      _ = (αc.app (K⟦a⟧) ≫ F₁.map ((qX.commShiftIso a).hom.app K) ≫
            (F₁.commShiftIso a).hom.app (qX.obj K)) ≫
            ((α₁.app (qX.obj K))⟦a⟧' ≫ (RF.map (τ.app K))⟦a⟧') := by
              simp only [Category.assoc]
      _ = (((P ⋙ QY).commShiftIso a).hom.app K ≫ (αc.app K)⟦a⟧') ≫
            ((α₁.app (qX.obj K))⟦a⟧' ≫ (RF.map (τ.app K))⟦a⟧') := by
              rw [hαc_shift]
      _ = ((P ⋙ QY).commShiftIso a).hom.app K ≫
            ((αc.app K)⟦a⟧' ≫ (α₁.app (qX.obj K))⟦a⟧' ≫
              (RF.map (τ.app K))⟦a⟧') := by
              simp only [Category.assoc]
      _ = ((P ⋙ QY).commShiftIso a).hom.app K ≫
            (αc.app K ≫ α₁.app (qX.obj K) ≫ RF.map (τ.app K))⟦a⟧' := by
              simp only [← Functor.map_comp, Category.assoc]
      _ = ((P ⋙ QY).commShiftIso a).hom.app K ≫ (α₂.app K)⟦a⟧' := by
              rw [hα₂_eq K]
  simp only [Category.assoc]
  rw [h₂_eq, h₁_eq]

end HodgeAtoms

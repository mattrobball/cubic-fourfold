module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Unique
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackModel
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.RestrictScalarsEquivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite

universe u

section Helpers

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Pointwise extension of scalars map on a single restriction morphism `f : X ⟶ Y`. -/
private def extendScalarsMap {S R : Cᵒᵖ ⥤ CommRingCat.{u}} (ε : S ⟶ R)
    (M : PresheafOfModulesOfCommRing.{u} S) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (ModuleCat.extendScalars (ε.app X).hom).obj (M.obj X) ⟶
      (ModuleCat.restrictScalars (R.map f).hom).obj
        ((ModuleCat.extendScalars (ε.app Y).hom).obj (M.obj Y)) :=
  ((ModuleCat.extendRestrictScalarsAdj (ε.app X).hom).homEquiv _ _).symm <|
    M.map f ≫
      (ModuleCat.restrictScalars (S.map f).hom).map
        ((ModuleCat.extendRestrictScalarsAdj (ε.app Y).hom).unit.app (M.obj Y)) ≫
      (ModuleCat.restrictScalarsComp' (S.map f).hom (ε.app Y).hom
        (ε.app X ≫ R.map f).hom
        (congrArg CommRingCat.Hom.hom (ε.naturality f)).symm).inv.app
        ((ModuleCat.extendScalars (ε.app Y).hom).obj (M.obj Y)) ≫
      (ModuleCat.restrictScalarsComp' (ε.app X).hom (R.map f).hom
        (ε.app X ≫ R.map f).hom rfl).hom.app
        ((ModuleCat.extendScalars (ε.app Y).hom).obj (M.obj Y))

private theorem extendScalarsMap_unit {S R : Cᵒᵖ ⥤ CommRingCat.{u}} (ε : S ⟶ R)
    (M : PresheafOfModulesOfCommRing.{u} S) {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.obj X) :
    extendScalarsMap ε M f
      ((ModuleCat.extendRestrictScalarsAdj (ε.app X).hom).unit.app (M.obj X) m) =
    (ModuleCat.extendRestrictScalarsAdj (ε.app Y).hom).unit.app (M.obj Y) (M.map f m) := by
  have h := ((ModuleCat.extendRestrictScalarsAdj (ε.app X).hom).homEquiv
    (M.obj X) ((ModuleCat.restrictScalars (R.map f).hom).obj
      ((ModuleCat.extendScalars (ε.app Y).hom).obj (M.obj Y)))).apply_symm_apply
    (M.map f ≫
      (ModuleCat.restrictScalars (S.map f).hom).map
        ((ModuleCat.extendRestrictScalarsAdj (ε.app Y).hom).unit.app (M.obj Y)) ≫
      (ModuleCat.restrictScalarsComp' (S.map f).hom (ε.app Y).hom
        (ε.app X ≫ R.map f).hom
        (congrArg CommRingCat.Hom.hom (ε.naturality f)).symm).inv.app
        ((ModuleCat.extendScalars (ε.app Y).hom).obj (M.obj Y)) ≫
      (ModuleCat.restrictScalarsComp' (ε.app X).hom (R.map f).hom
        (ε.app X ≫ R.map f).hom rfl).hom.app
        ((ModuleCat.extendScalars (ε.app Y).hom).obj (M.obj Y)))
  have hm := congrArg (fun k => k m) h
  exact hm

private theorem extendScalars_hom_ext {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    {g h : (ModuleCat.extendScalars f).obj M ⟶ N}
    (H : ∀ m : M, g ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m) =
      h ((ModuleCat.extendRestrictScalarsAdj f).unit.app M m)) :
    g = h := by
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).injective
  ext m
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact H m

/-- Pointwise extension of scalars commutes with precomposition along `F : D ⥤ C`. -/
private def extendScalarsCompPushforward₀ (F : D ⥤ C) {S R : Cᵒᵖ ⥤ CommRingCat.{u}} (ε : S ⟶ R) :
    Stacks.PullbackModel.extendScalars ε ⋙ PresheafOfModulesOfCommRing.pushforward₀ F R ≅
      PresheafOfModulesOfCommRing.pushforward₀ F S ⋙
        Stacks.PullbackModel.extendScalars (Functor.whiskerLeft F.op ε) :=
  NatIso.ofComponents
    (fun M =>
      PresheafOfModulesOfCommRing.isoMk
        (fun U => Iso.refl _)
        (fun {U V} f => Stacks.PullbackModel.extendScalars_hom_ext (ε.app (F.op.obj U)).hom fun m => by
          have h1 := Stacks.PullbackModel.extendScalarsObj_map_one_tmul ε M (F.op.map f) m
          have h2 := Stacks.PullbackModel.extendScalarsObj_map_one_tmul (Functor.whiskerLeft F.op ε)
            ((PresheafOfModulesOfCommRing.pushforward₀ F S).obj M) f m
          exact h1.trans h2.symm))
    (fun {M N} g => by
      apply PresheafOfModules.hom_ext
      intro U
      exact (Category.comp_id ((ModuleCat.extendScalars (ε.app (F.op.obj U)).hom).map (g.app (F.op.obj U)))).trans
        (Category.id_comp _).symm)

/-- Whisker an object of `Over (Under.mk φ)` along `F : D ⥤ C`. -/
private def whiskerOver (F : D ⥤ C) {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ B)
    (P : Over (Under.mk φ)) : Over (Under.mk (Functor.whiskerLeft F.op φ)) :=
  Over.mk (f := Under.homMk (U := Under.mk (Functor.whiskerLeft F.op P.left.hom))
    (V := Under.mk (Functor.whiskerLeft F.op φ))
    (Functor.whiskerLeft F.op P.hom.right)
    (by
      ext U a
      exact congrArg (fun k : A.obj (F.op.obj U) ⟶ B.obj (F.op.obj U) => k a)
        (congrArg (fun m : A ⟶ B => m.app (F.op.obj U)) (Under.w P.hom))))

/-- Whiskering functor `Over (Under.mk φ) ⥤ Over (Under.mk (F.op.whiskerLeft φ))`. -/
private def whiskerOverFunctor (F : D ⥤ C) {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ B) :
    Over (Under.mk φ) ⥤ Over (Under.mk (Functor.whiskerLeft F.op φ)) where
  obj := whiskerOver F φ
  map {P Q} k :=
    Over.homMk (Under.homMk (Functor.whiskerLeft F.op k.left.right) (by
      ext U a
      exact congrArg (fun m : A.obj (F.op.obj U) ⟶ Q.left.right.obj (F.op.obj U) => m a)
        (congrArg (fun m : A ⟶ Q.left.right => m.app (F.op.obj U)) (Under.w k.left))))
      (by
        ext1
        apply NatTrans.ext
        funext U
        exact congrArg (fun m : P.left ⟶ Under.mk φ => m.right.app (F.op.obj U)) (Over.w k))
  map_id P := by
    ext1; ext1; apply NatTrans.ext; funext U; rfl
  map_comp k l := by
    ext1; ext1; apply NatTrans.ext; funext U; rfl

/-- Whiskering commutes with `PresheafCotangent.augmentedModule`. -/
private def pushforward₀AugmentedModuleIso (F : D ⥤ C) {A B : Cᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (P : Over (Under.mk φ)) :
    (PresheafOfModulesOfCommRing.pushforward₀ F B).obj (PresheafCotangent.augmentedModule P) ≅
      PresheafCotangent.augmentedModule (whiskerOver F φ P) :=
  let P_F := whiskerOver F φ P
  let e1 : (PresheafOfModulesOfCommRing.pushforward₀ F B).obj
        (PresheafCotangent.augmentedModule P) ≅
      (PresheafOfModulesOfCommRing.pushforward₀ F B).obj
        ((Stacks.PullbackModel.extendScalars P.hom.right).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P.left.hom)) :=
    (PresheafOfModulesOfCommRing.pushforward₀ F B).mapIso
      ((Stacks.PullbackModel.extendScalarsIsoPullback P.hom.right).symm.app _)
  let e2 : (PresheafOfModulesOfCommRing.pushforward₀ F B).obj
        ((Stacks.PullbackModel.extendScalars P.hom.right).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P.left.hom)) ≅
      (Stacks.PullbackModel.extendScalars P_F.hom.right).obj
        ((PresheafOfModulesOfCommRing.pushforward₀ F P.left.right).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P.left.hom)) :=
    (extendScalarsCompPushforward₀ F P.hom.right).app _
  let e3 : (PresheafOfModulesOfCommRing.pushforward₀ F P.left.right).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P.left.hom) ≅
      PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P_F.left.hom :=
    PresheafOfModulesOfCommRing.isoMk (fun U => Iso.refl _) (fun {U V} f => by
      apply CommRingCat.KaehlerDifferential.ext
      intro x
      exact (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
        P.left.hom (F.op.map f) x).trans
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
          P_F.left.hom f x).symm)
  let e4 := (Stacks.PullbackModel.extendScalars P_F.hom.right).mapIso e3
  let e5 := (Stacks.PullbackModel.extendScalarsIsoPullback P_F.hom.right).app _
  e1 ≪≫ e2 ≪≫ e4 ≪≫ e5

/-- Action of `pushforward₀AugmentedModuleIso` on generators. -/
private theorem pushforward₀AugmentedModuleIso_hom_generator (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ B) (P : Over (Under.mk φ))
    (U : Dᵒᵖ) (x : P.left.right.obj (F.op.obj U)) :
    (pushforward₀AugmentedModuleIso F φ P).hom.app U
        (PresheafCotangent.generator P (F.op.obj U) x) =
      PresheafCotangent.generator (whiskerOver F φ P) U x := by
  let P_F := whiskerOver F φ P
  let M := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P.left.hom
  let M_F := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P_F.left.hom
  let dx : M.obj (F.op.obj U) :=
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' P.left.hom).d x
  let adj₁ := PresheafOfModules.pullbackPushforwardAdjunction.{u}
    (Stacks.PullbackModel.toRingCatId P.hom.right)
  let adj₂ := Stacks.PullbackModel.extendScalarsAdjunction P.hom.right
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ M
  have h1x : ((Stacks.PullbackModel.extendScalarsIsoPullback P.hom.right).inv.app M).app (F.op.obj U)
        (PresheafCotangent.generator P (F.op.obj U) x) =
      (adj₂.unit.app M).app (F.op.obj U) dx := by
    have hinv : (Stacks.PullbackModel.extendScalarsIsoPullback P.hom.right).inv.app M =
        (Adjunction.leftAdjointUniq adj₁ adj₂).hom.app M :=
      Adjunction.leftAdjointUniq_inv_app adj₂ adj₁ M
    rw [hinv]
    exact congrArg (fun f => f.app (F.op.obj U) dx) h1
  let adj₃ := Stacks.PullbackModel.extendScalarsAdjunction P_F.hom.right
  let adj₄ := PresheafOfModules.pullbackPushforwardAdjunction.{u}
    (Stacks.PullbackModel.toRingCatId P_F.hom.right)
  have h5 := Adjunction.unit_leftAdjointUniq_hom_app adj₃ adj₄ M_F
  have h5x : ((Stacks.PullbackModel.extendScalarsIsoPullback P_F.hom.right).hom.app M_F).app U
        ((adj₃.unit.app M_F).app U dx) =
      PresheafCotangent.generator P_F U x :=
    congrArg (fun f => f.app U dx) h5
  have hunit₂ : (adj₂.unit.app M).app (F.op.obj U) dx =
      Stacks.PullbackModel.tmul (P_F.hom.right.app U).hom 1 dx :=
    Stacks.PullbackModel.extendScalarsAdjunction_homEquiv_app_apply P.hom.right (𝟙 _) (F.op.obj U) dx
  have hunit₃ : (adj₃.unit.app M_F).app U dx =
      Stacks.PullbackModel.tmul (P_F.hom.right.app U).hom 1 dx :=
    Stacks.PullbackModel.extendScalarsAdjunction_homEquiv_app_apply (M := M_F) P_F.hom.right (𝟙 _) U dx
  have hmid :
      ((Stacks.PullbackModel.extendScalars P_F.hom.right).map
          (PresheafOfModulesOfCommRing.isoMk (fun W => Iso.refl _) (fun {W₁ W₂} f => by
            apply CommRingCat.KaehlerDifferential.ext
            intro y
            exact (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
              P.left.hom (F.op.map f) y).trans
              (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
                P_F.left.hom f y).symm) :
            (PresheafOfModulesOfCommRing.pushforward₀ F P.left.right).obj M ≅ M_F).hom).app U
        ((adj₂.unit.app M).app (F.op.obj U) dx) =
      (adj₃.unit.app M_F).app U dx := by
    rw [hunit₂, hunit₃]
    exact Stacks.PullbackModel.extendScalars_map_app_tmul
      (M := (PresheafOfModulesOfCommRing.pushforward₀ F P.left.right).obj M) (N := M_F)
      P_F.hom.right _ U 1 dx
  unfold pushforward₀AugmentedModuleIso
  simp only [Iso.trans_hom, PresheafOfModules.comp_app]
  change ((Stacks.PullbackModel.extendScalarsIsoPullback P_F.hom.right).hom.app M_F).app U
      (((Stacks.PullbackModel.extendScalars P_F.hom.right).map _).app U
        (((extendScalarsCompPushforward₀ F P.hom.right).hom.app M).app U
          (((Stacks.PullbackModel.extendScalarsIsoPullback P.hom.right).inv.app M).app (F.op.obj U)
            (PresheafCotangent.generator P (F.op.obj U) x)))) =
    PresheafCotangent.generator P_F U x
  rw [h1x]
  exact (congrArg (((Stacks.PullbackModel.extendScalarsIsoPullback P_F.hom.right).hom.app M_F).app U) hmid).trans h5x

/-- Natural isomorphism `augmentedDifferentials φ ⋙ pushforward₀ F B ≅
whiskerOverFunctor F φ ⋙ augmentedDifferentials (F.op.whiskerLeft φ)`. -/
private def pushforward₀AugmentedDifferentialsIso (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ B) :
    PresheafCotangent.augmentedDifferentials φ ⋙ PresheafOfModulesOfCommRing.pushforward₀ F B ≅
      whiskerOverFunctor F φ ⋙
        PresheafCotangent.augmentedDifferentials (Functor.whiskerLeft F.op φ) :=
  (NatIso.ofComponents
    (fun P => (pushforward₀AugmentedModuleIso F φ P).symm)
    (fun {P Q} k => by
      apply PresheafCotangent.augmentedModule_hom_ext (whiskerOver F φ P)
      intro U x
      have hPi : (pushforward₀AugmentedModuleIso F φ P).inv.app U
            (PresheafCotangent.generator (whiskerOver F φ P) U x) =
          PresheafCotangent.generator P (F.op.obj U) x := by
        have hP := pushforward₀AugmentedModuleIso_hom_generator F φ P U x
        have h := congrArg (fun f => f.app U (PresheafCotangent.generator P (F.op.obj U) x))
          (pushforward₀AugmentedModuleIso F φ P).hom_inv_id
        exact (congrArg ((pushforward₀AugmentedModuleIso F φ P).inv.app U) hP.symm).trans h
      have hQi : (pushforward₀AugmentedModuleIso F φ Q).inv.app U
            (PresheafCotangent.generator (whiskerOver F φ Q) U (k.left.right.app (F.op.obj U) x)) =
          PresheafCotangent.generator Q (F.op.obj U) (k.left.right.app (F.op.obj U) x) := by
        have hQ := pushforward₀AugmentedModuleIso_hom_generator F φ Q U (k.left.right.app (F.op.obj U) x)
        have h := congrArg (fun f => f.app U
          (PresheafCotangent.generator Q (F.op.obj U) (k.left.right.app (F.op.obj U) x)))
          (pushforward₀AugmentedModuleIso F φ Q).hom_inv_id
        exact (congrArg ((pushforward₀AugmentedModuleIso F φ Q).inv.app U) hQ.symm).trans h
      change (pushforward₀AugmentedModuleIso F φ Q).inv.app U
            ((PresheafCotangent.augmentedModuleMap ((whiskerOverFunctor F φ).map k)).app U
              (PresheafCotangent.generator (whiskerOver F φ P) U x)) =
          (PresheafCotangent.augmentedModuleMap k).app (F.op.obj U)
            ((pushforward₀AugmentedModuleIso F φ P).inv.app U
              (PresheafCotangent.generator (whiskerOver F φ P) U x))
      rw [hPi]
      rw [PresheafCotangent.augmentedModuleMap_generator k (F.op.obj U) x]
      erw [PresheafCotangent.augmentedModuleMap_generator (P := whiskerOver F φ P)
        ((whiskerOverFunctor F φ).map k) U x]
      exact hQi)).symm

/-- Pushing forward modules along an isomorphism of presheaves of commutative rings
is an equivalence of categories, so `pushforward β ⋙ pullback β ≅ 𝟭 _`. -/
private def pushforwardCompPullbackIso {S R : Dᵒᵖ ⥤ CommRingCat.{u}} (β : S ⟶ R) [IsIso β] :
    PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β ⋙
      PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) β ≅ 𝟭 _ :=
  let β₀ := Stacks.PullbackModel.toRingCat β
  let βInv₀ := Stacks.PullbackModel.toRingCat (inv β)
  have h₁ : β₀ ≫ βInv₀ = 𝟙 _ := by
    rw [← Functor.whiskerRight_comp, IsIso.hom_inv_id, Functor.whiskerRight_id']
  have h₂ : βInv₀ ≫ β₀ = 𝟙 _ := by
    rw [← Functor.whiskerRight_comp, IsIso.inv_hom_id, Functor.whiskerRight_id']
  let pbIso : PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) β ≅
      PresheafOfModules.restrictScalars.{u} βInv₀ :=
    Adjunction.leftAdjointUniq
      (PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction (F := 𝟭 D) β)
      (Stacks.PresheafOfModules.restrictScalarsEquivalence βInv₀ β₀ h₂ h₁).toAdjunction
  let eInv : PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β ⋙
      PresheafOfModules.restrictScalars.{u} βInv₀ ≅ 𝟭 _ :=
    Stacks.Sheaves.RingedPoint.presheafRestrictScalarsCompIsoId β₀ βInv₀ h₂
  Functor.isoWhiskerLeft (PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β) pbIso ≪≫ eInv

/-- Stage identification typed directly on `presheafCotangentAugmentedStages`. -/
private def stageEquivOfStages {E : Type u} [SmallCategory E]
    {X Y : Eᵒᵖ ⥤ CommRingCat.{u}} (ψ : X ⟶ Y) (W : Eᵒᵖ) (n : ℕ) :
    ((presheafCotangentAugmentedStages ψ).obj (op (SimplexCategory.mk n))).left.right.obj W ≃+*
      TauCeti.PolynomialResolution.stage (X.obj W)
        (@CommAlgCat.of (X.obj W) _ (Y.obj W) _ (ψ.app W).hom.toAlgebra) (n + 1) :=
  PresheafPolynomial.stageEquiv ψ W (n + 1)

/-- Degreewise ring isomorphism between the whiskered polynomial resolution stages
of `φ` and the polynomial resolution stages of `φ'`. -/
private def stageMapEquiv (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (_comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) (U : Dᵒᵖ) :
    ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.obj (F.op.obj U) ≃+*
      ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))).left.right.obj U :=
  let e1 := stageEquivOfStages φ (F.op.obj U) n
  let e2 := stageEquivOfStages φ' U n
  let m12 := TauCeti.PolynomialResolution.map
    (B := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
    (C := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
    (α.app U).hom (β.app U).hom (n + 1)
  let m21 := TauCeti.PolynomialResolution.map
    (B := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
    (C := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
    ((inv α).app U).hom ((inv β).app U).hom (n + 1)
  { toFun := fun x => e2.symm (m12 (e1 x))
    invFun := fun y => e1.symm (m21 (e2 y))
    left_inv := fun x => by
      have hα : ((inv α).app U).hom.comp (α.app U).hom = RingHom.id (A.obj (F.op.obj U)) :=
        congrArg (fun k : F.op ⋙ A ⟶ F.op ⋙ A => (k.app U).hom) (IsIso.hom_inv_id α)
      have hβ : ((inv β).app U).hom.comp (β.app U).hom = RingHom.id (B.obj (F.op.obj U)) :=
        congrArg (fun k : F.op ⋙ B ⟶ F.op ⋙ B => (k.app U).hom) (IsIso.hom_inv_id β)
      have hc := TauCeti.PolynomialResolution.map_comp
        (B := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
        (D := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
        (α.app U).hom (β.app U).hom ((inv α).app U).hom ((inv β).app U).hom (n + 1)
      show e1.symm (m21 (e2 (e2.symm (m12 (e1 x))))) = x
      rw [e2.apply_symm_apply]
      have hcomp : m21 (m12 (e1 x)) = e1 x := by
        have h1 := congrFun (congrArg DFunLike.coe hc.symm) (e1 x)
        rw [hα, hβ] at h1
        rw [TauCeti.PolynomialResolution.map_id] at h1
        exact h1
      rw [hcomp, e1.symm_apply_apply]
    right_inv := fun y => by
      have hα : (α.app U).hom.comp ((inv α).app U).hom = RingHom.id (A'.obj U) :=
        congrArg (fun k : A' ⟶ A' => (k.app U).hom) (IsIso.inv_hom_id α)
      have hβ : (β.app U).hom.comp ((inv β).app U).hom = RingHom.id (B'.obj U) :=
        congrArg (fun k : B' ⟶ B' => (k.app U).hom) (IsIso.inv_hom_id β)
      have hc := TauCeti.PolynomialResolution.map_comp
        (B := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
        (C := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
        (D := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
        ((inv α).app U).hom ((inv β).app U).hom (α.app U).hom (β.app U).hom (n + 1)
      show e2.symm (m12 (e1 (e1.symm (m21 (e2 y))))) = y
      rw [e1.apply_symm_apply]
      have hcomp : m12 (m21 (e2 y)) = e2 y := by
        have h1 := congrFun (congrArg DFunLike.coe hc.symm) (e2 y)
        rw [hα, hβ] at h1
        rw [TauCeti.PolynomialResolution.map_id] at h1
        exact h1
      rw [hcomp, e2.symm_apply_apply]
    map_mul' := fun x y => by
      show e2.symm (m12 (e1 (x * y))) = e2.symm (m12 (e1 x)) * e2.symm (m12 (e1 y))
      rw [map_mul, map_mul, map_mul]
    map_add' := fun x y => by
      show e2.symm (m12 (e1 (x + y))) = e2.symm (m12 (e1 x)) + e2.symm (m12 (e1 y))
      rw [map_add, map_add, map_add] }

/-- Compatibility of `stageMapEquiv` with restriction maps in `Dᵒᵖ`. -/
private theorem stageMapEquiv_naturality (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) {U V : Dᵒᵖ} (g : U ⟶ V)
    (x : ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.obj (F.op.obj U)) :
    stageMapEquiv F φ φ' α β comm n V
        (((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.map (F.op.map g) x) =
      ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))).left.right.map g
        (stageMapEquiv F φ φ' α β comm n U x) := by
  apply (stageEquivOfStages φ' V n).injective
  have hr1 :
      TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
        (C := @CommAlgCat.of (A.obj (F.op.obj V)) _ (B.obj (F.op.obj V)) _ (φ.app (F.op.obj V)).hom.toAlgebra)
        (A.map (F.op.map g)).hom (B.map (F.op.map g)).hom (n + 1)
        (stageEquivOfStages φ (F.op.obj U) n x) =
      stageEquivOfStages φ (F.op.obj V) n
        (((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.map (F.op.map g) x) :=
    congrFun (congrArg DFunLike.coe
      (presheafPolynomialStageEquiv_restriction φ (F.op.map g) (n + 1))) x
  have hr2 :
      TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj V) _ (B'.obj V) _ (φ'.app V).hom.toAlgebra)
        (A'.map g).hom (B'.map g).hom (n + 1)
        (stageEquivOfStages φ' U n (stageMapEquiv F φ φ' α β comm n U x)) =
      stageEquivOfStages φ' V n
        (((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))).left.right.map g
          (stageMapEquiv F φ φ' α β comm n U x)) :=
    congrFun (congrArg DFunLike.coe
      (presheafPolynomialStageEquiv_restriction φ' g (n + 1)))
      (stageMapEquiv F φ φ' α β comm n U x)
  have hα : (α.app V).hom.comp (A.map (F.op.map g)).hom =
      (A'.map g).hom.comp (α.app U).hom := by
    ext a
    exact congrArg (fun k : (F.op ⋙ A).obj U ⟶ A'.obj V => k a) (α.naturality g)
  have hβ : (β.app V).hom.comp (B.map (F.op.map g)).hom =
      (B'.map g).hom.comp (β.app U).hom := by
    ext b
    exact congrArg (fun k : (F.op ⋙ B).obj U ⟶ B'.obj V => k b) (β.naturality g)
  have hcomp1 := TauCeti.PolynomialResolution.map_comp
    (B := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
    (C := @CommAlgCat.of (A.obj (F.op.obj V)) _ (B.obj (F.op.obj V)) _ (φ.app (F.op.obj V)).hom.toAlgebra)
    (D := @CommAlgCat.of (A'.obj V) _ (B'.obj V) _ (φ'.app V).hom.toAlgebra)
    (A.map (F.op.map g)).hom (B.map (F.op.map g)).hom (α.app V).hom (β.app V).hom (n + 1)
  have hcomp2 := TauCeti.PolynomialResolution.map_comp
    (B := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
    (C := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
    (D := @CommAlgCat.of (A'.obj V) _ (B'.obj V) _ (φ'.app V).hom.toAlgebra)
    (α.app U).hom (β.app U).hom (A'.map g).hom (B'.map g).hom (n + 1)
  change (stageEquivOfStages φ' V n)
      ((stageEquivOfStages φ' V n).symm
        (TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj (F.op.obj V)) _ (B.obj (F.op.obj V)) _ (φ.app (F.op.obj V)).hom.toAlgebra)
          (C := @CommAlgCat.of (A'.obj V) _ (B'.obj V) _ (φ'.app V).hom.toAlgebra)
          (α.app V).hom (β.app V).hom (n + 1)
          (stageEquivOfStages φ (F.op.obj V) n
            (((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.map (F.op.map g) x)))) = _
  rw [RingEquiv.apply_symm_apply, ← hr1, ← hr2]
  change _ = TauCeti.PolynomialResolution.map
      (B := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
      (C := @CommAlgCat.of (A'.obj V) _ (B'.obj V) _ (φ'.app V).hom.toAlgebra)
      (A'.map g).hom (B'.map g).hom (n + 1)
    ((stageEquivOfStages φ' U n)
      ((stageEquivOfStages φ' U n).symm
        (TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
          (C := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
          (α.app U).hom (β.app U).hom (n + 1)
          (stageEquivOfStages φ (F.op.obj U) n x))))
  rw [RingEquiv.apply_symm_apply]
  have heq : TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj V) _ (B'.obj V) _ (φ'.app V).hom.toAlgebra)
        ((α.app V).hom.comp (A.map (F.op.map g)).hom)
        ((β.app V).hom.comp (B.map (F.op.map g)).hom) (n + 1) =
      TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj V) _ (B'.obj V) _ (φ'.app V).hom.toAlgebra)
        ((A'.map g).hom.comp (α.app U).hom)
        ((B'.map g).hom.comp (β.app U).hom) (n + 1) := by
    rw [hα, hβ]
  exact congrFun (congrArg DFunLike.coe (hcomp1.symm.trans (heq.trans hcomp2)))
    (stageEquivOfStages φ (F.op.obj U) n x)

/-- Compatibility of `stageMapEquiv` with the structure map from `A`/`A'`. -/
private theorem stageMapEquiv_algebraMap (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) (U : Dᵒᵖ) (a : A.obj (F.op.obj U)) :
    stageMapEquiv F φ φ' α β comm n U
        (((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.hom.app (F.op.obj U) a) =
      ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))).left.hom.app U
        (α.app U a) := by
  have hcommU : (β.app U).hom.comp (φ.app (F.op.obj U)).hom = (φ'.app U).hom.comp (α.app U).hom :=
    congrArg (fun k : F.op ⋙ A ⟶ B' => (k.app U).hom) comm
  change (PresheafPolynomial.stageEquiv φ' U (n + 1)).symm
      (TauCeti.PolynomialResolution.map (α.app U).hom (β.app U).hom (n + 1)
        (PresheafPolynomial.stageEquiv φ (F.op.obj U) (n + 1) (MvPolynomial.C a))) =
    MvPolynomial.C (α.app U a)
  rw [presheafPolynomialStageMapAuxC' φ (F.op.obj U).unop n a]
  rw [TauCeti.PolynomialResolution.map_stage_succ]
  show (PresheafPolynomial.stageEquiv φ' U (n + 1)).symm
      ((MvPolynomial.map (α.app U).hom) (MvPolynomial.rename _ (MvPolynomial.C a))) =
    MvPolynomial.C (α.app U a)
  rw [MvPolynomial.rename_C, MvPolynomial.map_C]
  exact presheafPolynomialStageMapAuxCsymm φ' U.unop n (α.app U a)

/-- Compatibility of `stageMapEquiv` with the augmentation to `B`/`B'`. -/
private theorem stageMapEquiv_aug (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) (U : Dᵒᵖ)
    (x : ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.obj (F.op.obj U)) :
    ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))).hom.right.app U
        (stageMapEquiv F φ φ' α β comm n U x) =
      β.app U
        (((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).hom.right.app (F.op.obj U) x) := by
  induction n with
  | zero =>
    have hcommU : (β.app U).hom.comp (φ.app (F.op.obj U)).hom = (φ'.app U).hom.comp (α.app U).hom :=
      congrArg (fun k : F.op ⋙ A ⟶ B' => (k.app U).hom) comm
    have haug0 : ∀ {E : Type u} [SmallCategory E] {X Y : Eᵒᵖ ⥤ CommRingCat.{u}}
        (ψ : X ⟶ Y) (W : Eᵒᵖ),
        (((presheafCotangentAugmentedStages ψ).obj (op (SimplexCategory.mk 0))).hom.right.app W).hom =
          MvPolynomial.eval₂Hom (ψ.app W).hom id := by
      intro E _ X Y ψ W
      have hε : ((presheafCotangentAugmentedStages ψ).obj (op (SimplexCategory.mk 0))).hom =
          (Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv X)
            (PresheafPolynomial.homEquiv_natural X)).toComonad.ε.app (Under.mk ψ) :=
        Comonad.simplicialResolutionAugmentation_app_zero _ _
      rw [hε]
      rfl
    have hX1 : ∀ {E : Type u} [SmallCategory E] {X Y : Eᵒᵖ ⥤ CommRingCat.{u}}
        (ψ : X ⟶ Y) (W : Eᵒᵖ) (s : Y.obj W),
        PresheafPolynomial.stageEquiv ψ W 1 (MvPolynomial.X s) = MvPolynomial.X s := by
      intro E _ X Y ψ W s
      show (MvPolynomial.renameEquiv (X.obj W)
        (PresheafPolynomial.stageEquiv ψ W 0).toEquiv).toRingEquiv (MvPolynomial.X s) = _
      simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
      erw [MvPolynomial.rename_X]
      rfl
    let m1 := TauCeti.PolynomialResolution.map
      (B := @CommAlgCat.of (A.obj (F.op.obj U)) _ (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
      (C := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
      (α.app U).hom (β.app U).hom 1
    let g1 := (PresheafPolynomial.stageEquiv φ' U 1).symm.toRingHom.comp
      (m1.comp (PresheafPolynomial.stageEquiv φ (F.op.obj U) 1).toRingHom)
    have heq : (MvPolynomial.eval₂Hom (φ'.app U).hom id).comp g1 =
        (β.app U).hom.comp (MvPolynomial.eval₂Hom (φ.app (F.op.obj U)).hom id) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        have hg1C : g1 (MvPolynomial.C a) = MvPolynomial.C (α.app U a) := by
          have h1 := presheafPolynomialStageMapAuxC' φ (F.op.obj U).unop 0 a
          have h2 := presheafPolynomialStageMapAuxCsymm φ' U.unop 0 (α.app U a)
          have hm : m1 (MvPolynomial.C a) = MvPolynomial.C (α.app U a) := by
            simp [m1, TauCeti.PolynomialResolution.map_stage_succ]
          show (PresheafPolynomial.stageEquiv φ' U 1).symm
            (m1 (PresheafPolynomial.stageEquiv φ (F.op.obj U) 1 (MvPolynomial.C a))) = _
          erw [h1, hm, h2]
          rfl
        change MvPolynomial.eval₂Hom (φ'.app U).hom id (g1 (MvPolynomial.C a)) =
          β.app U (MvPolynomial.eval₂Hom (φ.app (F.op.obj U)).hom id (MvPolynomial.C a))
        rw [hg1C]
        erw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        exact (DFunLike.congr_fun hcommU a).symm
      · intro b
        have hg1X : g1 (MvPolynomial.X b) = MvPolynomial.X (β.app U b) := by
          have h1 := hX1 φ (F.op.obj U) b
          have h2 : (PresheafPolynomial.stageEquiv φ' U 1).symm (MvPolynomial.X (β.app U b)) =
              MvPolynomial.X (β.app U b) := by
            have := hX1 φ' U (β.app U b)
            exact (PresheafPolynomial.stageEquiv φ' U 1).symm_apply_eq.mpr this.symm
          have hm : m1 (MvPolynomial.X b) = MvPolynomial.X (β.app U b) := by
            simp only [m1, TauCeti.PolynomialResolution.map_stage_succ,
              TauCeti.PolynomialResolution.map_stage_zero, RingHom.comp_apply,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            erw [MvPolynomial.rename_X, MvPolynomial.map_X]
          show (PresheafPolynomial.stageEquiv φ' U 1).symm
            (m1 (PresheafPolynomial.stageEquiv φ (F.op.obj U) 1 (MvPolynomial.X b))) = _
          erw [h1, hm, h2]
        change MvPolynomial.eval₂Hom (φ'.app U).hom id (g1 (MvPolynomial.X b)) =
          β.app U (MvPolynomial.eval₂Hom (φ.app (F.op.obj U)).hom id (MvPolynomial.X b))
        rw [hg1X]
        erw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        rfl
    have hx := DFunLike.congr_fun heq x
    rw [← haug0 φ' U, ← haug0 φ (F.op.obj U)] at hx
    exact hx
  | succ k ih =>
    let δ : SimplexCategory.mk k ⟶ SimplexCategory.mk (k + 1) :=
      SimplexCategory.δ (0 : Fin (k + 2))
    have hnatφ :
        ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk (k + 1)))).hom.right.app (F.op.obj U) x =
        ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk k))).hom.right.app (F.op.obj U)
          (((presheafCotangentAugmentedStages φ).map δ.op).left.right.app (F.op.obj U) x) := by
      have hw := Over.w ((presheafCotangentAugmentedStages φ).map δ.op)
      have := congrArg (fun m => m.right.app (F.op.obj U) x) hw
      exact this.symm
    have hnatφ' :
        ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk (k + 1)))).hom.right.app U
          (stageMapEquiv F φ φ' α β comm (k + 1) U x) =
        ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk k))).hom.right.app U
          (((presheafCotangentAugmentedStages φ').map δ.op).left.right.app U
            (stageMapEquiv F φ φ' α β comm (k + 1) U x)) := by
      have hw := Over.w ((presheafCotangentAugmentedStages φ').map δ.op)
      have := congrArg (fun m => m.right.app U (stageMapEquiv F φ φ' α β comm (k + 1) U x)) hw
      exact this.symm
    rw [hnatφ', hnatφ]
    have hsim := presheafPolynomialStageMap_simplicial φ φ' (α.app U).hom (β.app U).hom
      (congrArg (fun m : F.op ⋙ A ⟶ B' => (m.app U).hom) comm).symm δ x
    erw [← hsim]
    exact ih _

/-- The derivation underlying `stageAugmentedModuleHom`. -/
private def stageAugmentedModuleDeriv (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) :
    PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 D)
        (R := (F.op ⋙ B) ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight
          (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))).hom.right
          (forget₂ CommRingCat RingCat.{u}))).obj
        ((PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β).obj
          (PresheafCotangent.augmentedModule
            ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))))))
      (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))).left.hom :=
  let P_F := whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))
  let P' := (presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))
  let e := stageMapEquiv F φ φ' α β comm n
  { d := fun {U} =>
      AddMonoidHom.mk'
        (fun x => PresheafCotangent.generator P' U (e U x))
        (fun x y => by
          have hadd : e U (x + y) = e U x + e U y := (e U).map_add x y
          rw [hadd]
          unfold PresheafCotangent.generator
          rw [map_add, map_add]
          rfl)
    d_mul := fun {U} x y => by
      have hmul : e U (x * y) = e U x * e U y := (e U).map_mul x y
      change PresheafCotangent.generator P' U (e U (x * y)) =
        (β.app U (P_F.hom.right.app U x)) • PresheafCotangent.generator P' U (e U y) +
        (β.app U (P_F.hom.right.app U y)) • PresheafCotangent.generator P' U (e U x)
      rw [hmul]
      unfold PresheafCotangent.generator
      rw [PresheafOfModulesOfCommRing.Derivation.d_mul, map_add, map_smul, map_smul]
      have haug := stageMapEquiv_aug F φ φ' α β comm n U
      have hx := haug x
      have hy := haug y
      change (P'.hom.right.app U (e U x)) • PresheafCotangent.generator P' U (e U y) +
          (P'.hom.right.app U (e U y)) • PresheafCotangent.generator P' U (e U x) =
        (β.app U (P_F.hom.right.app U x)) • PresheafCotangent.generator P' U (e U y) +
          (β.app U (P_F.hom.right.app U y)) • PresheafCotangent.generator P' U (e U x)
      rw [hx, hy]
      rfl
    d_app := fun {U} a => by
      change PresheafCotangent.generator P' U
        (e U (((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.hom.app (F.op.obj U) a)) = 0
      rw [stageMapEquiv_algebraMap F φ φ' α β comm n U a]
      unfold PresheafCotangent.generator
      rw [PresheafOfModulesOfCommRing.Derivation'.d_app, map_zero]
      rfl
    d_map := fun {U V} g x => by
      change PresheafCotangent.generator P' V
        (e V (((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.map (F.op.map g) x)) =
        (PresheafCotangent.augmentedModule P').map g (PresheafCotangent.generator P' U (e U x))
      rw [stageMapEquiv_naturality F φ φ' α β comm n g x, PresheafCotangent.generator_map] }

/-- The degreewise morphism of augmented differential modules induced by `stageMapEquiv`. -/
private def stageAugmentedModuleHom (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) :
    PresheafCotangent.augmentedModule
        (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))) ⟶
      (PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β).obj
        (PresheafCotangent.augmentedModule
          ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n)))) :=
  let P_F := whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))
  ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
    (R := (F.op ⋙ B) ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P_F.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P_F.hom.right (forget₂ CommRingCat RingCat.{u}))).homEquiv _ _).symm
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P_F.left.hom).desc
      (stageAugmentedModuleDeriv F φ φ' α β comm n))

/-- Action of `stageAugmentedModuleHom` on generators. -/
private theorem stageAugmentedModuleHom_generator (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) (U : Dᵒᵖ)
    (x : ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.obj (F.op.obj U)) :
    (stageAugmentedModuleHom F φ φ' α β comm n).app U
        (PresheafCotangent.generator
          (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))) U x) =
      PresheafCotangent.generator
        ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))) U
        (stageMapEquiv F φ φ' α β comm n U x) := by
  let P_F := whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))
  let P' := (presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))
  let target : PresheafOfModulesOfCommRing.{u} (F.op ⋙ B) :=
    (PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β).obj (PresheafCotangent.augmentedModule P')
  let adj := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
    (R := (F.op ⋙ B) ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P_F.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P_F.hom.right (forget₂ CommRingCat RingCat.{u}))
  let D' := stageAugmentedModuleDeriv F φ φ' α β comm n
  have h := (adj.homEquiv
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P_F.left.hom)
    target).apply_symm_apply
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P_F.left.hom).desc D')
  rw [Adjunction.homEquiv_unit] at h
  have h₁ := congrArg (fun f => f.app U
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' P_F.left.hom).d x)) h
  have h₂ : ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P_F.left.hom).desc D').app U
        ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' P_F.left.hom).d x) =
      D'.d x :=
    PresheafOfModulesOfCommRing.Derivation.congr_d
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P_F.left.hom).fac D') x
  exact h₁.trans h₂

/-- The derivation underlying the inverse morphism `stageAugmentedModuleInv`. -/
private def stageAugmentedModuleInvDeriv (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) :
    PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 D)
        (R := B' ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight
          ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))).hom.right
          (forget₂ CommRingCat RingCat.{u}))).obj
        ((PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) (inv β)).obj
          (PresheafCotangent.augmentedModule
            (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))))))
      ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))).left.hom :=
  let P_F := whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))
  let P' := (presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))
  let e := stageMapEquiv F φ φ' α β comm n
  { d := fun {U} =>
      AddMonoidHom.mk'
        (fun y => PresheafCotangent.generator P_F U ((e U).symm y))
        (fun x y => by
          have hadd : (e U).symm (x + y) = (e U).symm x + (e U).symm y := (e U).symm.map_add x y
          rw [hadd]
          unfold PresheafCotangent.generator
          erw [map_add, map_add]
          rfl)
    d_mul := fun {U} x y => by
      have hmul : (e U).symm (x * y) = (e U).symm x * (e U).symm y := (e U).symm.map_mul x y
      change PresheafCotangent.generator P_F U ((e U).symm (x * y)) =
        ((inv β).app U (P'.hom.right.app U x)) • PresheafCotangent.generator P_F U ((e U).symm y) +
        ((inv β).app U (P'.hom.right.app U y)) • PresheafCotangent.generator P_F U ((e U).symm x)
      rw [hmul]
      unfold PresheafCotangent.generator
      erw [PresheafOfModulesOfCommRing.Derivation.d_mul, map_add, map_smul, map_smul]
      have haug : ∀ z, P_F.hom.right.app U ((e U).symm z) = (inv β).app U (P'.hom.right.app U z) := by
        intro z
        have hz := stageMapEquiv_aug F φ φ' α β comm n U ((e U).symm z)
        rw [(e U).apply_symm_apply] at hz
        have := congrArg ((inv β).app U) hz.symm
        have hinv : (inv β).app U (β.app U (P_F.hom.right.app U ((e U).symm z))) =
            P_F.hom.right.app U ((e U).symm z) :=
          congrArg (fun k : F.op ⋙ B ⟶ F.op ⋙ B => k.app U (P_F.hom.right.app U ((e U).symm z)))
            (IsIso.hom_inv_id β)
        exact hinv.symm.trans this
      exact congrArg₂ (· + ·)
        (congrArg (fun r => r • PresheafCotangent.generator P_F U ((e U).symm y)) (haug x))
        (congrArg (fun r => r • PresheafCotangent.generator P_F U ((e U).symm x)) (haug y))
    d_app := fun {U} a' => by
      have hval : (e U).symm (P'.left.hom.app U a') =
          P_F.left.hom.app U ((inv α).app U a') := by
        apply (e U).injective
        rw [(e U).apply_symm_apply]
        have h := stageMapEquiv_algebraMap F φ φ' α β comm n U ((inv α).app U a')
        have hα : α.app U ((inv α).app U a') = a' :=
          congrArg (fun k : A' ⟶ A' => k.app U a') (IsIso.inv_hom_id α)
        rw [hα] at h
        exact h.symm
      change PresheafCotangent.generator P_F U ((e U).symm (P'.left.hom.app U a')) = 0
      rw [hval]
      unfold PresheafCotangent.generator
      rw [PresheafOfModulesOfCommRing.Derivation'.d_app, map_zero]
      rfl
    d_map := fun {U V} g y => by
      have hnat : (e V).symm (P'.left.right.map g y) = P_F.left.right.map g ((e U).symm y) := by
        apply (e V).injective
        rw [(e V).apply_symm_apply]
        have h := stageMapEquiv_naturality F φ φ' α β comm n g ((e U).symm y)
        rw [(e U).apply_symm_apply] at h
        exact h.symm
      change PresheafCotangent.generator P_F V ((e V).symm (P'.left.right.map g y)) =
        (PresheafCotangent.augmentedModule P_F).map g (PresheafCotangent.generator P_F U ((e U).symm y))
      rw [hnat]
      exact PresheafCotangent.generator_map P_F g ((e U).symm y) }

/-- The degreewise inverse morphism of augmented differential modules induced by `stageMapEquiv.symm`. -/
private def stageAugmentedModuleInv (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) :
    PresheafCotangent.augmentedModule
        ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))) ⟶
      (PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) (inv β)).obj
        (PresheafCotangent.augmentedModule
          (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))))) :=
  let P' := (presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))
  ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
    (R := B' ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P'.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P'.hom.right (forget₂ CommRingCat RingCat.{u}))).homEquiv _ _).symm
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P'.left.hom).desc
      (stageAugmentedModuleInvDeriv F φ φ' α β comm n))

/-- Action of `stageAugmentedModuleInv` on generators. -/
private theorem stageAugmentedModuleInv_generator (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) (U : Dᵒᵖ)
    (y : ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))).left.right.obj U) :
    (stageAugmentedModuleInv F φ φ' α β comm n).app U
        (PresheafCotangent.generator
          ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))) U y) =
      PresheafCotangent.generator
        (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))) U
        ((stageMapEquiv F φ φ' α β comm n U).symm y) := by
  let P_F := whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))
  let P' := (presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))
  let target : PresheafOfModulesOfCommRing.{u} B' :=
    (PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) (inv β)).obj (PresheafCotangent.augmentedModule P_F)
  let adj := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 D)
    (R := B' ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P'.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P'.hom.right (forget₂ CommRingCat RingCat.{u}))
  let D' := stageAugmentedModuleInvDeriv F φ φ' α β comm n
  have h := (adj.homEquiv
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P'.left.hom)
    target).apply_symm_apply
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P'.left.hom).desc D')
  rw [Adjunction.homEquiv_unit] at h
  have h₁ := congrArg (fun f => f.app U
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' P'.left.hom).d y)) h
  have h₂ : ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P'.left.hom).desc D').app U
        ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' P'.left.hom).d y) =
      D'.d y :=
    PresheafOfModulesOfCommRing.Derivation.congr_d
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P'.left.hom).fac D') y
  exact h₁.trans h₂

/-- Degreewise isomorphism between the augmented differential modules of the whiskered
stage `n` of `φ` and stage `n` of `φ'`. -/
private def stageAugmentedModuleIso (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B') [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ')
    (n : ℕ) :
    PresheafCotangent.augmentedModule
        (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))) ≅
      (PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β).obj
        (PresheafCotangent.augmentedModule
          ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n)))) where
  hom := stageAugmentedModuleHom F φ φ' α β comm n
  inv := PresheafOfModulesOfCommRing.homMk
    (fun U => ModuleCat.ofHom (R := (F.op ⋙ B).obj U)
      (X := ((PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β).obj
        (PresheafCotangent.augmentedModule
          ((presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))))).obj U)
      (Y := (PresheafCotangent.augmentedModule
        (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))))).obj U)
      { toFun := fun z => (stageAugmentedModuleInv F φ φ' α β comm n).app U z
        map_add' := fun x y => ((stageAugmentedModuleInv F φ φ' α β comm n).app U).hom.map_add x y
        map_smul' := fun s z => by
          let P' := (presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))
          let P_F := whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n)))
          have hs : (inv β).app U (β.app U s) = s :=
            congrArg (fun k : F.op ⋙ B ⟶ F.op ⋙ B => k.app U s) (IsIso.hom_inv_id β)
          have h := ((stageAugmentedModuleInv F φ φ' α β comm n).app U).hom.map_smul (β.app U s) z
          have h' : (stageAugmentedModuleInv F φ φ' α β comm n).app U (HSMul.hSMul (α := B'.obj U)
              (β := (PresheafCotangent.augmentedModule P').obj U) (β.app U s) z) =
              HSMul.hSMul (α := (F.op ⋙ B).obj U) (β := (PresheafCotangent.augmentedModule P_F).obj U)
                ((inv β).app U (β.app U s)) ((stageAugmentedModuleInv F φ φ' α β comm n).app U z) := h
          exact h'.trans (congrArg (fun r => HSMul.hSMul (α := (F.op ⋙ B).obj U)
            (β := (PresheafCotangent.augmentedModule P_F).obj U) r
            ((stageAugmentedModuleInv F φ φ' α β comm n).app U z)) hs) })
    (fun {U V} g => by
      ext z
      exact PresheafOfModulesOfCommRing.naturality_apply
        (stageAugmentedModuleInv F φ φ' α β comm n) g z)
  hom_inv_id := by
    apply PresheafCotangent.augmentedModule_hom_ext
    intro U x
    have h1 := stageAugmentedModuleHom_generator F φ φ' α β comm n U x
    have h2 := stageAugmentedModuleInv_generator F φ φ' α β comm n U
      (stageMapEquiv F φ φ' α β comm n U x)
    have h3 := (stageMapEquiv F φ φ' α β comm n U).left_inv x
    exact (congrArg ((stageAugmentedModuleInv F φ φ' α β comm n).app U) h1).trans
      (h2.trans (congrArg (PresheafCotangent.generator _ U) h3))
  inv_hom_id := by
    let P' := (presheafCotangentAugmentedStages φ').obj (op (SimplexCategory.mk n))
    let f : PresheafCotangent.augmentedModule P' ⟶
        PresheafCotangent.augmentedModule P' :=
      PresheafOfModulesOfCommRing.homMk
        (fun U => ModuleCat.ofHom (R := B'.obj U)
          (X := (PresheafCotangent.augmentedModule P').obj U)
          (Y := (PresheafCotangent.augmentedModule P').obj U)
          { toFun := fun z =>
              (stageAugmentedModuleHom F φ φ' α β comm n).app U
                ((stageAugmentedModuleInv F φ φ' α β comm n).app U z)
            map_add' := fun x y => by
              erw [map_add, map_add]
              rfl
            map_smul' := fun r z => by
              have hr : β.app U ((inv β).app U r) = r :=
                congrArg (fun k : B' ⟶ B' => k.app U r) (IsIso.inv_hom_id β)
              have h1 := ((stageAugmentedModuleInv F φ φ' α β comm n).app U).hom.map_smul r z
              have h2 := ((stageAugmentedModuleHom F φ φ' α β comm n).app U).hom.map_smul
                ((inv β).app U r) ((stageAugmentedModuleInv F φ φ' α β comm n).app U z)
              have h1' : (stageAugmentedModuleInv F φ φ' α β comm n).app U (r • z) =
                  HSMul.hSMul (α := (F.op ⋙ B).obj U)
                    (β := (PresheafCotangent.augmentedModule
                      (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))))).obj U)
                    ((inv β).app U r) ((stageAugmentedModuleInv F φ φ' α β comm n).app U z) := h1
              have h2' : (stageAugmentedModuleHom F φ φ' α β comm n).app U
                    (HSMul.hSMul (α := (F.op ⋙ B).obj U)
                      (β := (PresheafCotangent.augmentedModule
                        (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))))).obj U)
                      ((inv β).app U r) ((stageAugmentedModuleInv F φ φ' α β comm n).app U z)) =
                  HSMul.hSMul (α := B'.obj U)
                    (β := (PresheafCotangent.augmentedModule P').obj U)
                    (β.app U ((inv β).app U r))
                    ((stageAugmentedModuleHom F φ φ' α β comm n).app U
                      ((stageAugmentedModuleInv F φ φ' α β comm n).app U z)) := h2
              exact (congrArg ((stageAugmentedModuleHom F φ φ' α β comm n).app U) h1').trans
                (h2'.trans (congrArg (fun k => HSMul.hSMul (α := B'.obj U)
                  (β := (PresheafCotangent.augmentedModule P').obj U) k
                  ((stageAugmentedModuleHom F φ φ' α β comm n).app U
                    ((stageAugmentedModuleInv F φ φ' α β comm n).app U z))) hr)) })
        (fun {U V} g => by
          ext z
          exact PresheafOfModulesOfCommRing.naturality_apply
            (stageAugmentedModuleHom F φ φ' α β comm n) g
            ((stageAugmentedModuleInv F φ φ' α β comm n).app U z) |> fun h =>
              (congrArg ((stageAugmentedModuleHom F φ φ' α β comm n).app V)
                (PresheafOfModulesOfCommRing.naturality_apply
                  (stageAugmentedModuleInv F φ φ' α β comm n) g z)).trans h)
    have hf : f = 𝟙 _ := by
      apply PresheafCotangent.augmentedModule_hom_ext P'
      intro U y
      change (stageAugmentedModuleHom F φ φ' α β comm n).app U
          ((stageAugmentedModuleInv F φ φ' α β comm n).app U
            (PresheafCotangent.generator P' U y)) =
        PresheafCotangent.generator P' U y
      rw [stageAugmentedModuleInv_generator, stageAugmentedModuleHom_generator]
      exact congrArg (PresheafCotangent.generator P' U)
        ((stageMapEquiv F φ φ' α β comm n U).right_inv y)
    ext U z
    exact congrArg (fun k => k.app U z) hf

end Helpers

/-- The explicit pre-scalar-cancellation comparison sends cotangent generators
to the generators of their polynomial images. -/
@[blueprint "presheaf_cotangent_simplicial_module_whisker_iso_generator"]
theorem presheafCotangentSimplicialModule_whiskerIso_generator
    {C D : Type u} [SmallCategory C] [SmallCategory D] (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B')
    [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ') :
    ∃ e :
        ((SimplicialObject.whiskering _ _).obj
          (PresheafOfModulesOfCommRing.pushforward₀ F B)).obj
          (presheafCotangentSimplicialModule φ) ≅
        presheafCotangentSimplicialModule φ' ⋙
          PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β,
      ∀ (n : ℕ) (U : Dᵒᵖ)
        (x : ((presheafCotangentAugmentedStages φ).obj
          (op (SimplexCategory.mk n))).left.right.obj (F.op.obj U)),
        (e.hom.app (op (SimplexCategory.mk n))).app U
          (PresheafCotangent.generator
            ((presheafCotangentAugmentedStages φ).obj
              (op (SimplexCategory.mk n))) (F.op.obj U) x) =
          PresheafCotangent.generator
            ((presheafCotangentAugmentedStages φ').obj
              (op (SimplexCategory.mk n))) U
            ((PresheafPolynomial.stageEquiv φ' U (n + 1)).symm
              (TauCeti.PolynomialResolution.map
                (B := @CommAlgCat.of (A.obj (F.op.obj U)) _
                  (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
                (C := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
                (α.app U).hom (β.app U).hom (n + 1)
                (PresheafPolynomial.stageEquiv φ (F.op.obj U) (n + 1) x))) := by
  let step1 :
      ((SimplicialObject.whiskering _ _).obj
          (PresheafOfModulesOfCommRing.pushforward₀ F B)).obj
          (presheafCotangentSimplicialModule φ) ≅
        presheafCotangentAugmentedStages φ ⋙ whiskerOverFunctor F φ ⋙
          PresheafCotangent.augmentedDifferentials (Functor.whiskerLeft F.op φ) :=
    Functor.isoWhiskerLeft (presheafCotangentAugmentedStages φ)
      (pushforward₀AugmentedDifferentialsIso F φ)
  let step2 :
      (presheafCotangentAugmentedStages φ ⋙ whiskerOverFunctor F φ ⋙
          PresheafCotangent.augmentedDifferentials (Functor.whiskerLeft F.op φ)) ≅
        presheafCotangentSimplicialModule φ' ⋙
          PresheafOfModulesOfCommRing.pushforward (F := 𝟭 D) β :=
    NatIso.ofComponents
      (fun Δ => match Δ with
        | op ⟨n⟩ => stageAugmentedModuleIso F φ φ' α β comm n)
      (fun {Δ₁ Δ₂} θ => by
        cases Δ₁ with | op d₁ =>
        cases Δ₂ with | op d₂ =>
        cases d₁ with | mk n₁ =>
        cases d₂ with | mk n₂ =>
        apply PresheafCotangent.augmentedModule_hom_ext
        intro U x
        show (stageAugmentedModuleHom F φ φ' α β comm n₂).app U
            ((PresheafCotangent.augmentedModuleMap
              ((whiskerOverFunctor F φ).map ((presheafCotangentAugmentedStages φ).map θ))).app U
              (PresheafCotangent.generator _ U x)) =
          (PresheafCotangent.augmentedModuleMap
            ((presheafCotangentAugmentedStages φ').map θ)).app U
            ((stageAugmentedModuleHom F φ φ' α β comm n₁).app U
              (PresheafCotangent.generator _ U x))
        have hmL := PresheafCotangent.augmentedModuleMap_generator
          (P := whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj
            (op (SimplexCategory.mk n₁))))
          (Q := whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj
            (op (SimplexCategory.mk n₂))))
          ((whiskerOverFunctor F φ).map ((presheafCotangentAugmentedStages φ).map θ)) U x
        have hgL := stageAugmentedModuleHom_generator F φ φ' α β comm n₂ U
          (((presheafCotangentAugmentedStages φ).map θ).left.right.app (F.op.obj U) x)
        have hgR := stageAugmentedModuleHom_generator F φ φ' α β comm n₁ U x
        have hmR := PresheafCotangent.augmentedModuleMap_generator
          (P := (presheafCotangentAugmentedStages φ').obj
            (op (SimplexCategory.mk n₁)))
          (Q := (presheafCotangentAugmentedStages φ').obj
            (op (SimplexCategory.mk n₂)))
          ((presheafCotangentAugmentedStages φ').map θ) U
          (stageMapEquiv F φ φ' α β comm n₁ U x)
        have hsim := presheafPolynomialStageMap_simplicial φ φ'
          (α.app U).hom (β.app U).hom
          (congrArg (fun k : F.op ⋙ A ⟶ B' => (k.app U).hom) comm).symm θ.unop x
        exact (congrArg ((stageAugmentedModuleHom F φ φ' α β comm n₂).app U) hmL).trans
          (hgL.trans ((congrArg (PresheafCotangent.generator _ U) hsim).trans
            (hmR.symm.trans (congrArg
              ((PresheafCotangent.augmentedModuleMap
                ((presheafCotangentAugmentedStages φ').map θ)).app U) hgR.symm)))))
  refine ⟨step1 ≪≫ step2, ?_⟩
  intro n U x
  have h1 :
      (step1.hom.app (op (SimplexCategory.mk n))).app U
        (PresheafCotangent.generator
          ((presheafCotangentAugmentedStages φ).obj
            (op (SimplexCategory.mk n))) (F.op.obj U) x) =
        PresheafCotangent.generator
          (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj
            (op (SimplexCategory.mk n)))) U x := by
    change ((pushforward₀AugmentedModuleIso F φ
        ((presheafCotangentAugmentedStages φ).obj
          (op (SimplexCategory.mk n)))).hom.app U)
        (PresheafCotangent.generator
          ((presheafCotangentAugmentedStages φ).obj
            (op (SimplexCategory.mk n))) (F.op.obj U) x) = _
    exact pushforward₀AugmentedModuleIso_hom_generator F φ
      ((presheafCotangentAugmentedStages φ).obj
        (op (SimplexCategory.mk n))) U x
  have h2 :
      (step2.hom.app (op (SimplexCategory.mk n))).app U
        (PresheafCotangent.generator
          (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj
            (op (SimplexCategory.mk n)))) U x) =
        PresheafCotangent.generator
          ((presheafCotangentAugmentedStages φ').obj
            (op (SimplexCategory.mk n))) U
          ((PresheafPolynomial.stageEquiv φ' U (n + 1)).symm
            (TauCeti.PolynomialResolution.map
              (B := @CommAlgCat.of (A.obj (F.op.obj U)) _
                (B.obj (F.op.obj U)) _ (φ.app (F.op.obj U)).hom.toAlgebra)
              (C := @CommAlgCat.of (A'.obj U) _ (B'.obj U) _ (φ'.app U).hom.toAlgebra)
              (α.app U).hom (β.app U).hom (n + 1)
              (PresheafPolynomial.stageEquiv φ (F.op.obj U) (n + 1) x))) := by
    change (stageAugmentedModuleHom F φ φ' α β comm n).app U
      (PresheafCotangent.generator
        (whiskerOver F φ ((presheafCotangentAugmentedStages φ).obj
          (op (SimplexCategory.mk n)))) U x) = _
    exact stageAugmentedModuleHom_generator F φ φ' α β comm n U x
  exact (congrArg ((step2.hom.app (op (SimplexCategory.mk n))).app U) h1).trans h2

/-- Step of `smooth_etale_cotangent_augmentation_locality_restriction_source`:
the presheaf cotangent simplicial module commutes with whiskering along a
functor and with isomorphisms of the source and target presheaf rings. -/
@[blueprint "presheaf_cotangent_simplicial_module_whisker_iso"]
theorem presheafCotangentSimplicialModule_whiskerIso
    {C D : Type u} [SmallCategory C] [SmallCategory D] (F : D ⥤ C)
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{u}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : F.op ⋙ A ⟶ A') (β : F.op ⋙ B ⟶ B')
    [IsIso α] [IsIso β]
    (comm : Functor.whiskerLeft F.op φ ≫ β = α ≫ φ') :
    Nonempty (((SimplicialObject.whiskering _ _).obj
        (PresheafOfModulesOfCommRing.pushforward₀ F B ⋙
          PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) (R := B') (S := F.op ⋙ B)
            β)).obj
        (presheafCotangentSimplicialModule φ) ≅
      presheafCotangentSimplicialModule φ') := by
  obtain ⟨e, _⟩ := presheafCotangentSimplicialModule_whiskerIso_generator F φ φ' α β comm
  -- Transport along β, then cancel restriction and extension of scalars.
  exact ⟨Functor.isoWhiskerRight e
      (PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) β) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (presheafCotangentSimplicialModule φ')
      (pushforwardCompPullbackIso β) ≪≫
    Functor.rightUnitor _⟩

end HodgeAtoms.Stack

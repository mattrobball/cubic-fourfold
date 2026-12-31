module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_glued
import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.linearization
import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import TauCeti.AlgebraicGeometry.Modules.Gluing
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Hironaka.Algebra.Proj.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry Polynomial

namespace HodgeAtoms.SeidelVarietyHelpers

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))

-- The open-immersion fields of `SeidelGluedData` are found by instance search.
attribute [local instance] SeidelGluedData.isOpen_k0 SeidelGluedData.isOpen_k1

private instance : Quiver.IsThin WalkingSpan := fun a b =>
  ⟨fun f g => by cases a <;> cases b <;> cases f <;> cases g <;> rfl⟩

private noncomputable def glueObj {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (j : WalkingSpan) :
    ((span G.k0.left G.k1.left).obj j).Modules :=
  letI : IsOpenImmersion G.k0.left := G.isOpen_k0
  match j with
  | .none =>
      ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj
        L.obj).restrict G.k0.left
  | .some .left =>
      (Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj L.obj
  | .some .right =>
      (Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj L.obj

private noncomputable def glueMap {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (ψ : ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj
        L.obj).restrict G.k1.left ≅
      ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj
        L.obj).restrict G.k0.left)
    {i j : WalkingSpan} (f : i ⟶ j) :
    glueObj G L j ⟶
      (Scheme.Modules.pushforward ((span G.k0.left G.k1.left).map f)).obj (glueObj G L i) :=
  letI : IsOpenImmersion G.k0.left := G.isOpen_k0
  letI : IsOpenImmersion G.k1.left := G.isOpen_k1
  match i, j, f with
  | _, _, .id j =>
      (Scheme.Modules.pushforwardId ((span G.k0.left G.k1.left).obj j)).inv.app (glueObj G L j)
  | _, _, .init .left =>
      (Scheme.Modules.restrictAdjunction G.k0.left).unit.app
        ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj L.obj)
  | _, _, .init .right =>
      (Scheme.Modules.restrictAdjunction G.k1.left).unit.app
          ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj L.obj) ≫
        (Scheme.Modules.pushforward G.k1.left).map ψ.hom

private lemma glueMap_id {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (ψ : ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj
        L.obj).restrict G.k1.left ≅
      ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj
        L.obj).restrict G.k0.left)
    (j : WalkingSpan) (V : ((span G.k0.left G.k1.left).obj j).Opens)
    (s : Γ(glueObj G L j, V)) :
    (glueObj G L j).presheaf.map
        (eqToHom (show V = (span G.k0.left G.k1.left).map (𝟙 j) ⁻¹ᵁ V by
          rw [CategoryTheory.Functor.map_id]; rfl)).op
      ((glueMap G L ψ (𝟙 j)).app V s) = s := by
  haveI : IsOpenImmersion G.k0.left := G.isOpen_k0
  haveI : IsOpenImmersion G.k1.left := G.isOpen_k1
  have h1 : (((Scheme.Modules.pushforwardId ((span G.k0.left G.k1.left).obj j)).inv.app
      (glueObj G L j)).app V) s = s := by
    rw [Scheme.Modules.pushforwardId_inv_app_app]
    rfl
  change (glueObj G L j).presheaf.map (eqToHom _).op
      ((((Scheme.Modules.pushforwardId ((span G.k0.left G.k1.left).obj j)).inv.app
        (glueObj G L j)).app V) s) = s
  rw [h1]
  show (glueObj G L j).presheaf.map (𝟙 _).op s = s
  simp only [CategoryTheory.op_id, CategoryTheory.Functor.map_id,
    CategoryTheory.ConcreteCategory.id_apply]

private lemma glueMap_comp {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (ψ : ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj
        L.obj).restrict G.k1.left ≅
      ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj
        L.obj).restrict G.k0.left)
    {i j k' : WalkingSpan} (f : i ⟶ j) (g : j ⟶ k')
    (V : ((span G.k0.left G.k1.left).obj k').Opens) (s : Γ(glueObj G L k', V)) :
    (glueObj G L i).presheaf.map
        (eqToHom (show (span G.k0.left G.k1.left).map f ⁻¹ᵁ
            (span G.k0.left G.k1.left).map g ⁻¹ᵁ V =
          (span G.k0.left G.k1.left).map (f ≫ g) ⁻¹ᵁ V by
            rw [CategoryTheory.Functor.map_comp]; rfl)).op
        ((glueMap G L ψ (f ≫ g)).app V s) =
      ((glueMap G L ψ f).app ((span G.k0.left G.k1.left).map g ⁻¹ᵁ V))
        (((glueMap G L ψ g).app V) s) := by
  haveI : IsOpenImmersion G.k0.left := G.isOpen_k0
  haveI : IsOpenImmersion G.k1.left := G.isOpen_k1
  let LY : (A1Over ⊗ Y.over).left.Modules :=
    (Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj L.obj
  cases f <;> cases g
  · show (glueObj G L i).presheaf.map (eqToHom (show
        (span G.k0.left G.k1.left).map (𝟙 i) ⁻¹ᵁ (span G.k0.left G.k1.left).map (𝟙 i) ⁻¹ᵁ V =
        (span G.k0.left G.k1.left).map (𝟙 i ≫ 𝟙 i) ⁻¹ᵁ V by
          rw [CategoryTheory.Functor.map_comp]; rfl)).op
      ((((Scheme.Modules.pushforwardId ((span G.k0.left G.k1.left).obj i)).inv.app
          (glueObj G L i)).app V) s) =
      (((Scheme.Modules.pushforwardId ((span G.k0.left G.k1.left).obj i)).inv.app
          (glueObj G L i)).app _)
        ((((Scheme.Modules.pushforwardId ((span G.k0.left G.k1.left).obj i)).inv.app
            (glueObj G L i)).app V) s)
    simp only [Scheme.Modules.pushforwardId_inv_app_app,
      CategoryTheory.ConcreteCategory.id_apply]
    show (glueObj G L _).presheaf.map (𝟙 _).op _ = _
    simp only [CategoryTheory.op_id, CategoryTheory.Functor.map_id]
    first
      | rfl
      | (exact (CategoryTheory.ConcreteCategory.id_apply _).trans
          (CategoryTheory.ConcreteCategory.id_apply _).symm)
      | (exact (CategoryTheory.ConcreteCategory.id_apply _).trans
          ((CategoryTheory.ConcreteCategory.id_apply _).trans
            (CategoryTheory.ConcreteCategory.id_apply _).symm))
      | simp
  · rename_i b
    cases b
    · show (glueObj G L WalkingSpan.zero).presheaf.map (eqToHom (show
          (span G.k0.left G.k1.left).map (𝟙 WalkingSpan.zero) ⁻¹ᵁ
            (span G.k0.left G.k1.left).map (WidePushoutShape.Hom.init WalkingPair.left) ⁻¹ᵁ V =
          (span G.k0.left G.k1.left).map
            (𝟙 WalkingSpan.zero ≫ WidePushoutShape.Hom.init WalkingPair.left) ⁻¹ᵁ V by
            rw [CategoryTheory.Functor.map_comp]; rfl)).op
        (((Scheme.Modules.restrictAdjunction G.k0.left).unit.app LY).app V s) =
        (((Scheme.Modules.pushforwardId ((span G.k0.left G.k1.left).obj
            WalkingSpan.zero)).inv.app (glueObj G L WalkingSpan.zero)).app _)
          (((Scheme.Modules.restrictAdjunction G.k0.left).unit.app LY).app V s)
      simp only [Scheme.Modules.pushforwardId_inv_app_app,
        CategoryTheory.ConcreteCategory.id_apply]
      show (glueObj G L _).presheaf.map (𝟙 _).op _ = _
      first
        | (simp only [ModuleCat.hom_id]; rfl)
        | (exact (CategoryTheory.ConcreteCategory.id_apply _).symm)
        | rfl
        | (exact (CategoryTheory.ConcreteCategory.id_apply _).trans
            (CategoryTheory.ConcreteCategory.id_apply _).symm)
        | cat_disch
        | simp
    · show (glueObj G L WalkingSpan.zero).presheaf.map (eqToHom (show
          (span G.k0.left G.k1.left).map (𝟙 WalkingSpan.zero) ⁻¹ᵁ
            (span G.k0.left G.k1.left).map (WidePushoutShape.Hom.init WalkingPair.right) ⁻¹ᵁ V =
          (span G.k0.left G.k1.left).map
            (𝟙 WalkingSpan.zero ≫ WidePushoutShape.Hom.init WalkingPair.right) ⁻¹ᵁ V by
            rw [CategoryTheory.Functor.map_comp]; rfl)).op _ = _
      change (glueObj G L WalkingSpan.zero).presheaf.map (eqToHom _).op _ =
        (((Scheme.Modules.pushforwardId ((span G.k0.left G.k1.left).obj
          WalkingSpan.zero)).inv.app (glueObj G L WalkingSpan.zero)).app _) _
      rw [Scheme.Modules.pushforwardId_inv_app_app]
      show (glueObj G L _).presheaf.map (𝟙 _).op _ = _
      first
        | (simp only [ModuleCat.hom_id]; rfl)
        | (exact (CategoryTheory.ConcreteCategory.id_apply _).symm)
        | rfl
        | (exact (CategoryTheory.ConcreteCategory.id_apply _).trans
            (CategoryTheory.ConcreteCategory.id_apply _).symm)
        | cat_disch
        | simp
  · rename_i b
    cases b
    · show (glueObj G L WalkingSpan.zero).presheaf.map (eqToHom (show
          (span G.k0.left G.k1.left).map (WidePushoutShape.Hom.init WalkingPair.left) ⁻¹ᵁ
            (span G.k0.left G.k1.left).map (𝟙 WalkingSpan.left) ⁻¹ᵁ V =
          (span G.k0.left G.k1.left).map
            (WidePushoutShape.Hom.init WalkingPair.left ≫ 𝟙 WalkingSpan.left) ⁻¹ᵁ V by
            rw [CategoryTheory.Functor.map_comp]; rfl)).op
        (((Scheme.Modules.restrictAdjunction G.k0.left).unit.app LY).app V s) =
        (((Scheme.Modules.restrictAdjunction G.k0.left).unit.app LY).app _)
          ((((Scheme.Modules.pushforwardId ((span G.k0.left G.k1.left).obj
              WalkingSpan.left)).inv.app (glueObj G L WalkingSpan.left)).app V) s)
      simp only [Scheme.Modules.pushforwardId_inv_app_app,
        CategoryTheory.ConcreteCategory.id_apply]
      show (glueObj G L _).presheaf.map (𝟙 _).op _ = _
      first
        | (simp only [ModuleCat.hom_id]; rfl)
        | (exact (CategoryTheory.ConcreteCategory.id_apply _).symm)
        | rfl
        | (exact (CategoryTheory.ConcreteCategory.id_apply _).trans
            (CategoryTheory.ConcreteCategory.id_apply _).symm)
        | cat_disch
        | simp
    · show (glueObj G L WalkingSpan.zero).presheaf.map (eqToHom (show
          (span G.k0.left G.k1.left).map (WidePushoutShape.Hom.init WalkingPair.right) ⁻¹ᵁ
            (span G.k0.left G.k1.left).map (𝟙 WalkingSpan.right) ⁻¹ᵁ V =
          (span G.k0.left G.k1.left).map
            (WidePushoutShape.Hom.init WalkingPair.right ≫ 𝟙 WalkingSpan.right) ⁻¹ᵁ V by
            rw [CategoryTheory.Functor.map_comp]; rfl)).op _ = _
      simp only [Scheme.Modules.pushforwardId_inv_app_app,
        CategoryTheory.ConcreteCategory.id_apply]
      show (glueObj G L _).presheaf.map (𝟙 _).op _ = _
      first
        | (simp only [ModuleCat.hom_id]; rfl)
        | (exact (CategoryTheory.ConcreteCategory.id_apply _).symm)
        | rfl
        | (exact (CategoryTheory.ConcreteCategory.id_apply _).trans
            (CategoryTheory.ConcreteCategory.id_apply _).symm)
        | cat_disch
        | simp

private lemma glueMap_bijective {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (ψ : ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj
        L.obj).restrict G.k1.left ≅
      ((Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj
        L.obj).restrict G.k0.left)
    {i j : WalkingSpan} (f : i ⟶ j)
    (V : ((span G.k0.left G.k1.left).obj j).Opens)
    (hV : V ≤ ((span G.k0.left G.k1.left).map f).opensRange) :
    Function.Bijective ((glueMap G L ψ f).app V) := by
  haveI : IsOpenImmersion G.k0.left := G.isOpen_k0
  haveI : IsOpenImmersion G.k1.left := G.isOpen_k1
  let LY : (A1Over ⊗ Y.over).left.Modules :=
    (Scheme.Modules.pullback (pullback.snd (A1Over).hom Y.structureMap)).obj L.obj
  cases i with
  | none =>
    cases j with
    | none =>
      cases f
      haveI : IsIso ((glueMap G L ψ (𝟙 WalkingSpan.zero)).app V) := by
        change IsIso (((Scheme.Modules.pushforwardId
            ((span G.k0.left G.k1.left).obj WalkingSpan.zero)).inv.app
          (glueObj G L WalkingSpan.zero)).app V)
        infer_instance
      exact ConcreteCategory.bijective_of_isIso _
    | some b =>
      cases f
      cases b
      · haveI : IsIso ((glueMap G L ψ (WidePushoutShape.Hom.init WalkingPair.left)).app V) :=
          Scheme.Modules.isIso_restrictAdjunction_unit_app_app G.k0.left LY hV
        exact ConcreteCategory.bijective_of_isIso _
      · haveI hIso1 : IsIso (((Scheme.Modules.restrictAdjunction G.k1.left).unit.app LY).app V) :=
          Scheme.Modules.isIso_restrictAdjunction_unit_app_app G.k1.left LY hV
        haveI hIso2 : IsIso (((Scheme.Modules.pushforward G.k1.left).map ψ.hom).app V) := by
          haveI : IsIso ((Scheme.Modules.pushforward G.k1.left).map ψ.hom) :=
            Functor.map_isIso _ ψ.hom
          exact inferInstance
        haveI hcomp : IsIso ((((Scheme.Modules.restrictAdjunction G.k1.left).unit.app LY ≫
            (Scheme.Modules.pushforward G.k1.left).map ψ.hom)).app V) := by
          change IsIso ((((Scheme.Modules.restrictAdjunction G.k1.left).unit.app LY).app V) ≫
            (((Scheme.Modules.pushforward G.k1.left).map ψ.hom).app V))
          exact IsIso.comp_isIso
        haveI : IsIso ((glueMap G L ψ (WidePushoutShape.Hom.init WalkingPair.right)).app V) :=
          hcomp
        exact ConcreteCategory.bijective_of_isIso _
  | some b =>
    cases j with
    | none => cases f
    | some b' =>
      cases b <;> cases b' <;> cases f
      · haveI : IsIso ((glueMap G L ψ (𝟙 WalkingSpan.left)).app V) := by
          change IsIso (((Scheme.Modules.pushforwardId
              ((span G.k0.left G.k1.left).obj WalkingSpan.left)).inv.app
            (glueObj G L WalkingSpan.left)).app V)
          infer_instance
        exact ConcreteCategory.bijective_of_isIso _
      · haveI : IsIso ((glueMap G L ψ (𝟙 WalkingSpan.right)).app V) := by
          change IsIso (((Scheme.Modules.pushforwardId
              ((span G.k0.left G.k1.left).obj WalkingSpan.right)).inv.app
            (glueObj G L WalkingSpan.right)).app V)
          infer_instance
        exact ConcreteCategory.bijective_of_isIso _

private def glueInvertibleSheaf (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (lin : CoherentLinearizationGeneral (G := (T₁).X) Y.structureMap L.obj) :
    ∃ LE : TauCeti.AlgebraicGeometry.InvertibleSheaf G.glued,
      Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback G.inl).obj LE ≅
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (pullback.snd (A1Over).hom Y.structureMap)).obj L) ∧
      Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback G.inr).obj LE ≅
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (pullback.snd (A1Over).hom Y.structureMap)).obj L) := by
  let pY : (A1Over ⊗ Y.over).left ⟶ Y.scheme := pullback.snd (A1Over).hom Y.structureMap
  let LY : (A1Over ⊗ Y.over).left.Modules := (Scheme.Modules.pullback pY).obj L.obj
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (A1Over ⊗ Y.over).left LY :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback pY L.obj
  let powk : (T₁).X ⟶ (T₁).X := (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-k)).hom.hom
  let pPow : ((T₁).X ⊗ Y.over).left ⟶ ((T₁).X ⊗ Y.over).left := (powk ▷ Y.over).left
  let a : ((T₁).X ⊗ Y.over).left ⟶ Y.scheme :=
    (Over.forget Sℂ).map (ModObj.smul (M := (T₁).X) (X := Y.over))
  let q : ((T₁).X ⊗ Y.over).left ⟶ Y.scheme :=
    (Over.forget Sℂ).map (snd (T₁).X Y.over)
  have hk0pY : G.k0.left ≫ pY = q := congrArg Over.Hom.left G.k0_snd
  have hk1pY : G.k1.left ≫ pY = pPow ≫ a := congrArg Over.Hom.left G.k1_snd
  have hpPowq : pPow ≫ q = q := congrArg Over.Hom.left (whiskerRight_snd powk Y.over)
  haveI : IsOpenImmersion G.k0.left := G.isOpen_k0
  haveI : IsOpenImmersion G.k1.left := G.isOpen_k1
  let e0 : LY.restrict G.k0.left ≅ (Scheme.Modules.pullback q).obj L.obj :=
    ((Scheme.Modules.restrictFunctorIsoPullback G.k0.left).app LY) ≪≫
      ((Scheme.Modules.pullbackComp G.k0.left pY).app L.obj) ≪≫
      ((Scheme.Modules.pullbackCongr hk0pY).app L.obj)
  let e1 : LY.restrict G.k1.left ≅
      (Scheme.Modules.pullback pPow).obj ((Scheme.Modules.pullback a).obj L.obj) :=
    ((Scheme.Modules.restrictFunctorIsoPullback G.k1.left).app LY) ≪≫
      ((Scheme.Modules.pullbackComp G.k1.left pY).app L.obj) ≪≫
      ((Scheme.Modules.pullbackCongr hk1pY).app L.obj) ≪≫
      ((Scheme.Modules.pullbackComp pPow a).app L.obj).symm
  let eAct : (Scheme.Modules.pullback pPow).obj ((Scheme.Modules.pullback a).obj L.obj) ≅
      (Scheme.Modules.pullback q).obj L.obj :=
    ((Scheme.Modules.pullback pPow).mapIso lin.pullbackIso) ≪≫
      ((Scheme.Modules.pullbackComp pPow q).app L.obj) ≪≫
      ((Scheme.Modules.pullbackCongr hpPowq).app L.obj)
  let ψ : LY.restrict G.k1.left ≅ LY.restrict G.k0.left := e1 ≪≫ eAct ≪≫ e0.symm
  let F : WalkingSpan ⥤ Scheme.{0} := span G.k0.left G.k1.left
  haveI hOpenF : ∀ {i j : WalkingSpan} (f : i ⟶ j), IsOpenImmersion (F.map f) := by
    intro i j f
    cases f with
    | id _ => change IsOpenImmersion (𝟙 _); infer_instance
    | init b =>
      cases b
      · exact G.isOpen_k0
      · exact G.isOpen_k1
  haveI hDirF : (F.comp Scheme.forget).IsLocallyDirected := by
    refine ⟨fun {i j m} fi fj xi xj h => ?_⟩
    cases fi <;> cases fj
    · have hEq : xi = xj := by
        change xi = xj at h
        exact h
      subst hEq
      exact ⟨_, 𝟙 _, 𝟙 _, xi, rfl, rfl⟩
    · exact ⟨WalkingSpan.zero, .init _, 𝟙 WalkingSpan.zero, xj, h.symm, rfl⟩
    · exact ⟨WalkingSpan.zero, 𝟙 WalkingSpan.zero, .init _, xi, rfl, h⟩
    · rename_i b
      cases b
      · have hinj : Function.Injective G.k0.left :=
          (inferInstance : IsOpenImmersion G.k0.left).base_open.injective
        have hEq : xi = xj := hinj h
        subst hEq
        exact ⟨WalkingSpan.zero, 𝟙 WalkingSpan.zero, 𝟙 WalkingSpan.zero, xi, rfl, rfl⟩
      · have hinj : Function.Injective G.k1.left :=
          (inferInstance : IsOpenImmersion G.k1.left).base_open.injective
        have hEq : xi = xj := hinj h
        subst hEq
        exact ⟨WalkingSpan.zero, 𝟙 WalkingSpan.zero, 𝟙 WalkingSpan.zero, xi, rfl, rfl⟩
  let D : TauCeti.ModulesGlueData F := {
    obj := glueObj G L
    map := glueMap G L ψ
    map_id := glueMap_id G L ψ
    map_comp := glueMap_comp G L ψ }
  have hD : ∀ {i j : WalkingSpan} (f : i ⟶ j), ∀ V ≤ (F.map f).opensRange,
      Function.Bijective ((D.map f).app V) := glueMap_bijective G L ψ
  let eGlue : G.glued ≅ colimit F := eqToIso G.isGlued
  let L_glued : G.glued.Modules := (Scheme.Modules.pullback eGlue.hom).obj D.glued
  have hinl_col : G.inl ≫ eGlue.hom = colimit.ι F WalkingSpan.left := by
    rw [G.isGlued_inl, Category.assoc]
    have hEq : eqToHom G.isGlued.symm ≫ eGlue.hom = 𝟙 (pushout G.k0.left G.k1.left) := by
      show eqToHom G.isGlued.symm ≫ eqToHom G.isGlued = 𝟙 _
      rw [eqToHom_trans]
      rfl
    rw [hEq, Category.comp_id]
  have hinr_col : G.inr ≫ eGlue.hom = colimit.ι F WalkingSpan.right := by
    rw [G.isGlued_inr, Category.assoc]
    have hEq : eqToHom G.isGlued.symm ≫ eGlue.hom = 𝟙 (pushout G.k0.left G.k1.left) := by
      show eqToHom G.isGlued.symm ≫ eqToHom G.isGlued = 𝟙 _
      rw [eqToHom_trans]
      rfl
    rw [hEq, Category.comp_id]
  have hL_inl : (Scheme.Modules.pullback G.inl).obj L_glued ≅ LY :=
    ((Scheme.Modules.pullbackComp G.inl eGlue.hom).app D.glued) ≪≫
      ((Scheme.Modules.pullbackCongr hinl_col).app D.glued) ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (colimit.ι F WalkingSpan.left)).symm.app D.glued) ≪≫
      (D.restrictGluedIso hD WalkingSpan.left)
  have hL_inr : (Scheme.Modules.pullback G.inr).obj L_glued ≅ LY :=
    ((Scheme.Modules.pullbackComp G.inr eGlue.hom).app D.glued) ≪≫
      ((Scheme.Modules.pullbackCongr hinr_col).app D.glued) ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (colimit.ι F WalkingSpan.right)).symm.app D.glued) ≪≫
      (D.restrictGluedIso hD WalkingSpan.right)
  have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible G.glued L_glued := by
    let 𝒰 : G.glued.OpenCover :=
      { I₀ := WalkingPair
        X := fun _ => (A1Over ⊗ Y.over).left
        f := fun b => match b with | .left => G.inl | .right => G.inr
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun x => ?_, fun b => by cases b; exact G.isOpen_inl; exact G.isOpen_inr⟩
          rcases (Set.ext_iff.mp G.range_inl_union_inr x).mpr trivial with ⟨u, hu⟩ | ⟨u, hu⟩
          · exact ⟨.left, u, hu⟩
          · exact ⟨.right, u, hu⟩ }
    exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_forall_pullback
      𝒰 L_glued).mpr (fun b => by
        cases b
        · exact TauCeti.SheafOfModules.IsInvertible.of_iso hL_inl.symm
        · exact TauCeti.SheafOfModules.IsInvertible.of_iso hL_inr.symm)
  let LE : TauCeti.AlgebraicGeometry.InvertibleSheaf G.glued := ⟨L_glued, hInv⟩
  refine ⟨LE, ⟨ObjectProperty.isoMk _ hL_inl⟩, ⟨ObjectProperty.isoMk _ hL_inr⟩⟩

private lemma isAmple_pullback_pY (Y : SmoothProjectiveComplexVariety)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hL : HodgeAtoms.IsAmple Y.scheme L) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      (pullback.snd (A1Over).hom Y.structureMap)
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)).IsAmple := by
  let pY : (A1Over ⊗ Y.over).left ⟶ Y.scheme := pullback.snd (A1Over).hom Y.structureMap
  have hProperY : IsProper Y.structureMap := have := Y.projective; inferInstance
  have hQCY : QuasiCompact Y.structureMap := inferInstance
  have hCompactS : CompactSpace Sℂ := inferInstance
  have hCompactY : CompactSpace Y.scheme :=
    ⟨by simpa using hQCY.isCompact_preimage Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsAffineHom (A1Over).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))))
  haveI : IsAffineHom pY := Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd _ _
  have hQCpY : QuasiCompact pY := inferInstance
  have hCompactA1Y : CompactSpace (A1Over ⊗ Y.over).left :=
    ⟨by simpa using hQCpY.isCompact_preimage Set.univ isOpen_univ isCompact_univ⟩
  refine ⟨hCompactA1Y, fun x => ?_⟩
  obtain ⟨n, hn, M, hM, s, hxM, hAffM⟩ := hL.exists_isAffineOpen_nonvanishingLocus (pY x)
  let M_mod : (A1Over ⊗ Y.over).left.Modules := (Scheme.Modules.pullback pY).obj M.obj
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (A1Over ⊗ Y.over).left M_mod :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback pY M.obj
  let M' : TauCeti.AlgebraicGeometry.InvertibleSheaf (A1Over ⊗ Y.over).left := ⟨M_mod, this⟩
  let s' : Γ(M_mod, ⊤) := pY.pullbackSectionsLE M.obj ⊤ ⊤ pY.preimage_top.ge s
  have hloc : M_mod.nonvanishingLocus s' = pY ⁻¹ᵁ M.obj.nonvanishingLocus s := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  refine ⟨n, hn, M', ?_, s', ?_, ?_⟩
  · change TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback pY).obj M) = _
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, hM,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow]
  · change x ∈ M_mod.nonvanishingLocus s'
    rw [hloc]
    exact hxM
  · change IsAffineOpen (M_mod.nonvanishingLocus s')
    rw [hloc]
    exact hAffM.preimage pY

private lemma isRelativelyAmple_LE (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    (LE : TauCeti.AlgebraicGeometry.InvertibleSheaf G.glued)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hL : HodgeAtoms.IsAmple Y.scheme L)
    (h0 : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback G.inl).obj LE ≅
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (pullback.snd (A1Over).hom Y.structureMap)).obj L)
    (h1 : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback G.inr).obj LE ≅
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (pullback.snd (A1Over).hom Y.structureMap)).obj L) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk LE).IsRelativelyAmple G.pi := by
  let U : Fin 2 → (TauCeti.AlgebraicGeometry.projectiveLine ℂ).Opens := fun i =>
    (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ i).opensRange
  have hU : ⨆ i, U i = ⊤ := by
    have hcov := (TauCeti.AlgebraicGeometry.projectiveLine.polynomialCover ℂ).iSup_opensRange
    refine Eq.trans ?_ hcov
    refine iSup_congr fun i => TopologicalSpace.Opens.ext ?_
    rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange,
      TauCeti.AlgebraicGeometry.projectiveLine.polynomialCover_f]
    rfl
  refine (TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top U hU).mpr
    (fun i => ?_)
  have hAmple : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      (pullback.snd (A1Over).hom Y.structureMap)
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)).IsAmple := isAmple_pullback_pY Y L hL
  have : IsAffine (A1Over).left := inferInstanceAs (IsAffine (Spec (.of ℂ[X])))
  have hRelA1 : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      (pullback.snd (A1Over).hom Y.structureMap)
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)).IsRelativelyAmple
      (pullback.fst (A1Over).hom Y.structureMap) :=
    (TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_isAmple _ _).mpr hAmple
  fin_cases i
  · change (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (G.pi ⁻¹ᵁ U 0).ι
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk LE)).IsRelativelyAmple (G.pi ∣_ U 0)
    let eU : Spec (.of ℂ[X]) ≅ (U 0).toScheme :=
      (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0).isoOpensRange
    have hpbU : IsPullback (pullback.fst (A1Over).hom Y.structureMap ≫ eU.hom) G.inl (U 0).ι G.pi := by
      refine G.isPullback_0.of_iso (.refl _) eU (.refl _) (.refl _)
        (by simp) (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
        (by simp only [Iso.refl_hom, Category.comp_id]
            exact (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0).isoOpensRange_hom_ι.symm)
        (by simp)
    have hpbRes : IsPullback (G.pi ∣_ U 0) (G.pi ⁻¹ᵁ U 0).ι (U 0).ι G.pi :=
      AlgebraicGeometry.isPullback_morphismRestrict G.pi (U 0)
    let eX : (A1Over ⊗ Y.over).left ≅ (G.pi ⁻¹ᵁ U 0).toScheme :=
      hpbU.isoIsPullback _ _ hpbRes
    have hpbInv : IsPullback eX.inv (G.pi ∣_ U 0)
        (pullback.fst (A1Over).hom Y.structureMap) eU.inv :=
      IsPullback.of_horiz_isIso ⟨by
        have h1 : (pullback.fst (A1Over).hom Y.structureMap) ≫ eU.hom =
            eX.hom ≫ (G.pi ∣_ U 0) :=
          (hpbU.isoIsPullback_hom_fst _ _ hpbRes).symm
        calc eX.inv ≫ pullback.fst (A1Over).hom Y.structureMap
            = eX.inv ≫ ((pullback.fst (A1Over).hom Y.structureMap ≫ eU.hom) ≫ eU.inv) := by
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = eX.inv ≫ ((eX.hom ≫ (G.pi ∣_ U 0)) ≫ eU.inv) := by rw [h1]
          _ = (G.pi ∣_ U 0) ≫ eU.inv := by
              rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]⟩
    have hRel := hRelA1.of_isPullback hpbInv
    have hClass0 : TauCeti.AlgebraicGeometry.LineBundleClass.pullback G.inl
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk LE) =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          (pullback.snd (A1Over).hom Y.structureMap)
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) := by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(ObjectProperty.ι _).mapIso h0⟩
    have hcomp : eX.inv ≫ G.inl = (G.pi ⁻¹ᵁ U 0).ι := by
      rw [Iso.inv_comp_eq]
      exact (hpbU.isoIsPullback_hom_snd _ _ hpbRes).symm
    have hEqClass : TauCeti.AlgebraicGeometry.LineBundleClass.pullback eX.inv
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          (pullback.snd (A1Over).hom Y.structureMap)
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback (G.pi ⁻¹ᵁ U 0).ι
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk LE) := by
      rw [← hClass0, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hcomp]
    rwa [← hEqClass]
  · change (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (G.pi ⁻¹ᵁ U 1).ι
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk LE)).IsRelativelyAmple (G.pi ∣_ U 1)
    let eU : Spec (.of ℂ[X]) ≅ (U 1).toScheme :=
      (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1).isoOpensRange
    have hpbU : IsPullback (pullback.fst (A1Over).hom Y.structureMap ≫ eU.hom) G.inr (U 1).ι G.pi := by
      refine G.isPullback_1.of_iso (.refl _) eU (.refl _) (.refl _)
        (by simp) (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
        (by simp only [Iso.refl_hom, Category.comp_id]
            exact (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 1).isoOpensRange_hom_ι.symm)
        (by simp)
    have hpbRes : IsPullback (G.pi ∣_ U 1) (G.pi ⁻¹ᵁ U 1).ι (U 1).ι G.pi :=
      AlgebraicGeometry.isPullback_morphismRestrict G.pi (U 1)
    let eX : (A1Over ⊗ Y.over).left ≅ (G.pi ⁻¹ᵁ U 1).toScheme :=
      hpbU.isoIsPullback _ _ hpbRes
    have hpbInv : IsPullback eX.inv (G.pi ∣_ U 1)
        (pullback.fst (A1Over).hom Y.structureMap) eU.inv :=
      IsPullback.of_horiz_isIso ⟨by
        have h1 : (pullback.fst (A1Over).hom Y.structureMap) ≫ eU.hom =
            eX.hom ≫ (G.pi ∣_ U 1) :=
          (hpbU.isoIsPullback_hom_fst _ _ hpbRes).symm
        calc eX.inv ≫ pullback.fst (A1Over).hom Y.structureMap
            = eX.inv ≫ ((pullback.fst (A1Over).hom Y.structureMap ≫ eU.hom) ≫ eU.inv) := by
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = eX.inv ≫ ((eX.hom ≫ (G.pi ∣_ U 1)) ≫ eU.inv) := by rw [h1]
          _ = (G.pi ∣_ U 1) ≫ eU.inv := by
              rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]⟩
    have hRel := hRelA1.of_isPullback hpbInv
    have hClass1 : TauCeti.AlgebraicGeometry.LineBundleClass.pullback G.inr
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk LE) =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          (pullback.snd (A1Over).hom Y.structureMap)
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) := by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(ObjectProperty.ι _).mapIso h1⟩
    have hcomp : eX.inv ≫ G.inr = (G.pi ⁻¹ᵁ U 1).ι := by
      rw [Iso.inv_comp_eq]
      exact (hpbU.isoIsPullback_hom_snd _ _ hpbRes).symm
    have hEqClass : TauCeti.AlgebraicGeometry.LineBundleClass.pullback eX.inv
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          (pullback.snd (A1Over).hom Y.structureMap)
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback (G.pi ⁻¹ᵁ U 1).ι
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk LE) := by
      rw [← hClass1, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hcomp]
    rwa [← hEqClass]

private noncomputable def symProjIsoMvProj (m : ℕ) :
    Over.mk (TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin m → ℂ)) ≅
      Over.mk (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin m) ℂ)) := by
  let b := Pi.basisFun ℂ (Fin m)
  let eAlg : SymmetricAlgebra ℂ (Fin m → ℂ) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    SymmetricAlgebra.equivMvPolynomial b
  let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin m → ℂ) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin m) ℂ :=
    ⟨eAlg.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ (Fin m → ℂ) b _ _).2 h⟩
  let g : MvPolynomial.homogeneousSubmodule (Fin m) ℂ →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin m → ℂ) :=
    ⟨eAlg.symm.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ (Fin m → ℂ) b _ _).1
        (by simpa [eAlg, ← MvPolynomial.mem_homogeneousSubmodule] using h)⟩
  refine Over.isoMk
    (Proj.mapIso f g eAlg.apply_symm_apply eAlg.symm_apply_apply).symm ?_
  rw [Iso.symm_hom,
    Proj.mapIso_inv f g eAlg.apply_symm_apply eAlg.symm_apply_apply,
    TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
  exact Proj.map_toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin m) ℂ) g _
    (fun r => Subtype.ext (by
      simp only [GradedRingHom.gradedZeroRingHom]
      show eAlg.symm (algebraMap ℂ (MvPolynomial (Fin m) ℂ) r) =
        algebraMap ℂ (SymmetricAlgebra ℂ (Fin m → ℂ)) r
      exact eAlg.symm.commutes r))

private noncomputable def mvProjIsoProjectiveSpace (m : ℕ) :
    Over.mk (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin m) ℂ)) ≅
      Over.mk (ProjectiveSpace.toBase (Fin m) Sℂ) := by
  let R := ULift.{0, 0} ℤ
  let a : R →+* ℂ := RingHom.comp (Int.castRingHom ℂ) (ULift.ringEquiv.toRingHom)
  let hR : IsTerminal (Spec (.of R)) := specULiftZIsTerminal
  let t : Spec (.of R) ≅ ⊤_ Scheme := hR.uniqueUpToIso terminalIsTerminal
  let h := @Proj.isPullback_projMap (Fin m) R _ ℂ _ a.toAlgebra
  let h' := h.of_iso
    (P' := Proj (MvPolynomial.homogeneousSubmodule (Fin m) ℂ))
    (X' := Spec (.of ℂ))
    (Y' := Proj (MvPolynomial.homogeneousSubmodule (Fin m) R))
    (Z' := ⊤_ Scheme)
    (fst' := Proj.projToSpec (Fin m) ℂ)
    (snd' := @Proj.projMap (Fin m) R _ ℂ _ a.toAlgebra)
    (f' := terminal.from (Spec (.of ℂ)))
    (g' := terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin m) R)))
    (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin m) ℂ)))
    (Iso.refl (Spec (.of ℂ)))
    (Iso.refl (Proj (MvPolynomial.homogeneousSubmodule (Fin m) R))) t
    (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
  refine Over.isoMk h'.isoPullback ?_
  rw [Proj.toSpecCoeff_def]
  change h'.isoPullback.hom ≫
      pullback.fst (terminal.from (Spec (.of ℂ)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin m) R))) = _
  rw [h'.isoPullback_hom_fst]
  rfl

private noncomputable def gluedAmpleSheaf (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf G.glued :=
  Classical.choose (glueInvertibleSheaf k Y G (ampleLinearizedSheaf Y) (ampleLinearization Y))

private lemma gluedAmpleSheaf_spec (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y) :
    Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback G.inl).obj
        (gluedAmpleSheaf k Y G) ≅
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (pullback.snd (A1Over).hom Y.structureMap)).obj (ampleLinearizedSheaf Y)) ∧
    Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback G.inr).obj
        (gluedAmpleSheaf k Y G) ≅
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (pullback.snd (A1Over).hom Y.structureMap)).obj (ampleLinearizedSheaf Y)) :=
  Classical.choose_spec
    (glueInvertibleSheaf k Y G (ampleLinearizedSheaf Y) (ampleLinearization Y))

private noncomputable def gluedEmbDim (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    [G.glued.Over Sℂ] [G.glued.IsProjectiveOver ℂ] : ℕ :=
  Classical.choose
    (Scheme.IsProjectiveOver.exists_isClosedImmersion_pi ℂ (X := G.glued))

private noncomputable def gluedEmb (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    [G.glued.Over Sℂ] [G.glued.IsProjectiveOver ℂ] :
    G.glued ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ
      (Fin (gluedEmbDim k Y G + 2) → ℂ)) :=
  Classical.choose (Classical.choose_spec
    (Scheme.IsProjectiveOver.exists_isClosedImmersion_pi ℂ (X := G.glued)))

private lemma gluedEmb_isClosedImmersion (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    [G.glued.Over Sℂ] [G.glued.IsProjectiveOver ℂ] :
    IsClosedImmersion (gluedEmb k Y G) :=
  (Classical.choose_spec (Classical.choose_spec
    (Scheme.IsProjectiveOver.exists_isClosedImmersion_pi ℂ (X := G.glued)))).1

private lemma gluedEmb_isOver (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y)
    [G.glued.Over Sℂ] [G.glued.IsProjectiveOver ℂ] :
    (gluedEmb k Y G).IsOver Sℂ :=
  (Classical.choose_spec (Classical.choose_spec
    (Scheme.IsProjectiveOver.exists_isClosedImmersion_pi ℂ (X := G.glued)))).2

/-- Package the glued scheme `E_k(Y)` as a `SmoothProjectiveComplexVariety`. -/
def seidelSmoothProjective (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y) :
    SmoothProjectiveComplexVariety := by
  have hRelPi : (TauCeti.AlgebraicGeometry.LineBundleClass.mk
      (gluedAmpleSheaf k Y G)).IsRelativelyAmple G.pi := by
    obtain ⟨h0⟩ := (gluedAmpleSheaf_spec k Y G).1
    obtain ⟨h1⟩ := (gluedAmpleSheaf_spec k Y G).2
    exact isRelativelyAmple_LE k Y G (gluedAmpleSheaf k Y G) (ampleLinearizedSheaf Y)
      (ampleLinearizedSheaf_isAmple Y) h0 h1
  letI : G.glued.Over Sℂ := ⟨eqToHom G.gluedOver_left.symm ≫ G.gluedOver.hom⟩
  haveI : G.pi.IsOver Sℂ := ⟨G.pi_over⟩
  haveI : IsProper G.pi := G.isProper_pi
  haveI hProjGlued : G.glued.IsProjectiveOver ℂ :=
    Scheme.IsProjectiveOver.of_isRelativelyAmple ℂ G.pi hRelPi
  let n := gluedEmbDim k Y G
  let f := gluedEmb k Y G
  have hfClosed : IsClosedImmersion f := gluedEmb_isClosedImmersion k Y G
  have hfOver : f.IsOver Sℂ := gluedEmb_isOver k Y G
  let eAmb : Over.mk (TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin (n + 2) → ℂ)) ≅
      Over.mk (ProjectiveSpace.toBase (Fin (n + 2)) Sℂ) :=
    symProjIsoMvProj (n + 2) ≪≫ mvProjIsoProjectiveSpace (n + 2)
  let pres : ProjectiveSpace.Presentation (G.glued ↘ Sℂ) :=
    { ambientDimension := n + 1
      immersion := f ≫ eAmb.hom.left
      isClosedImmersion := have := hfClosed; inferInstance
      immersion_toBase := by
        show (f ≫ eAmb.hom.left) ≫ ProjectiveSpace.toBase (Fin (n + 2)) Sℂ = _
        have hw := Over.w eAmb.hom
        simp only [Over.mk_hom] at hw
        rw [Category.assoc, hw, ← TauCeti.SymmetricAlgebra.over_eq_projToSpec]
        exact hfOver.comp_over }
  have hIsProjGlued : AlgebraicGeometry.IsProjective (G.glued ↘ Sℂ) := ⟨⟨pres⟩⟩
  have hIsProjOver : AlgebraicGeometry.IsProjective G.gluedOver.hom := by
    have hEq : G.gluedOver.hom = eqToHom G.gluedOver_left ≫ (G.glued ↘ Sℂ) := by
      change G.gluedOver.hom = eqToHom G.gluedOver_left ≫ (eqToHom G.gluedOver_left.symm ≫ G.gluedOver.hom)
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hEq]
    have : IsClosedImmersion (eqToHom G.gluedOver_left) := inferInstance
    exact ⟨⟨{
      ambientDimension := n + 1
      immersion := eqToHom G.gluedOver_left ≫ pres.immersion
      isClosedImmersion := inferInstance
      immersion_toBase := by rw [Category.assoc, pres.immersion_toBase] }⟩⟩
  have hInt : AlgebraicGeometry.IsIntegral G.gluedOver.left := by
    rw [G.gluedOver_left]
    exact G.isIntegral_glued
  exact
    { scheme := G.gluedOver.left
      isIntegral := hInt
      structureMap := G.gluedOver.hom
      smooth := G.smooth_glued
      projective := hIsProjOver }

/-- The projective variety `E_k(Y)` lies over `ℂ` as the glued scheme does. -/
theorem seidelSmoothProjective_over (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X Y.over] (G : SeidelGluedData k Y) :
    (seidelSmoothProjective k Y G).over = G.gluedOver := by
  rfl

end HodgeAtoms.SeidelVarietyHelpers

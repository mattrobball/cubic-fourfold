module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.AlgebraicGeometry.AffineSpace.Ring
import TauCeti.AlgebraicGeometry.Cone.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.AlgebraicGeometry.RelativeSpec.Contraction
import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open MonoidalCategory

universe u

namespace HodgeAtoms.Stack

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- Restriction in the presheaf of module morphisms over schemes over `U`, written with the
pullback composition isomorphisms of modules. -/
theorem modulePresheafHom_map {U : Scheme.{u}} (M N : U.Modules) {T T' : Over U} (w : T' ⟶ T)
    (m : (Scheme.Modules.pullback T.hom).obj M ⟶ (Scheme.Modules.pullback T.hom).obj N) :
    ((LinearForms M N).map w.op m :
        (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N) =
      (Scheme.Modules.pullbackCongr (Over.w w)).inv.app M ≫
        (Scheme.Modules.pullbackComp w.left T.hom).inv.app M ≫
          (Scheme.Modules.pullback w.left).map m ≫
            (Scheme.Modules.pullbackComp w.left T.hom).hom.app N ≫
              (Scheme.Modules.pullbackCongr (Over.w w)).hom.app N := by
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
    (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor) m w.left T'.hom T'.hom
      (Over.w w) (Over.w w) = _
  unfold Pseudofunctor.LocallyDiscreteOpToCat.pullHom
  rw [TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_mapComp'_hom_toNatTrans_app
      T.hom w.left T'.hom (Over.w w),
    TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_mapComp'_inv_toNatTrans_app
      T.hom w.left T'.hom (Over.w w)]
  rfl

/-- Restriction of morphisms of pulled-back modules is additive. -/
theorem modulePresheafHom_map_add {U : Scheme.{u}} (M N : U.Modules) {T T' : Over U}
    (w : T' ⟶ T)
    (s t : (Scheme.Modules.pullback T.hom).obj M ⟶ (Scheme.Modules.pullback T.hom).obj N) :
    (show (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N from
        (LinearForms M N).map w.op (s + t)) =
      (show (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N from
          (LinearForms M N).map w.op s) +
        (show (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N from
          (LinearForms M N).map w.op t) := by
  have key : ((Scheme.Modules.pullbackCongr (Over.w w)).inv.app M ≫
        (Scheme.Modules.pullbackComp w.left T.hom).inv.app M ≫
          (Scheme.Modules.pullback w.left).map (s + t) ≫
            (Scheme.Modules.pullbackComp w.left T.hom).hom.app N ≫
              (Scheme.Modules.pullbackCongr (Over.w w)).hom.app N : (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N) =
      ((Scheme.Modules.pullbackCongr (Over.w w)).inv.app M ≫
        (Scheme.Modules.pullbackComp w.left T.hom).inv.app M ≫
          (Scheme.Modules.pullback w.left).map s ≫
            (Scheme.Modules.pullbackComp w.left T.hom).hom.app N ≫
              (Scheme.Modules.pullbackCongr (Over.w w)).hom.app N) +
      ((Scheme.Modules.pullbackCongr (Over.w w)).inv.app M ≫
        (Scheme.Modules.pullbackComp w.left T.hom).inv.app M ≫
          (Scheme.Modules.pullback w.left).map t ≫
            (Scheme.Modules.pullbackComp w.left T.hom).hom.app N ≫
              (Scheme.Modules.pullbackCongr (Over.w w)).hom.app N) := by
    rw [Functor.map_add]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
  exact ((modulePresheafHom_map M N w (s + t)).trans key).trans (congrArg₂
    (fun y z : (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N => y + z)
    (modulePresheafHom_map M N w s).symm (modulePresheafHom_map M N w t).symm)

/-- Restriction of morphisms of pulled-back modules commutes with multiplication by functions. -/
theorem modulePresheafHom_map_smul {U : Scheme.{u}} (M N : U.Modules) {T T' : Over U}
    (w : T' ⟶ T)
    (s : (Scheme.Modules.pullback T.hom).obj M ⟶ (Scheme.Modules.pullback T.hom).obj N)
    (r : Γ(T.left, ⊤)) :
    (show (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N from
        (LinearForms M N).map w.op (s ≫ Scheme.Modules.globalSectionsSmul _ r)) =
      (show (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N from
          (LinearForms M N).map w.op s) ≫
        Scheme.Modules.globalSectionsSmul _ (w.left.appTop r) := by
  have key : ((Scheme.Modules.pullbackCongr (Over.w w)).inv.app M ≫
        (Scheme.Modules.pullbackComp w.left T.hom).inv.app M ≫
          (Scheme.Modules.pullback w.left).map (s ≫ Scheme.Modules.globalSectionsSmul _ r) ≫
            (Scheme.Modules.pullbackComp w.left T.hom).hom.app N ≫
              (Scheme.Modules.pullbackCongr (Over.w w)).hom.app N : (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N) =
      ((Scheme.Modules.pullbackCongr (Over.w w)).inv.app M ≫
        (Scheme.Modules.pullbackComp w.left T.hom).inv.app M ≫
          (Scheme.Modules.pullback w.left).map s ≫
            (Scheme.Modules.pullbackComp w.left T.hom).hom.app N ≫
              (Scheme.Modules.pullbackCongr (Over.w w)).hom.app N) ≫
      Scheme.Modules.globalSectionsSmul _ (w.left.appTop r) := by
    rw [Functor.map_comp, Scheme.Modules.pullback_map_globalSectionsSmul]
    simp only [Category.assoc, Scheme.Modules.globalSectionsSmul_naturality,
      Scheme.Modules.globalSectionsSmul_naturality_assoc]
  exact ((modulePresheafHom_map M N w _).trans key).trans (congrArg
    (fun y : (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N => y ≫ Scheme.Modules.globalSectionsSmul _ (w.left.appTop r))
    (modulePresheafHom_map M N w s).symm)

/-- Restriction of morphisms of pulled-back modules commutes with precomposition. -/
theorem modulePresheafHom_map_precomp {U : Scheme.{u}} {M M' : U.Modules} (N : U.Modules)
    (m : M ⟶ M') {T T' : Over U} (w : T' ⟶ T)
    (x : (Scheme.Modules.pullback T.hom).obj M' ⟶ (Scheme.Modules.pullback T.hom).obj N) :
    (show (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N from
        (LinearForms M N).map w.op ((Scheme.Modules.pullback T.hom).map m ≫ x)) =
      (Scheme.Modules.pullback T'.hom).map m ≫
        (show (Scheme.Modules.pullback T'.hom).obj M' ⟶ (Scheme.Modules.pullback T'.hom).obj N from
          (LinearForms M' N).map w.op x) := by
  have key : ((Scheme.Modules.pullbackCongr (Over.w w)).inv.app M ≫
        (Scheme.Modules.pullbackComp w.left T.hom).inv.app M ≫
          (Scheme.Modules.pullback w.left).map ((Scheme.Modules.pullback T.hom).map m ≫ x) ≫
            (Scheme.Modules.pullbackComp w.left T.hom).hom.app N ≫
              (Scheme.Modules.pullbackCongr (Over.w w)).hom.app N : (Scheme.Modules.pullback T'.hom).obj M ⟶ (Scheme.Modules.pullback T'.hom).obj N) =
      (Scheme.Modules.pullback T'.hom).map m ≫
      ((Scheme.Modules.pullbackCongr (Over.w w)).inv.app M' ≫
        (Scheme.Modules.pullbackComp w.left T.hom).inv.app M' ≫
          (Scheme.Modules.pullback w.left).map x ≫
            (Scheme.Modules.pullbackComp w.left T.hom).hom.app N ≫
              (Scheme.Modules.pullbackCongr (Over.w w)).hom.app N) := by
    have h1 := (Scheme.Modules.pullbackCongr (Over.w w)).inv.naturality m
    have h2 := (Scheme.Modules.pullbackComp w.left T.hom).inv.naturality m
    dsimp only [Functor.comp_map] at h2
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2]
  exact ((modulePresheafHom_map M N w _).trans key).trans (congrArg
    (fun y : (Scheme.Modules.pullback T'.hom).obj M' ⟶ (Scheme.Modules.pullback T'.hom).obj N =>
      (Scheme.Modules.pullback T'.hom).map m ≫ y)
    (modulePresheafHom_map M' N w x).symm)

/-- Naturality, in the test scheme, of the linear form of a point of the relative spectrum of
the symmetric algebra of a quasicoherent sheaf. -/
theorem relativeSpecLinearForm_comp {U : Scheme.{u}} (M : QuasicoherentSheaf U) {T T' : Over U}
    (w : T' ⟶ T)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj M))))
    {s : T' ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj M)))}
    (hs : s = w ≫ t) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv M T' s ≫
        (Scheme.Modules.pullbackObjUnitIso T'.hom).inv =
      (LinearForms M.obj (UnitModule U)).map w.op
        (relativeSpecSymmetricAlgebraPullbackHomEquiv M T t ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) := by
  subst hs
  refine Eq.trans ?_ (modulePresheafHom_map M.obj (UnitModule U) w _).symm
  have hw := relativeSpecSymmetricAlgebraPullbackHomEquiv_comp M w t
  refine (congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso T'.hom).inv) hw).trans ?_
  have hu : (Scheme.Modules.pullbackObjUnitIso w.left).hom ≫
        (Scheme.Modules.pullbackObjUnitIso T'.hom).inv =
      (Scheme.Modules.pullback w.left).map (Scheme.Modules.pullbackObjUnitIso T.hom).inv ≫
        (Scheme.Modules.pullbackComp w.left T.hom).hom.app (UnitModule U) ≫
          (Scheme.Modules.pullbackCongr (Over.w w)).hom.app (UnitModule U) := by
    apply (Iso.eq_inv_comp _).1
    have key := Scheme.Modules.pullbackObjUnitIso_inv_comp_congr w.left T.hom (Over.w w)
    exact key.symm
  erw [Functor.map_comp]
  simp only [Category.assoc]
  erw [← hu]

section

variable {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]

/-- The degree-one linear form of a point of the normal cone: map the point to the normal
sheaf and take the linear functional on the conormal sheaf. -/
def normalConeDegreeOneForm (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) :
    (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶ UnitModule T.left :=
  relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
    (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)

/-- Unfolding equation of `normalConeDegreeOneForm`. -/
theorem normalConeDegreeOneForm_def (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) :
    normalConeDegreeOneForm i T c =
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
        (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) := by
  rfl

/-- The canonical degree-one map from points of the normal cone to linear forms on the
conormal sheaf, with values in the unit module of the test scheme pulled back from `U`. -/
def normalConeCanonicalDegreeOne :
    yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U) where
  app T := TypeCat.ofHom fun c =>
    normalConeDegreeOneForm i T.unop c ≫ (Scheme.Modules.pullbackObjUnitIso T.unop.hom).inv
  naturality X Y φ := by
    ext c
    obtain ⟨T⟩ := X
    obtain ⟨T'⟩ := Y
    obtain ⟨w, rfl⟩ : ∃ w : T' ⟶ T, φ = w.op := ⟨φ.unop, rfl⟩
    change normalConeDegreeOneForm i T' (w ≫ c) ≫
        (Scheme.Modules.pullbackObjUnitIso T'.hom).inv =
      (LinearForms i.conormal.obj (UnitModule U)).map w.op
        (normalConeDegreeOneForm i T c ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
    rw [normalConeDegreeOneForm_def, normalConeDegreeOneForm_def]
    exact relativeSpecLinearForm_comp i.conormal w
      (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)
      ((Category.assoc _ _ _))

/-- Value of the canonical degree-one map at a point. -/
theorem normalConeCanonicalDegreeOne_app (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) :
    (normalConeCanonicalDegreeOne i).app (op T) c =
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
        (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv := by
  rfl

/-- A point of the normal cone is determined by its degree-one linear form. -/
theorem normalConeCanonicalDegreeOne_injective (T : Over U) :
    Function.Injective ((normalConeCanonicalDegreeOne i).app (op T)) := by
  intro c₁ c₂ h
  have h' : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
        (c₁ ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
        (c₂ ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) :=
    (cancel_mono (Scheme.Modules.pullbackObjUnitIso T.hom).inv).1 h
  have h'' := (relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T).injective h'
  have : Mono ((MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) := by
    have := GradedQuasicoherentAlgebra.mono_relativeSpec_map_toQuasicoherentAlgebra_map
      i.symmetricAlgebraToNormalConeAlgebra
      (fun n _ => i.epi_symmetricAlgebraToNormalConeAlgebra_hom n)
    rw [i.normalConeToNormalSheafOver_def]
    exact this
  exact (cancel_mono ((MorphismProperty.Over.forget _ _ U).map
    i.normalConeToNormalSheafOver)).1 h''

/-- The normal cone has a vertex and an affine-line scaling which act on degree-one linear
forms by zero and by multiplication. -/
theorem normalConeCanonicalDegreeOne_vertex_scaling :
    ∃ (vertex : Over.mk (𝟙 U) ⟶ Over.mk i.normalConeToBase)
      (γ : Over.mk (𝔸(PUnit.{u + 1}; U) ↘ U) ⨯ (Over.mk i.normalConeToBase) ⟶
        Over.mk i.normalConeToBase),
      (∀ (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) (r : Γ(T.left, ⊤)),
        (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
            (Scheme.Modules.pullback T.hom).obj (UnitModule U) from
          (normalConeCanonicalDegreeOne i).app (op T) (prod.lift
            (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r))
              (AffineSpace.homOfVector_over _ _)) c ≫ γ)) =
          (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
              (Scheme.Modules.pullback T.hom).obj (UnitModule U) from
            (normalConeCanonicalDegreeOne i).app (op T) c) ≫
            Scheme.Modules.globalSectionsSmul _ r) ∧
      (show (Scheme.Modules.pullback (Over.mk (𝟙 U)).hom).obj i.conormal.obj ⟶
          (Scheme.Modules.pullback (Over.mk (𝟙 U)).hom).obj (UnitModule U) from
        (normalConeCanonicalDegreeOne i).app (op (Over.mk (𝟙 U))) vertex) = 0 := by
  let A := i.normalConeAlgebra
  have : IsIso A.obj.toMon.one := i.isIso_one_normalConeAlgebra
  have hscale : ∀ (T : Over U) (a : T ⟶ 𝔸(PUnit.{u + 1}; U).asOver U)
      (c : T ⟶ (MorphismProperty.Over.forget _ _ U).obj i.normalConeOver),
      normalConeDegreeOneForm i T (CartesianMonoidalCategory.lift a c ≫
          gradedRelativeSpecSMul A) =
        normalConeDegreeOneForm i T c ≫ Scheme.Modules.globalSectionsSmul _
          (AffineSpace.homAsOverEquiv T a .unit) := by
    intro T a c
    have hmod : gradedRelativeSpecSMul A ≫
          (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver =
        (𝔸(PUnit.{u + 1}; U).asOver U ◁
            (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
          relativeSpecSymmetricAlgebraSMul i.conormal := by
      rw [i.normalConeToNormalSheafOver_def]
      have hf : IsModHom (𝔸(PUnit.{u + 1}; U).asOver U)
          ((MorphismProperty.Over.forget _ _ U).map ((relativeSpec U).map
            (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
              i.symmetricAlgebraToNormalConeAlgebra).op)) := inferInstance
      have h := hf.smul_hom
      dsimp only [selfLeftAction_actionHomRight, selfLeftAction_actionObj] at h
      rw [smul_gradedRelativeSpec, smul_gradedRelativeSpec,
        gradedRelativeSpecSMul_gradedSymmetricAlgebra] at h
      exact h
    change relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
          ((CartesianMonoidalCategory.lift a c ≫ gradedRelativeSpecSMul A) ≫
            (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
            (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
          Scheme.Modules.globalSectionsSmul _ (AffineSpace.homAsOverEquiv T a .unit)
    have h2 : (CartesianMonoidalCategory.lift a c ≫ gradedRelativeSpecSMul A) ≫
          (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver =
        CartesianMonoidalCategory.lift a (c ≫
            (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
          relativeSpecSymmetricAlgebraSMul i.conormal := by
      exact (Category.assoc _ _ _).trans ((congrArg _ hmod).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (CartesianMonoidalCategory.lift_whiskerLeft _ _ _))))
    exact (congrArg (relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T) h2).trans
      (relativeSpecSymmetricAlgebraPullbackHomEquiv_lift_comp_smul i.conormal a _)
  let vertex : Over.mk (𝟙 U) ⟶ Over.mk i.normalConeToBase :=
    CartesianMonoidalCategory.toUnit _ ≫ gradedRelativeSpecVertex A
  let γ : Over.mk (𝔸(PUnit.{u + 1}; U) ↘ U) ⨯ (Over.mk i.normalConeToBase) ⟶
      Over.mk i.normalConeToBase :=
    CartesianMonoidalCategory.lift (C := Over U) (X := 𝔸(PUnit.{u + 1}; U).asOver U)
      prod.fst prod.snd ≫ gradedRelativeSpecSMul A
  refine ⟨vertex, γ, ?_, ?_⟩
  · intro T c r
    let a : T ⟶ 𝔸(PUnit.{u + 1}; U).asOver U :=
      Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r))
        (AffineSpace.homOfVector_over _ _)
    have ha : AffineSpace.homAsOverEquiv T a .unit = r := by
      rw [AffineSpace.homAsOverEquiv_apply]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hγ : prod.lift (C := Over U) (X := 𝔸(PUnit.{u + 1}; U).asOver U) a c ≫ γ =
        CartesianMonoidalCategory.lift a c ≫ gradedRelativeSpecSMul A := by
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ gradedRelativeSpecSMul A)
        ((CartesianMonoidalCategory.comp_lift _ _ _).trans
          (congrArg₂ CartesianMonoidalCategory.lift (prod.lift_fst a c) (prod.lift_snd a c))))
    change normalConeDegreeOneForm i T (prod.lift a c ≫ γ) ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv =
      (normalConeDegreeOneForm i T c ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ≫ _
    rw [hγ]
    refine (congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv)
      (hscale T a c)).trans ?_
    rw [ha]
    exact (Category.assoc _ _ _).trans ((congrArg (normalConeDegreeOneForm i T c ≫ ·)
      (Scheme.Modules.globalSectionsSmul_naturality _ r)).trans (Category.assoc _ _ _).symm)
  · let T := Over.mk (𝟙 U)
    let a : T ⟶ 𝔸(PUnit.{u + 1}; U).asOver U := (AffineSpace.homAsOverEquiv T).symm 0
    have ha : AffineSpace.homAsOverEquiv T a .unit = 0 := by
      simp only [a, Equiv.apply_symm_apply, Pi.zero_apply]
    have hfix : CartesianMonoidalCategory.lift a vertex ≫ gradedRelativeSpecSMul A = vertex :=
      lift_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecSMul A a
    have h0 : normalConeDegreeOneForm i T vertex = 0 := by
      refine ((congrArg (normalConeDegreeOneForm i T) hfix).symm.trans
        (hscale T a vertex)).trans ?_
      rw [ha, Scheme.Modules.globalSectionsSmul_zero]
      exact comp_zero
    change normalConeDegreeOneForm i T vertex ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv = 0
    rw [h0, zero_comp]

end

end HodgeAtoms.Stack

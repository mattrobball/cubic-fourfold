module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.DFinsupp.Small
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.SimpleModule.Basic

public noncomputable section

open CategoryTheory Opposite
open HodgeAtoms.Stack.PresheafPolynomial

namespace HodgeAtoms.Stack

universe w


/-- The presheaf stage identifications carry the simplicial face of the augmented
polynomial resolution of `φ` to the counit face of the standard polynomial
resolution of the evaluated algebras. -/
theorem presheafPolynomialStageEquiv_face {C : Type w} [SmallCategory C]
    {A B : Cᵒᵖ ⥤ CommRingCat.{w}} (φ : A ⟶ B) {V : C}
    (k : ℕ) (i : Fin (k + 2))
    (y : (((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
        (op (SimplexCategory.mk (k + 1)))).right.obj (op V)) :
    PresheafPolynomial.stageEquiv φ (op V) (k + 1)
        (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map
          (SimplexCategory.δ i).op).right.app (op V)) y) =
      TauCeti.PolynomialResolution.face
        (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
        (k + 1) i
        (PresheafPolynomial.stageEquiv φ (op V) (k + 2) y) := by
  -- The stage identifications fix coefficients.
  have heC : ∀ (n : ℕ) (a : ↥(A.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) (n + 1) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro n a
    induction n with
    | zero =>
      show (MvPolynomial.renameEquiv (A.obj (op V))
        (PresheafPolynomial.stageEquiv φ (op V) 0).toEquiv).toRingEquiv (MvPolynomial.C a) = _
      simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    | succ n _ =>
      cases n with
      | zero =>
        show (MvPolynomial.renameEquiv (A.obj (op V))
          (PresheafPolynomial.stageEquiv φ (op V) 1).toEquiv).toRingEquiv (MvPolynomial.C a) = _
        simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
      | succ n =>
        show (MvPolynomial.renameEquiv (A.obj (op V))
          (PresheafPolynomial.stageEquiv φ (op V) (n + 2)).toEquiv).toRingEquiv (MvPolynomial.C a) = _
        simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
  -- Simplicial faces come from the comonad resolution faces.
  have hSimpFace : ∀ (m : ℕ) (i : Fin (m + 2)),
      ((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.δ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
            (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace (m + 1) i).app
          (Under.mk φ))) :=
    fun m i => CategoryTheory.Comonad.simplicialResolution_δ _ _ i
  -- Pointwise counit formulas of the presheaf comonad.
  have hGepsC : ∀ {Y : CategoryTheory.Under A} (a : ↥(A.obj (op V))),
      ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y).right.app (op V) (MvPolynomial.C a) = (Y.hom.app (op V)) a := by
    intro Y a
    have hw : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Y).hom ≫ ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y).right = Y.hom :=
      CategoryTheory.Under.w ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y)
    have h2 := congrArg (fun f : A ⟶ Y.right => f.app (op V)) hw
    simp only [CategoryTheory.NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ Y.right.obj (op V) => f a) h2
    exact h3
  have hGepsX : ∀ {Y : CategoryTheory.Under A} (x : ↥(Y.right.obj (op V))),
      ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y).right.app (op V) (MvPolynomial.X x) = x := by
    intro Y x
    have h1 : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y).right.app (op V) (MvPolynomial.X x) =
        ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) Y) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y)).app (op V) x := rfl
    rw [h1]
    rw [Adjunction.toComonad_ε, Adjunction.adjunctionOfEquivLeft_counit_app]
    simp only [Equiv.apply_symm_apply]
    rfl
  -- Pointwise comonad map formulas.
  have hGmapC : ∀ {Y Z : CategoryTheory.Under A} (f : Y ⟶ Z) (a : ↥(A.obj (op V))),
      ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f).right.app (op V) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y Z f a
    have hw : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Y).hom ≫ ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f).right = ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z).hom :=
      CategoryTheory.Under.w ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f)
    have h2 := congrArg (fun f : A ⟶ ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z).right => f.app (op V)) hw
    simp only [CategoryTheory.NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z).right.obj (op V) => f a) h2
    exact h3
  have hGmapX : ∀ {Y Z : CategoryTheory.Under A} (f : Y ⟶ Z) (x : ↥(Y.right.obj (op V))),
      ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f).right.app (op V) (MvPolynomial.X x) =
        MvPolynomial.X ((f.right.app (op V)) x) := by
    intro Y Z f x
    have h1 : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f).right.app (op V) (MvPolynomial.X x) =
        ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z)) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f)).app (op V) x := rfl
    rw [h1]
    change ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z)) (((Adjunction.leftAdjointOfEquiv (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A))).map (((PresheafPolynomial.forgetFunctor A)).map f))).app (op V) x = _
    rw [Adjunction.leftAdjointOfEquiv_map]
    change ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Z))) ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Z))).symm (((PresheafPolynomial.forgetFunctor A)).map f ≫ (PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Z) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Z))) (𝟙 _)))).app (op V) x = _
    simp only [Equiv.apply_symm_apply]
    rfl
  -- The stage-one structure map is coefficient inclusion after identification.
  have hHom1 : ∀ (a : ↥(A.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 1
        (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
            (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionStage 1).obj
            (Under.mk φ)).hom.app (op V)) a) =
        MvPolynomial.C a := by
    intro a
    have hstruct : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
            (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionStage 1).obj
            (Under.mk φ)).hom.app (op V)) a =
        MvPolynomial.C a := rfl
    rw [hstruct]
    exact heC 0 a
  -- The stage identifications send variables to variables.
  have heX0' : ∀ (s : ↥((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
          (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionStage 0).obj
          (Under.mk φ)).right.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 1 (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ (op V) 0 s) := by
    intro s
    show (MvPolynomial.renameEquiv (A.obj (op V))
        (PresheafPolynomial.stageEquiv φ (op V) 0).toEquiv).toRingEquiv
        (MvPolynomial.X s) = _
    simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
    erw [MvPolynomial.rename_X]
    rfl
  have heX2 : ∀ (n : ℕ)
      (s : ↥((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
          (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionStage (n + 1)).obj
          (Under.mk φ)).right.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) (n + 2) (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ (op V) (n + 1) s) := by
    intro n s
    show (MvPolynomial.renameEquiv (A.obj (op V))
        (PresheafPolynomial.stageEquiv φ (op V) (n + 1)).toEquiv).toRingEquiv
        (MvPolynomial.X s) = _
    simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
    erw [MvPolynomial.rename_X]
    rfl
  -- The structure map of every positive presheaf stage is coefficient inclusion.
  have hHomGen : ∀ (m : ℕ) (a : ↥(A.obj (op V))),
      ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
          (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionStage (m + 1)).obj
          (Under.mk φ)).hom.app (op V)) a = MvPolynomial.C a :=
    fun m a => rfl
  -- At every stage, the stage identification intertwines the presheaf counit
  -- with the polynomial counit.
  have hεhomGen : ∀ (K : ℕ),
      (PresheafPolynomial.stageEquiv φ (op V) (K + 1)).toRingHom.comp
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage (K + 1)).obj (Under.mk φ))).right.app (op V)).hom =
        (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
            (φ.app (op V)).hom.toAlgebra) (K + 1) 0)).toRingHom.comp
          (PresheafPolynomial.stageEquiv φ (op V) (K + 2)).toRingHom := by
    intro K
    apply MvPolynomial.ringHom_ext
    · intro a
      show PresheafPolynomial.stageEquiv φ (op V) (K + 1)
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage (K + 1)).obj (Under.mk φ))).right.app (op V) (MvPolynomial.C a)) =
        (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
            (φ.app (op V)).hom.toAlgebra) (K + 1) 0)).toRingHom
          (PresheafPolynomial.stageEquiv φ (op V) (K + 2) (MvPolynomial.C a))
      erw [hGepsC, hHomGen K a, heC K a, heC (K + 1) a]
      simp
    · intro s
      show PresheafPolynomial.stageEquiv φ (op V) (K + 1)
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage (K + 1)).obj (Under.mk φ))).right.app (op V) (MvPolynomial.X s)) =
        (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
            (φ.app (op V)).hom.toAlgebra) (K + 1) 0)).toRingHom
          (PresheafPolynomial.stageEquiv φ (op V) (K + 2) (MvPolynomial.X s))
      erw [hGepsX, heX2 K s]
      simp
  -- Counit compatibility at stage zero, for the inner face at stage one.
  letI : Algebra (A.obj (op V))
      (TauCeti.PolynomialResolution.stage (A.obj (op V))
        (@CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
          (φ.app (op V)).hom.toAlgebra) 0) :=
        (φ.app (op V)).hom.toAlgebra
  have hε0 : (PresheafPolynomial.stageEquiv φ (op V) 0).toRingHom.comp (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (Under.mk φ)).right.app (op V)).hom =
      (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
        (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
          (φ.app (op V)).hom.toAlgebra) 0 0)).toRingHom.comp
        (PresheafPolynomial.stageEquiv φ (op V) 1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show PresheafPolynomial.stageEquiv φ (op V) 0 ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (Under.mk φ)).right.app (op V) (MvPolynomial.C a))) =
        (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
            (φ.app (op V)).hom.toAlgebra) 0 0)).toRingHom
          (PresheafPolynomial.stageEquiv φ (op V) 1 (MvPolynomial.C a))
      erw [hGepsC, heC 0 a]
      show (φ.app (op V)).hom a = _
      simp
      rfl
    · intro s
      show PresheafPolynomial.stageEquiv φ (op V) 0 ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (Under.mk φ)).right.app (op V) (MvPolynomial.X s))) =
        (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
            (φ.app (op V)).hom.toAlgebra) 0 0)).toRingHom
          (PresheafPolynomial.stageEquiv φ (op V) 1 (MvPolynomial.X s))
      erw [hGepsX, heX0' s]
      simp
      rfl
  induction k with
  | zero =>
    refine Fin.cases ?_ ?_ i
    · -- Outer face: counit.
      have hhom : (PresheafPolynomial.stageEquiv φ (op V) 1).toRingHom.comp
            (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage 1).obj (Under.mk φ))).right.app (op V)).hom =
          (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
            (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) 1 0)).toRingHom.comp
            (PresheafPolynomial.stageEquiv φ (op V) 2).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          show PresheafPolynomial.stageEquiv φ (op V) 1
              (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage 1).obj (Under.mk φ))).right.app (op V) (MvPolynomial.C a)) =
            (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
              (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) 1 0)).toRingHom
              (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.C a))
          erw [hGepsC, hHom1 a]
          show MvPolynomial.C a = (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
            (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) 1 0)).toRingHom
            (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.C a))
          have hc : PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.C a) = MvPolynomial.C a := heC 1 a
          rw [hc]
          simp
        · intro s
          show PresheafPolynomial.stageEquiv φ (op V) 1
              (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage 1).obj (Under.mk φ))).right.app (op V) (MvPolynomial.X s)) =
            (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
              (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) 1 0)).toRingHom
              (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.X s))
          erw [hGepsX]
          show PresheafPolynomial.stageEquiv φ (op V) 1 s =
            (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
              (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) 1 0)).toRingHom
              (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.X s))
          have hx : PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.X s) =
              MvPolynomial.X (PresheafPolynomial.stageEquiv φ (op V) 1 s) := by
            show (MvPolynomial.renameEquiv (A.obj (op V))
                (PresheafPolynomial.stageEquiv φ (op V) 1).toEquiv).toRingEquiv (MvPolynomial.X s) = _
            simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
            erw [MvPolynomial.rename_X]
            rfl
          rw [hx]
          simp
      have hgoal := DFunLike.congr_fun hhom y
      simp only [RingHom.comp_apply] at hgoal
      -- Rewrite both sides into the goal form.
      have h1 : (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map
            (SimplexCategory.δ (0 : Fin 2)).op).right.app (op V)) y) =
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage 1).obj (Under.mk φ))).right.app (op V)) y := by
        rw [← CategoryTheory.SimplicialObject.δ_def, hSimpFace,
          CategoryTheory.Comonad.resolutionFace_zero_app]
        rfl
      rw [h1]
      exact hgoal
    · -- Inner face at stage one: the comonad-map counit compatibility.
      intro j
      obtain rfl : j = 0 := Fin.eq_zero j
      have hhom : (PresheafPolynomial.stageEquiv φ (op V) 1).toRingHom.comp (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace (0) 0).app (Under.mk φ))).right.app (op V)).hom =
          (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
            (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
              (φ.app (op V)).hom.toAlgebra) 1 (Fin.succ 0))).toRingHom.comp
            (PresheafPolynomial.stageEquiv φ (op V) 2).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          show PresheafPolynomial.stageEquiv φ (op V) 1 ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace (0) 0).app (Under.mk φ))).right.app (op V) (MvPolynomial.C a))) =
            (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
              (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
                (φ.app (op V)).hom.toAlgebra) 1 (Fin.succ 0))).toRingHom
              (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.C a))
          erw [hGmapC, heC 0 a, heC 1 a]
          simp
        · intro s
          show PresheafPolynomial.stageEquiv φ (op V) 1 ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace (0) 0).app (Under.mk φ))).right.app (op V) (MvPolynomial.X s))) =
            (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
              (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
                (φ.app (op V)).hom.toAlgebra) 1 (Fin.succ 0))).toRingHom
              (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.X s))
          erw [hGmapX, heX2 0 s,
            heX0' ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
                (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace
                0 0).app (Under.mk φ)).right.app (op V) s)]
          have hz : (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace (0) 0).app (Under.mk φ)) =
              ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (Under.mk φ)) := by
            rw [CategoryTheory.Comonad.resolutionFace_zero_app]
            rfl
          rw [hz]
          have hRHS : (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
                (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) 1 (Fin.succ 0))).toRingHom
              (MvPolynomial.X (PresheafPolynomial.stageEquiv φ (op V) 1 s)) =
              MvPolynomial.X ((CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
                (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) 0 0)).toRingHom
                (PresheafPolynomial.stageEquiv φ (op V) 1 s)) := by
            erw [TauCeti.PolynomialResolution.face_succ_hom]
            exact MvPolynomial.rename_X _ _
          rw [hRHS]
          have hε := DFunLike.congr_fun hε0 s
          exact congrArg (fun t : ↥(B.obj (op V)) => MvPolynomial.X (R := ↥(A.obj (op V))) t) hε
      have hgoal := DFunLike.congr_fun hhom y
      simp only [RingHom.comp_apply] at hgoal
      have h1 : (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map
            (SimplexCategory.δ (Fin.succ (0 : Fin 1))).op).right.app (op V)) y) =
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace (0) 0).app (Under.mk φ))).right.app (op V)) y := by
        rw [← CategoryTheory.SimplicialObject.δ_def, hSimpFace,
          CategoryTheory.Comonad.resolutionFace_succ_app]
        rfl
      rw [h1]
      exact hgoal
  | succ k ih =>
    refine Fin.cases ?_ ?_ i
    · -- Outer face at stage k + 2.
      have hgoal := DFunLike.congr_fun (hεhomGen (k + 1)) y
      simp only [RingHom.comp_apply] at hgoal
      have h1 : (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map
            (SimplexCategory.δ (0 : Fin (k + 1 + 2))).op).right.app (op V)) y) =
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage (k + 2)).obj (Under.mk φ))).right.app (op V)) y := by
        rw [← CategoryTheory.SimplicialObject.δ_def, hSimpFace,
          CategoryTheory.Comonad.resolutionFace_zero_app]
        rfl
      rw [h1]
      exact hgoal
    · -- Inner faces: the induction hypothesis under the comonad map.
      intro j
      have hhom : (PresheafPolynomial.stageEquiv φ (op V) (k + 2)).toRingHom.comp (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace ((k + 1)) j).app (Under.mk φ))).right.app (op V)).hom =
          (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
            (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
              (φ.app (op V)).hom.toAlgebra) (k + 2) j.succ)).toRingHom.comp
            (PresheafPolynomial.stageEquiv φ (op V) (k + 3)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          show PresheafPolynomial.stageEquiv φ (op V) (k + 2) ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace ((k + 1)) j).app (Under.mk φ))).right.app (op V) (MvPolynomial.C a))) =
            (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
              (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
                (φ.app (op V)).hom.toAlgebra) (k + 2) j.succ)).toRingHom
              (PresheafPolynomial.stageEquiv φ (op V) (k + 3) (MvPolynomial.C a))
          erw [hGmapC, heC (k + 1) a, heC (k + 2) a]
          simp
        · intro s
          show PresheafPolynomial.stageEquiv φ (op V) (k + 2) ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace ((k + 1)) j).app (Under.mk φ))).right.app (op V) (MvPolynomial.X s))) =
            (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.face
              (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _
                (φ.app (op V)).hom.toAlgebra) (k + 2) j.succ)).toRingHom
              (PresheafPolynomial.stageEquiv φ (op V) (k + 3) (MvPolynomial.X s))
          erw [hGmapX,
            heX2 k ((((Adjunction.adjunctionOfEquivLeft
                (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace
                (k + 1) j).app (Under.mk φ)).right.app (op V) s),
            heX2 (k + 1) s]
          simp
          have hih := ih j s
          rw [← CategoryTheory.SimplicialObject.δ_def, hSimpFace k j] at hih
          exact congrArg MvPolynomial.X hih
      have hgoal := DFunLike.congr_fun hhom y
      simp only [RingHom.comp_apply] at hgoal
      have h1 : (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map
            (SimplexCategory.δ j.succ).op).right.app (op V)) y) =
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace ((k + 1)) j).app (Under.mk φ))).right.app (op V)) y := by
        rw [← CategoryTheory.SimplicialObject.δ_def, hSimpFace,
          CategoryTheory.Comonad.resolutionFace_succ_app]
        rfl
      rw [h1]
      exact hgoal

/-- The presheaf stage identifications carry the simplicial degeneracy of the augmented
polynomial resolution of `φ` to the comultiplication degeneracy of the standard
polynomial resolution of the evaluated algebras. -/
theorem presheafPolynomialStageEquiv_degen {C : Type w} [SmallCategory C]
    {A B : Cᵒᵖ ⥤ CommRingCat.{w}} (φ : A ⟶ B) {V : C}
    (k : ℕ) (i : Fin (k + 1))
    (y : (((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
        (op (SimplexCategory.mk k))).right.obj (op V)) :
    PresheafPolynomial.stageEquiv φ (op V) (k + 2)
        (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map
          (SimplexCategory.σ i).op).right.app (op V)) y) =
      TauCeti.PolynomialResolution.degeneracy
        (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
        k i
        (PresheafPolynomial.stageEquiv φ (op V) (k + 1) y) := by
    -- The stage identifications fix coefficients.
  have heC : ∀ (n : ℕ) (a : ↥(A.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) (n + 1) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro n a
    induction n with
    | zero =>
      show (MvPolynomial.renameEquiv (A.obj (op V))
        (PresheafPolynomial.stageEquiv φ (op V) 0).toEquiv).toRingEquiv (MvPolynomial.C a) = _
      simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    | succ n _ =>
      cases n with
      | zero =>
        show (MvPolynomial.renameEquiv (A.obj (op V))
          (PresheafPolynomial.stageEquiv φ (op V) 1).toEquiv).toRingEquiv (MvPolynomial.C a) = _
        simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
      | succ n =>
        show (MvPolynomial.renameEquiv (A.obj (op V))
          (PresheafPolynomial.stageEquiv φ (op V) (n + 2)).toEquiv).toRingEquiv (MvPolynomial.C a) = _
        simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
  -- Simplicial faces come from the comonad resolution faces.
  have hSimpFace : ∀ (m : ℕ) (i : Fin (m + 2)),
      ((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.δ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
            (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace (m + 1) i).app
          (Under.mk φ))) :=
    fun m i => CategoryTheory.Comonad.simplicialResolution_δ _ _ i
  -- Pointwise counit formulas of the presheaf comonad.
  have hGepsC : ∀ {Y : CategoryTheory.Under A} (a : ↥(A.obj (op V))),
      ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y).right.app (op V) (MvPolynomial.C a) = (Y.hom.app (op V)) a := by
    intro Y a
    have hw : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Y).hom ≫ ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y).right = Y.hom :=
      CategoryTheory.Under.w ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y)
    have h2 := congrArg (fun f : A ⟶ Y.right => f.app (op V)) hw
    simp only [CategoryTheory.NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ Y.right.obj (op V) => f a) h2
    exact h3
  have hGepsX : ∀ {Y : CategoryTheory.Under A} (x : ↥(Y.right.obj (op V))),
      ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y).right.app (op V) (MvPolynomial.X x) = x := by
    intro Y x
    have h1 : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y).right.app (op V) (MvPolynomial.X x) =
        ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) Y) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).ε.app Y)).app (op V) x := rfl
    rw [h1]
    rw [Adjunction.toComonad_ε, Adjunction.adjunctionOfEquivLeft_counit_app]
    simp only [Equiv.apply_symm_apply]
    rfl
  -- Pointwise comonad map formulas.
  have hGmapC : ∀ {Y Z : CategoryTheory.Under A} (f : Y ⟶ Z) (a : ↥(A.obj (op V))),
      ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f).right.app (op V) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y Z f a
    have hw : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Y).hom ≫ ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f).right = ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z).hom :=
      CategoryTheory.Under.w ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f)
    have h2 := congrArg (fun f : A ⟶ ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z).right => f.app (op V)) hw
    simp only [CategoryTheory.NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z).right.obj (op V) => f a) h2
    exact h3
  have hGmapX : ∀ {Y Z : CategoryTheory.Under A} (f : Y ⟶ Z) (x : ↥(Y.right.obj (op V))),
      ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f).right.app (op V) (MvPolynomial.X x) =
        MvPolynomial.X ((f.right.app (op V)) x) := by
    intro Y Z f x
    have h1 : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f).right.app (op V) (MvPolynomial.X x) =
        ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z)) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map f)).app (op V) x := rfl
    rw [h1]
    change ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Z)) (((Adjunction.leftAdjointOfEquiv (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A))).map (((PresheafPolynomial.forgetFunctor A)).map f))).app (op V) x = _
    rw [Adjunction.leftAdjointOfEquiv_map]
    change ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Z))) ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Z))).symm (((PresheafPolynomial.forgetFunctor A)).map f ≫ (PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Z) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Z))) (𝟙 _)))).app (op V) x = _
    simp only [Equiv.apply_symm_apply]
    rfl
    -- The stage identifications send variables to variables.
  have heX0' : ∀ (s : ↥((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
          (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionStage 0).obj
          (Under.mk φ)).right.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 1 (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ (op V) 0 s) := by
    intro s
    show (MvPolynomial.renameEquiv (A.obj (op V))
        (PresheafPolynomial.stageEquiv φ (op V) 0).toEquiv).toRingEquiv
        (MvPolynomial.X s) = _
    simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
    erw [MvPolynomial.rename_X]
    rfl
  have heX2 : ∀ (n : ℕ)
      (s : ↥((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
          (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionStage (n + 1)).obj
          (Under.mk φ)).right.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) (n + 2) (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ (op V) (n + 1) s) := by
    intro n s
    show (MvPolynomial.renameEquiv (A.obj (op V))
        (PresheafPolynomial.stageEquiv φ (op V) (n + 1)).toEquiv).toRingEquiv
        (MvPolynomial.X s) = _
    simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
    erw [MvPolynomial.rename_X]
    rfl
  have hSimpσ : ∀ (m : ℕ) (i : Fin (m + 1)),
      ((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.σ i) =
        ((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
          (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionDegeneracy m i).app
          (Under.mk φ)) :=
    fun m i => CategoryTheory.Comonad.simplicialResolution_σ _ (Under.mk φ) i
  -- Pointwise comultiplication formulas of the presheaf comonad.
  have hGδC : ∀ {Y : CategoryTheory.Under A} (a : ↥(A.obj (op V))),
      (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app Y).right.app (op V)) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y a
    have hw : (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Y).hom ≫ (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app Y)).right) = (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Y))).hom :=
      CategoryTheory.Under.w (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app Y))
    have h2 := congrArg (fun f : A ⟶ (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Y))).right => f.app (op V)) hw
    simp only [CategoryTheory.NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ _ => f a) h2
    exact h3
  have hGδX : ∀ {Y : CategoryTheory.Under A} (x : ↥(Y.right.obj (op V))),
      (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app Y).right.app (op V)) (MvPolynomial.X x) = MvPolynomial.X (MvPolynomial.X x) := by
    intro Y x
    have h1 : ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app Y).right.app (op V) (MvPolynomial.X x) =
        ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).obj Y))) ((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app Y)).app (op V) x := rfl
    rw [h1, Adjunction.toComonad_δ]
    simp only [Adjunction.leftAdjointOfEquiv_map, Adjunction.adjunctionOfEquivLeft_unit_app]
    change ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Y))))) ((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Y))))).symm (((PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj Y) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Y))) (𝟙 (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Y)))) ≫ (PresheafPolynomial.homEquiv A (((PresheafPolynomial.forgetFunctor A)).obj (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Y))) (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj (PresheafPolynomial.freeObj A (((PresheafPolynomial.forgetFunctor A)).obj Y))))) (𝟙 _)))).app (op V) x = MvPolynomial.X (MvPolynomial.X x)
    simp only [Equiv.apply_symm_apply]
    rfl
  -- At every stage, the stage identification intertwines the presheaf
  -- comultiplication with the polynomial comultiplication.
  have hδhomGen : ∀ (K : ℕ),
      (PresheafPolynomial.stageEquiv φ (op V) (K + 2)).toRingHom.comp
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage K).obj (Under.mk φ))).right.app (op V)).hom =
        (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.degeneracy
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) K 0)).toRingHom.comp
          (PresheafPolynomial.stageEquiv φ (op V) (K + 1)).toRingHom := by
    intro K
    apply MvPolynomial.ringHom_ext
    · intro a
      show PresheafPolynomial.stageEquiv φ (op V) (K + 2)
          ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage K).obj (Under.mk φ))).right.app (op V)) (MvPolynomial.C a)) =
        (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.degeneracy
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) K 0)).toRingHom (PresheafPolynomial.stageEquiv φ (op V) (K + 1) (MvPolynomial.C a))
      erw [hGδC, heC (K + 1) a, heC K a]
      simp
    · intro s
      show PresheafPolynomial.stageEquiv φ (op V) (K + 2)
          ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage K).obj (Under.mk φ))).right.app (op V)) (MvPolynomial.X s)) =
        (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.degeneracy
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) K 0)).toRingHom (PresheafPolynomial.stageEquiv φ (op V) (K + 1) (MvPolynomial.X s))
      erw [hGδX, heX2 K (MvPolynomial.X s)]
      cases K with
      | zero =>
        erw [heX0' s]
        simp
      | succ K' =>
        erw [heX2 K' s]
        simp
  induction k with
  | zero =>
    refine Fin.cases ?_ ?_ i
    · have hgoal := DFunLike.congr_fun (hδhomGen 0) y
      have h1 : (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map (SimplexCategory.σ (0 : Fin 1)).op).right.app (op V)) y) =
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app (Under.mk φ)).right.app (op V)) y := by
        rw [← CategoryTheory.SimplicialObject.σ_def, hSimpσ,
          CategoryTheory.Comonad.resolutionDegeneracy_zero_app]
        rfl
      rw [h1]
      exact hgoal
    · intro j
      exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ ?_ i
    · have hgoal := DFunLike.congr_fun (hδhomGen (k + 1)) y
      have h1 : (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map (SimplexCategory.σ (0 : Fin (k + 1 + 1))).op).right.app (op V)) y) =
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).δ.app (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).resolutionStage (k + 1)).obj (Under.mk φ))).right.app (op V)) y := by
        rw [← CategoryTheory.SimplicialObject.σ_def, hSimpσ,
          CategoryTheory.Comonad.resolutionDegeneracy_zero_app]
        rfl
      rw [h1]
      exact hgoal
    · intro j
      have hhom : (PresheafPolynomial.stageEquiv φ (op V) (k + 3)).toRingHom.comp
            (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionDegeneracy (k) j).app (Under.mk φ))).right.app (op V)).hom =
          (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.degeneracy
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) (k + 1) j.succ)).toRingHom.comp
            (PresheafPolynomial.stageEquiv φ (op V) (k + 2)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          show PresheafPolynomial.stageEquiv φ (op V) (k + 3)
              ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionDegeneracy (k) j).app (Under.mk φ))).right.app (op V)) (MvPolynomial.C a)) =
            (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.degeneracy
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) (k + 1) j.succ)).toRingHom (PresheafPolynomial.stageEquiv φ (op V) (k + 2) (MvPolynomial.C a))
          erw [hGmapC, heC (k + 2) a, heC (k + 1) a]
          simp
        · intro s
          show PresheafPolynomial.stageEquiv φ (op V) (k + 3)
              ((((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionDegeneracy (k) j).app (Under.mk φ))).right.app (op V)) (MvPolynomial.X s)) =
            (CommAlgCat.Hom.hom (TauCeti.PolynomialResolution.degeneracy
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) (k + 1) j.succ)).toRingHom (PresheafPolynomial.stageEquiv φ (op V) (k + 2) (MvPolynomial.X s))
          erw [hGmapX, heX2 (k + 1) (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionDegeneracy (k) j).app (Under.mk φ))).right.app (op V) s), heX2 k s]
          simp
          have hih := ih j s
          rw [← CategoryTheory.SimplicialObject.σ_def, hSimpσ k j] at hih
          exact congrArg MvPolynomial.X hih
      have hgoal := DFunLike.congr_fun hhom y
      have h1 : (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map (SimplexCategory.σ j.succ).op).right.app (op V)) y) =
          (((((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad)).map (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A) (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionDegeneracy (k) j).app (Under.mk φ))).right.app (op V)) y := by
        rw [← CategoryTheory.SimplicialObject.σ_def, hSimpσ,
          CategoryTheory.Comonad.resolutionDegeneracy_succ_app]
        rfl
      rw [h1]
      exact hgoal

end HodgeAtoms.Stack

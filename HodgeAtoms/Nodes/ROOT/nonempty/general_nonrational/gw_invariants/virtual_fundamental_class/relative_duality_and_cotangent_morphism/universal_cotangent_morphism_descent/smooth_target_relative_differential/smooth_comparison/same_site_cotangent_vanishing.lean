module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplex
public import StacksFrontier.Cotangent.Complex
public import StacksFrontier.Cotangent.StandardResolution
public import StacksFrontier.Cotangent.StandardResolutionFunctoriality
public import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseSheafification
public import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseCotangentModules
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.polynomial_resolution_map_standardTower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.polynomial_resolution_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import StacksFrontier.Cotangent.SheavesOfRings.SectionsCotangentComparison
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiIso
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.FlatHomologyComparison
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial ZeroObject
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

private def commAlgEqToRingEquiv {R : Type u} [CommRing R] {P Q : CommAlgCat.{u} R}
    (h : P = Q) : P ≃+* Q where
  toFun := (eqToHom h).hom.toRingHom
  invFun := (eqToHom h.symm).hom.toRingHom
  left_inv x := by subst h; rfl
  right_inv x := by subst h; rfl
  map_mul' := (eqToHom h).hom.map_mul'
  map_add' := (eqToHom h).hom.map_add'

private theorem commAlgEqToRingEquiv_apply {R : Type u} [CommRing R] {P Q : CommAlgCat.{u} R}
    (h : P = Q) (x : P) :
    commAlgEqToRingEquiv h x = eqToHom h x := rfl

private theorem commAlgEqToRingEquiv_symm_apply {R : Type u} [CommRing R] {P Q : CommAlgCat.{u} R}
    (h : P = Q) (x : Q) :
    (commAlgEqToRingEquiv h).symm x = eqToHom h.symm x := rfl

private theorem polynomialResolution_stage_eq_standardTower
    (A : Type u) [CommRing A] (B : CommAlgCat.{u} A) (n : ℕ) :
    TauCeti.PolynomialResolution.stage A B n =
      Stacks.CommAlgCat.standardTower.{u, u} A B n :=
  (polynomialResolution_map_standardTower
    (Stacks.CommAlgCat.AlgebraSquare.id.{u, u} A B) n).choose

/-- The face maps of TauCeti's polynomial resolution agree with the standard tower
under the stage identifications. -/
private theorem polynomialResolution_face_standardTower
    (A : Type u) [CommRing A] (B : CommAlgCat.{u} A)
    (h : ∀ n, TauCeti.PolynomialResolution.stage A B n =
      Stacks.CommAlgCat.standardTower.{u, u} A B n)
    (n : ℕ) (i : Fin (n + 1)) :
    TauCeti.PolynomialResolution.face B n i ≫ eqToHom (h n) =
      eqToHom (h (n + 1)) ≫ Stacks.CommAlgCat.standardTowerFace.{u, u} A B n i := by
  let G := Stacks.CommAlgCat.polynomialComonad.{u, u} A
  have hε : (CommAlgCat.polynomialComonad.{u, u} A).ε = G.ε := by
    have aux {F F' : Comonad (CommAlgCat.{u} A)} (hF : F = F') : HEq F.ε F'.ε := by
      subst F'
      rfl
    exact eq_of_heq (aux (polynomialComonadTauCeti_eq A))
  have hz (k : ℕ) : TauCeti.PolynomialResolution.face B k 0 ≫ eqToHom (h k) =
      eqToHom (h (k + 1)) ≫ Stacks.CommAlgCat.standardTowerFace.{u, u} A B k 0 := by
    rw [TauCeti.PolynomialResolution.face_zero, Stacks.CommAlgCat.standardTowerFace_zero, hε]
    exact (G.ε.naturality (eqToHom (h k))).symm.trans
      (congrArg (fun f => f ≫ G.ε.app _) (CategoryTheory.eqToHom_map G.toFunctor (h k)))
  induction n with
  | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact hz 0
  | succ n ih =>
      induction i using Fin.cases with
      | zero => exact hz (n + 1)
      | succ i =>
          rw [TauCeti.PolynomialResolution.face_succ, Stacks.CommAlgCat.standardTowerFace_succ]
          have e := congrArg G.toFunctor.map (ih i)
          rw [Functor.map_comp, Functor.map_comp, CategoryTheory.eqToHom_map,
            CategoryTheory.eqToHom_map] at e
          exact e

section SameSite

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B)

/-- Ring isomorphism between the `k`-th stage of the augmented polynomial resolution of `f`,
evaluated at `U`, and the `k`-th term of the standard resolution of `B(U)` over `A(U)`. -/
def stageToStandardEquiv (U : Cᵒᵖ) (k : ℕ) :
    (((presheafCotangentAugmentedStages f.hom).obj (op (SimplexCategory.mk k))).left.right.obj U) ≃+*
      (Stacks.CommAlgCat.standardResolution.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).left.obj (op ⦋k⦌) :=
  (PresheafPolynomial.stageEquiv f.hom U (k + 1)).trans
    ((commAlgEqToRingEquiv (polynomialResolution_stage_eq_standardTower
      (A.obj.obj U) (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (k + 1))).trans
      (commAlgEqToRingEquiv (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u}
        (A.obj.obj U) (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).symm))

/-- `stageToStandardEquiv` read through the stage identification `h` of TauCeti's polynomial
resolution with the standard tower (any proof `h` of the identification works). -/
theorem stageToStandardEquiv_apply (U : Cᵒᵖ) (k : ℕ)
    (h : TauCeti.PolynomialResolution.stage (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (k + 1) =
      Stacks.CommAlgCat.standardTower.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (k + 1))
    (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).left.right.obj U) :
    stageToStandardEquiv f U k x =
      (eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).symm).hom
        ((eqToHom h).hom (PresheafPolynomial.stageEquiv f.hom U (k + 1) x)) := by rfl

/-- `stageToStandardEquiv` is the identity on the image of `A(U)`. -/
theorem stageToStandardEquiv_algebraMap (U : Cᵒᵖ) (k : ℕ) (a : A.obj.obj U) :
    stageToStandardEquiv f U k
        (((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).left.hom.app U a) =
      algebraMap (A.obj.obj U)
        ((Stacks.CommAlgCat.standardResolution.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).left.obj (op ⦋k⦌)) a := by
  have heC : PresheafPolynomial.stageEquiv f.hom U (k + 1)
      (((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).left.hom.app U a) =
      algebraMap (A.obj.obj U) (TauCeti.PolynomialResolution.stage (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (k + 1)) a := by
    cases k with
    | zero =>
      show (MvPolynomial.renameEquiv (A.obj.obj U)
        (PresheafPolynomial.stageEquiv f.hom U 0).toEquiv).toRingEquiv (MvPolynomial.C a) = _
      simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
      rfl
    | succ k =>
      cases k with
      | zero =>
        show (MvPolynomial.renameEquiv (A.obj.obj U)
          (PresheafPolynomial.stageEquiv f.hom U 1).toEquiv).toRingEquiv (MvPolynomial.C a) = _
        simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
        rfl
      | succ k =>
        show (MvPolynomial.renameEquiv (A.obj.obj U)
          (PresheafPolynomial.stageEquiv f.hom U (k + 2)).toEquiv).toRingEquiv
          (MvPolynomial.C a) = _
        simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
        rfl
  let h1 := polynomialResolution_stage_eq_standardTower (A.obj.obj U)
    (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (k + 1)
  let h2 := (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u} (A.obj.obj U)
    (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).symm
  change (eqToHom h2).hom ((eqToHom h1).hom (PresheafPolynomial.stageEquiv f.hom U (k + 1) _)) = _
  rw [heC, AlgHom.commutes, AlgHom.commutes]

/-- `stageToStandardEquiv` intertwines the face maps. -/
theorem stageToStandardEquiv_delta (U : Cᵒᵖ) (k : ℕ) (j : Fin (k + 2))
    (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k + 1⦌)).left.right.obj U) :
    stageToStandardEquiv f U k
        ((((presheafCotangentAugmentedStages f.hom).δ j).left.right.app U) x) =
      (Stacks.CommAlgCat.standardResolution.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).left.δ j
        (stageToStandardEquiv f U (k + 1) x) := by
  let AU := A.obj.obj U
  let BU := Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U
  have h1 := presheafPolynomialStageEquiv_face f.hom (V := U.unop) k j x
  have h2 := ConcreteCategory.congr_hom
    (polynomialResolution_face_standardTower AU BU
      (polynomialResolution_stage_eq_standardTower AU BU) (k + 1) j)
    (PresheafPolynomial.stageEquiv f.hom U (k + 2) x)
  have h3 := Stacks.CommAlgCat.standardResolution_delta_apply.{u, u} AU BU k j
    (stageToStandardEquiv f U (k + 1) x)
  rw [h3]
  change eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u} AU BU k).symm
      (eqToHom (polynomialResolution_stage_eq_standardTower AU BU (k + 1))
        (PresheafPolynomial.stageEquiv f.hom U (k + 1) _)) = _
  rw [show ((((presheafCotangentAugmentedStages f.hom).δ j).left.right.app U) x) =
      (((((PresheafPolynomial.resolution A.obj).obj (Under.mk f.hom)).left.map
        (SimplexCategory.δ j).op).right.app (op U.unop)) x) from rfl]
  rw [h1]
  have h2' : eqToHom (polynomialResolution_stage_eq_standardTower AU BU (k + 1))
      (TauCeti.PolynomialResolution.face BU (k + 1) j
        (PresheafPolynomial.stageEquiv f.hom U (k + 2) x)) =
      Stacks.CommAlgCat.standardTowerFace.{u, u} AU BU (k + 1) j
        (eqToHom (polynomialResolution_stage_eq_standardTower AU BU (k + 2))
          (PresheafPolynomial.stageEquiv f.hom U (k + 2) x)) := h2
  rw [h2']
  congr 2
  have hcancel : eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u} AU BU (k + 1))
      (eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u} AU BU (k + 1)).symm
        (eqToHom (polynomialResolution_stage_eq_standardTower AU BU (k + 2))
          (PresheafPolynomial.stageEquiv f.hom U (k + 2) x))) =
      eqToHom (polynomialResolution_stage_eq_standardTower AU BU (k + 2))
        (PresheafPolynomial.stageEquiv f.hom U (k + 2) x) := by
    have ht : (eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u} AU BU (k + 1)).symm ≫
        eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u} AU BU (k + 1))) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    exact ConcreteCategory.congr_hom ht _
  exact hcancel.symm

/-- `stageToStandardEquiv` intertwines the augmentations. -/
theorem stageToStandardEquiv_aug (U : Cᵒᵖ) (k : ℕ)
    (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).left.right.obj U) :
    ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).hom.right.app U x =
      Stacks.CommAlgCat.standardResolutionAugmentationHom.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋k⦌)
        (stageToStandardEquiv f U k x) := by
  let AU := A.obj.obj U
  let BU := Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U
  induction k with
  | zero =>
    have hhom : (((presheafCotangentAugmentedStages f.hom).obj (op ⦋0⦌)).hom.right.app U).hom =
        (Stacks.CommAlgCat.standardResolutionAugmentationHom.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋0⦌)).comp
          (stageToStandardEquiv f U 0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change ((presheafCotangentAugmentedStages f.hom).obj (op ⦋0⦌)).hom.right.app U
            (((presheafCotangentAugmentedStages f.hom).obj (op ⦋0⦌)).left.hom.app U a) =
          Stacks.CommAlgCat.standardResolutionAugmentationHom.{u, u} (A.obj.obj U)
            (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋0⦌)
            (stageToStandardEquiv f U 0
              (((presheafCotangentAugmentedStages f.hom).obj (op ⦋0⦌)).left.hom.app U a))
        rw [stageToStandardEquiv_algebraMap,
          Stacks.CommAlgCat.standardResolutionAugmentationHom_algebraMap]
        have hw := congrArg (fun m : A.obj ⟶ B.obj => m.app U)
          (Under.w ((presheafCotangentAugmentedStages f.hom).obj (op ⦋0⦌)).hom)
        exact congrArg (fun m : A.obj.obj U ⟶ B.obj.obj U => m a) hw
      · intro b
        let b0 : B.obj.obj U := b
        change ((presheafCotangentAugmentedStages f.hom).obj (op ⦋0⦌)).hom.right.app U
            (MvPolynomial.X b0) =
          Stacks.CommAlgCat.standardResolutionAugmentationHom.{u, u} (A.obj.obj U)
            (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋0⦌)
            (stageToStandardEquiv f U 0 (MvPolynomial.X b0))
        rw [presheafCotangentAugmentedStages_zero_hom_X f.hom U b0]
        have hX0 : PresheafPolynomial.stageEquiv f.hom U 1 (MvPolynomial.X b0) =
            (MvPolynomial.X b0 : TauCeti.PolynomialResolution.stage (A.obj.obj U)
              (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) 1) := by
          show (MvPolynomial.renameEquiv (A.obj.obj U) (RingEquiv.refl _).toEquiv).toRingEquiv
            (MvPolynomial.X b0) = _
          simp
        have hX1 : eqToHom (polynomialResolution_stage_eq_standardTower (A.obj.obj U)
              (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) 1)
            (MvPolynomial.X b0 : TauCeti.PolynomialResolution.stage (A.obj.obj U)
              (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) 1) =
            Stacks.CommAlgCat.standardTowerX.{u, u} (A.obj.obj U)
              (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) 0
              (eqToHom (Stacks.CommAlgCat.standardTower_zero (A.obj.obj U)
                (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).symm b0) := by
          have keyX : ∀ {P Q : CommAlgCat.{u} (A.obj.obj U)} (hPQ : P = Q) (y : P),
              eqToHom (congrArg (fun Z : CommAlgCat.{u} (A.obj.obj U) =>
                  CommAlgCat.of (A.obj.obj U) (MvPolynomial Z (A.obj.obj U))) hPQ)
                  (MvPolynomial.X y : CommAlgCat.of (A.obj.obj U) (MvPolynomial P (A.obj.obj U))) =
                (MvPolynomial.X (eqToHom hPQ y) :
                  CommAlgCat.of (A.obj.obj U) (MvPolynomial Q (A.obj.obj U))) := by
            intro P Q hPQ y
            subst hPQ
            simp
          exact keyX (Stacks.CommAlgCat.standardTower_zero (A.obj.obj U)
            (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).symm b0
        have hst : stageToStandardEquiv f U 0 (MvPolynomial.X b0) =
            Stacks.CommAlgCat.standardResolutionTowerX.{u, u} (A.obj.obj U)
              (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) 0
              (eqToHom (Stacks.CommAlgCat.standardTower_zero (A.obj.obj U)
                (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).symm b0) := by
          change eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u}
                (A.obj.obj U) (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) 0).symm
              (eqToHom (polynomialResolution_stage_eq_standardTower (A.obj.obj U)
                (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) 1)
                (PresheafPolynomial.stageEquiv f.hom U 1 (MvPolynomial.X b0))) = _
          rw [hX0, hX1]
          rfl
        rw [hst, Stacks.CommAlgCat.standardResolutionAugmentationHom_standardResolutionTowerX_zero]
        rfl
    exact DFunLike.congr_fun hhom x
  | succ k ih =>
    have hwL : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k + 1⦌)).hom.right.app U x =
        ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).hom.right.app U
          ((((presheafCotangentAugmentedStages f.hom).δ 0).left.right.app U) x) := by
      have hw := congrArg (fun m : _ ⟶ Under.mk f.hom => m.right.app U)
        (Over.w ((presheafCotangentAugmentedStages f.hom).δ (0 : Fin (k + 2))))
      exact (congrArg (fun m : _ ⟶ B.obj.obj U => m x) hw).symm
    have hwR : Stacks.CommAlgCat.standardResolutionAugmentationHom.{u, u} AU BU (op ⦋k + 1⦌)
          (stageToStandardEquiv f U (k + 1) x) =
        Stacks.CommAlgCat.standardResolutionAugmentationHom.{u, u} AU BU (op ⦋k⦌)
          ((Stacks.CommAlgCat.standardResolution.{u, u} AU BU).left.δ 0
            (stageToStandardEquiv f U (k + 1) x)) :=
      (Stacks.CommAlgCat.standardResolutionAugmentationHom_delta_zero.{u, u} AU BU k
        (stageToStandardEquiv f U (k + 1) x)).symm
    rw [hwL, ih, stageToStandardEquiv_delta, ← hwR]

/-- `stageToStandardEquiv` intertwines the restriction maps with the maps induced by the
restriction squares of sections. -/
theorem stageToStandardEquiv_restriction {U V : Cᵒᵖ} (g : U ⟶ V) (k : ℕ)
    (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).left.right.obj U) :
    stageToStandardEquiv f V k
        (((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).left.right.map g x) =
      Stacks.CommAlgCat.standardResolutionSquareMap.{u, u, u}
        (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare J f g) (op ⦋k⦌)
        (stageToStandardEquiv f U k x) := by
  let sq := Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare J f g
  let x' : ((match k + 1 with
      | 0 => ((PresheafPolynomial.resolution A.obj).obj (Under.mk f.hom)).right
      | m + 1 => ((PresheafPolynomial.resolution A.obj).obj (Under.mk f.hom)).left.obj
          (op (SimplexCategory.mk m))).right.obj U) := x
  have hrest := DFunLike.congr_fun (presheafPolynomialStageEquiv_restriction f.hom g (k + 1)) x'
  obtain ⟨hU, hV, hmap⟩ := polynomialResolution_map_standardTower sq (k + 1)
  have hsq := Stacks.CommAlgCat.standardResolutionSquareMap_apply.{u, u, u} sq k
    (stageToStandardEquiv f U k x)
  rw [hsq]
  change eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u} _ _ k).symm
      (eqToHom hV (PresheafPolynomial.stageEquiv f.hom V (k + 1) _)) = _
  have hrest' : PresheafPolynomial.stageEquiv f.hom V (k + 1)
        (((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).left.right.map g x) =
      TauCeti.PolynomialResolution.map
        (B := Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)
        (C := Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f V)
        sq.base sq.map (k + 1)
        (PresheafPolynomial.stageEquiv f.hom U (k + 1) x') := hrest.symm
  rw [hrest', hmap]
  congr 2
  have ht : (eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u}
        (A.obj.obj U) (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).symm ≫
      eqToHom (Stacks.CommAlgCat.standardResolution_obj_eq_standardTower.{u, u}
        (A.obj.obj U) (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k)) = 𝟙 _ := by
    rw [eqToHom_trans, eqToHom_refl]
  exact (ConcreteCategory.congr_hom ht (eqToHom hU (PresheafPolynomial.stageEquiv f.hom U (k + 1) x'))).symm

private def augmentedToSectionwiseDeriv (k : ℕ) :
    let P := (presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)
    PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
        (R := B.obj ⋙ forget₂ CommRingCat RingCat.{u})
        (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).obj
        (Stacks.CategoryTheory.Sheaf.sectionwiseCotangentTerm.{u, u, u} J f (-(k : ℤ)))) P.left.hom :=
  let P := (presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)
  { d := fun {U} => AddMonoidHom.mk'
      (fun x => (Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).inv
        (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋k⦌)
          (stageToStandardEquiv f U k x)))
      (fun x y => by
        rw [map_add, Stacks.CommAlgCat.cotangentTermDifferential_add, map_add]
        rfl)
    d_mul := fun {U} x y => by
      change (Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} _ _ k).inv
          (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _
            (stageToStandardEquiv f U k (x * y))) =
        P.hom.right.app U x • (Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} _ _ k).inv
            (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _
              (stageToStandardEquiv f U k y)) +
          P.hom.right.app U y • (Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} _ _ k).inv
            (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _
              (stageToStandardEquiv f U k x))
      rw [map_mul, Stacks.CommAlgCat.cotangentTermDifferential_mul,
        stageToStandardEquiv_aug, stageToStandardEquiv_aug, map_add, map_smul, map_smul]
    d_app := fun {U} a => by
      change (Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} _ _ k).inv
          (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _
            (stageToStandardEquiv f U k (P.left.hom.app U a))) = 0
      rw [stageToStandardEquiv_algebraMap,
        Stacks.CommAlgCat.cotangentTermDifferential_algebraMap, map_zero]
    d_map := fun {U V} g x => by
      let eV := Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj V)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f V) k
      change eV.inv
          (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _
            (stageToStandardEquiv f V k (P.left.right.map g x))) =
        (Stacks.CommAlgCat.squareCotangentComplexMap.{u, u, u}
            (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare J f g)).f (-(k : ℤ))
          ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} _ _ k).inv
            (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _
              (stageToStandardEquiv f U k x)))
      rw [stageToStandardEquiv_restriction]
      have h := Stacks.CommAlgCat.squareCotangentComplexMap_differential.{u, u, u}
        (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare J f g) k
        (stageToStandardEquiv f U k x)
      have h' := congrArg eV.inv h
      exact h'.symm.trans (ConcreteCategory.congr_hom eV.hom_inv_id _) }

private def augmentedModuleToSectionwiseTerm (k : ℕ) :
    (presheafCotangentSimplicialModule f.hom).obj (op ⦋k⦌) ⟶
      Stacks.CategoryTheory.Sheaf.sectionwiseCotangentTerm.{u, u, u} J f (-(k : ℤ)) :=
  let P := (presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)
  ((PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B.obj ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))).homEquiv _ _).symm
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P.left.hom).desc
      (augmentedToSectionwiseDeriv f k))

private theorem augmentedModuleToSectionwiseTerm_generator (k : ℕ) (U : Cᵒᵖ)
    (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).left.right.obj U) :
    (augmentedModuleToSectionwiseTerm f k).app U
        (PresheafCotangent.generator ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)) U x) =
      (Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).inv
        (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋k⦌)
          (stageToStandardEquiv f U k x)) := by
  let P := (presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)
  let adj := PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := 𝟭 C)
    (R := B.obj ⋙ forget₂ CommRingCat RingCat.{u})
    (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{u})
    (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat))
  have h := (adj.homEquiv
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' P.left.hom)
      (Stacks.CategoryTheory.Sheaf.sectionwiseCotangentTerm.{u, u, u} J f (-(k : ℤ)))).apply_symm_apply
      ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P.left.hom).desc
        (augmentedToSectionwiseDeriv f k))
  change adj.homEquiv _ _ (augmentedModuleToSectionwiseTerm f k) = _ at h
  erw [Adjunction.homEquiv_unit] at h
  have h1 := congrArg (fun m => m.app U
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' P.left.hom).d x)) h
  have h2 := PresheafOfModulesOfCommRing.Derivation.congr_d
    ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' P.left.hom).fac
      (augmentedToSectionwiseDeriv f k)) x
  exact h1.trans h2

private def sectionwiseTermToAugmentedModuleApp (k : ℕ) (U : Cᵒᵖ) :
    Stacks.CommAlgCat.cotangentTerm.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋k⦌) ⟶
      ((presheafCotangentSimplicialModule f.hom).obj (op ⦋k⦌)).obj U :=
  let P := (presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)
  Stacks.CommAlgCat.cotangentTermDesc.{u, u} (A.obj.obj U)
    (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋k⦌)
    ((PresheafCotangent.augmentedModule P).obj U)
    (AddMonoidHom.mk' (fun p => PresheafCotangent.generator P U
        ((stageToStandardEquiv f U k).symm p)) (fun x y => by
      rw [map_add, PresheafCotangent.generator_add]))
    (fun x y => by
      change PresheafCotangent.generator P U ((stageToStandardEquiv f U k).symm (x * y)) = _
      rw [map_mul, PresheafCotangent.generator_mul]
      rw [stageToStandardEquiv_aug, stageToStandardEquiv_aug,
        RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      rfl)
    (fun a => by
      change PresheafCotangent.generator P U
          ((stageToStandardEquiv f U k).symm (algebraMap (A.obj.obj U) _ a)) = 0
      rw [← stageToStandardEquiv_algebraMap, RingEquiv.symm_apply_apply,
        PresheafCotangent.generator_algebraMap])

private theorem sectionwiseTermToAugmentedModuleApp_differential (k : ℕ) (U : Cᵒᵖ)
    (p : (Stacks.CommAlgCat.standardResolution.{u, u} (A.obj.obj U)
      (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).left.obj (op ⦋k⦌)) :
    sectionwiseTermToAugmentedModuleApp f k U
        (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋k⦌) p) =
      PresheafCotangent.generator ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)) U
        ((stageToStandardEquiv f U k).symm p) :=
  Stacks.CommAlgCat.cotangentTermDesc_differential _ _ _ _ _ _ _ p

private def sectionwiseTermToAugmentedModule (k : ℕ) :
    Stacks.CategoryTheory.Sheaf.sectionwiseCotangentTerm.{u, u, u} J f (-(k : ℤ)) ⟶
      (presheafCotangentSimplicialModule f.hom).obj (op ⦋k⦌) :=
  let P := (presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)
  { app := fun U =>
      (Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).hom ≫
        sectionwiseTermToAugmentedModuleApp f k U
    naturality := fun {U V} g => by
      let eU := Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k
      let eV := Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj V)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f V) k
      apply (cancel_epi eU.inv).1
      refine Stacks.CommAlgCat.cotangentTerm_hom_ext.{u, u} _ _ _ _ _ fun p => ?_
      have hsq := Stacks.CommAlgCat.squareCotangentComplexMap_differential.{u, u, u}
        (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare J f g) k p
      change sectionwiseTermToAugmentedModuleApp f k V
          (eV.hom ((Stacks.CommAlgCat.squareCotangentComplexMap.{u, u, u}
            (Stacks.CategoryTheory.Sheaf.sectionsRestrictionSquare J f g)).f (-(k : ℤ))
            (eU.inv (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _ p)))) =
        (PresheafCotangent.augmentedModule P).map g
          (sectionwiseTermToAugmentedModuleApp f k U
            (eU.hom (eU.inv (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _ p))))
      rw [hsq, Iso.inv_hom_id_apply,
        sectionwiseTermToAugmentedModuleApp_differential,
        sectionwiseTermToAugmentedModuleApp_differential,
        ← PresheafCotangent.generator_map]
      congr 1
      apply (stageToStandardEquiv f V k).injective
      rw [RingEquiv.apply_symm_apply, stageToStandardEquiv_restriction,
        RingEquiv.apply_symm_apply] }

private theorem sectionwiseTermToAugmentedModule_differential (k : ℕ) (U : Cᵒᵖ)
    (p : (Stacks.CommAlgCat.standardResolution.{u, u} (A.obj.obj U)
      (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).left.obj (op ⦋k⦌)) :
    (sectionwiseTermToAugmentedModule f k).app U
        ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).inv
          (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} (A.obj.obj U)
            (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋k⦌) p)) =
      PresheafCotangent.generator ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)) U
        ((stageToStandardEquiv f U k).symm p) := by
  change sectionwiseTermToAugmentedModuleApp f k U
      ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} _ _ k).hom
        ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} _ _ k).inv
          (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _ p))) = _
  rw [Iso.inv_hom_id_apply, sectionwiseTermToAugmentedModuleApp_differential]

/-- The degreewise isomorphism between the `k`-th term of the presheaf cotangent simplicial
module of `f` and the `k`-th sectionwise cotangent term of `f`. -/
def augmentedModuleIsoSectionwiseTerm (k : ℕ) :
    (presheafCotangentSimplicialModule f.hom).obj (op ⦋k⦌) ≅
      Stacks.CategoryTheory.Sheaf.sectionwiseCotangentTerm.{u, u, u} J f (-(k : ℤ)) where
  hom := augmentedModuleToSectionwiseTerm f k
  inv := sectionwiseTermToAugmentedModule f k
  hom_inv_id := by
    apply PresheafCotangent.augmentedModule_hom_ext
    intro U x
    change (sectionwiseTermToAugmentedModule f k).app U
        ((augmentedModuleToSectionwiseTerm f k).app U
          (PresheafCotangent.generator _ U x)) =
      PresheafCotangent.generator _ U x
    rw [augmentedModuleToSectionwiseTerm_generator,
      sectionwiseTermToAugmentedModule_differential, RingEquiv.symm_apply_apply]
  inv_hom_id := by
    ext1 U
    let eU := Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
      (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k
    apply (cancel_epi eU.inv).1
    refine Stacks.CommAlgCat.cotangentTerm_hom_ext.{u, u} _ _ _ _ _ fun p => ?_
    change (augmentedModuleToSectionwiseTerm f k).app U
        ((sectionwiseTermToAugmentedModule f k).app U
          (eU.inv (Stacks.CommAlgCat.cotangentTermDifferential _ _ _ p))) =
      eU.inv (Stacks.CommAlgCat.cotangentTermDifferential _ _ _ p)
    rw [sectionwiseTermToAugmentedModule_differential,
      augmentedModuleToSectionwiseTerm_generator, RingEquiv.apply_symm_apply]

/-- The isomorphism `augmentedModuleIsoSectionwiseTerm` sends the generator of `x` to the pure
differential of the standard-resolution element corresponding to `x`. -/
theorem augmentedModuleIsoSectionwiseTerm_hom_generator (k : ℕ) (U : Cᵒᵖ)
    (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)).left.right.obj U) :
    (augmentedModuleIsoSectionwiseTerm f k).hom.app U
        (PresheafCotangent.generator ((presheafCotangentAugmentedStages f.hom).obj (op ⦋k⦌)) U x) =
      Stacks.CategoryTheory.Sheaf.sectionwiseDifferential J f k U
        (stageToStandardEquiv f U k x) :=
  augmentedModuleToSectionwiseTerm_generator f k U x

private theorem augmentedModuleIsoSectionwiseTerm_delta (k : ℕ) (j : Fin (k + 2)) (U : Cᵒᵖ)
    (m : ((presheafCotangentSimplicialModule f.hom).obj (op ⦋k + 1⦌)).obj U) :
    (Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
      (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).hom
      ((augmentedModuleIsoSectionwiseTerm f k).hom.app U
        (((presheafCotangentSimplicialModule f.hom).δ j).app U m)) =
      ((Stacks.CommAlgCat.cotangentSimplicialModule.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).object.δ j)
        ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (k + 1)).hom
          ((augmentedModuleIsoSectionwiseTerm f (k + 1)).hom.app U m)) := by
  let eUk := Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
    (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k
  let eUk1 := Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
    (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (k + 1)
  let hTo : ((presheafCotangentSimplicialModule f.hom).obj (op ⦋k⦌)).obj U ⟶
      (Stacks.CommAlgCat.cotangentComplex.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).X (-(k : ℤ)) :=
    (augmentedModuleToSectionwiseTerm f k).app U
  let hFrom1 : (Stacks.CommAlgCat.cotangentComplex.{u, u} (A.obj.obj U)
      (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).X (-((k + 1 : ℕ) : ℤ)) ⟶
      ((presheafCotangentSimplicialModule f.hom).obj (op ⦋k + 1⦌)).obj U :=
    (sectionwiseTermToAugmentedModule f (k + 1)).app U
  let δPres : ((presheafCotangentSimplicialModule f.hom).obj (op ⦋k + 1⦌)).obj U ⟶
      ((presheafCotangentSimplicialModule f.hom).obj (op ⦋k⦌)).obj U :=
    ((presheafCotangentSimplicialModule f.hom).δ j).app U
  have hMap : (eUk1.inv ≫ hFrom1 ≫ δPres ≫ hTo ≫ eUk.hom :
      Stacks.CommAlgCat.cotangentTerm.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋k + 1⦌) ⟶
      Stacks.CommAlgCat.cotangentTerm.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (op ⦋k⦌)) =
      (Stacks.CommAlgCat.cotangentSimplicialModule.{u, u} (A.obj.obj U)
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).object.δ j := by
    refine Stacks.CommAlgCat.cotangentTerm_hom_ext.{u, u} _ _ _ _ _ fun p => ?_
    change eUk.hom ((augmentedModuleToSectionwiseTerm f k).app U
        (((presheafCotangentSimplicialModule f.hom).δ j).app U
          ((sectionwiseTermToAugmentedModule f (k + 1)).app U
            (eUk1.inv (Stacks.CommAlgCat.cotangentTermDifferential.{u, u} _ _ _ p))))) = _
    rw [sectionwiseTermToAugmentedModule_differential]
    change eUk.hom ((augmentedModuleToSectionwiseTerm f k).app U
        ((PresheafCotangent.augmentedModuleMap ((presheafCotangentAugmentedStages f.hom).δ j)).app U
          (PresheafCotangent.generator _ U ((stageToStandardEquiv f U (k + 1)).symm p)))) = _
    rw [PresheafCotangent.augmentedModuleMap_generator,
      augmentedModuleToSectionwiseTerm_generator,
      Iso.inv_hom_id_apply,
      stageToStandardEquiv_delta,
      RingEquiv.apply_symm_apply]
    erw [Stacks.CommAlgCat.cotangentSimplicialModule_map_differential]
    rfl
  have hm : hFrom1 (eUk1.inv (eUk1.hom ((augmentedModuleIsoSectionwiseTerm f (k + 1)).hom.app U m))) = m := by
    erw [eUk1.hom_inv_id_apply]
    exact congrArg (fun η => η.app U m) (augmentedModuleIsoSectionwiseTerm f (k + 1)).hom_inv_id
  have hApp := ConcreteCategory.congr_hom hMap
    (eUk1.hom ((augmentedModuleIsoSectionwiseTerm f (k + 1)).hom.app U m))
  change eUk.hom (hTo (δPres (hFrom1 (eUk1.inv
      (eUk1.hom ((augmentedModuleIsoSectionwiseTerm f (k + 1)).hom.app U m)))))) = _ at hApp
  rw [hm] at hApp
  exact hApp

private theorem addCommGrpCat_sum_apply {X Y : AddCommGrpCat.{u}} {ι : Type}
    (s : Finset ι) (g : ι → (X ⟶ Y)) (v : X) :
    ((∑ a ∈ s, g a) : X ⟶ Y).hom v = ∑ a ∈ s, (g a).hom v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg (g a v + ·) ih

private theorem moduleCat_sum_apply {R0 : Type u} [Ring R0] {M N : ModuleCat.{u} R0}
    {ι : Type} (s : Finset ι) (g : ι → (M ⟶ N)) (v : M) :
    (∑ a ∈ s, g a) v = ∑ a ∈ s, (g a) v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg (g a v + ·) ih

private theorem alternatingFaceMap_d_moduleCat_apply {R0 : Type u} [Ring R0]
    (S : SimplicialObject (ModuleCat.{u} R0)) (k : ℕ) (v : S.obj (op ⦋k + 1⦌)) :
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} R0)).obj S).d (k + 1) k v =
      ∑ j : Fin (k + 2), (-1 : ℤ) ^ (j : ℕ) • (S.δ j) v := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD]
  exact moduleCat_sum_apply Finset.univ (fun j : Fin (k + 2) => (-1 : ℤ) ^ (j : ℕ) • S.δ j) v

private def presheafAbComplexIsoSectionwise :
    (((AlgebraicTopology.alternatingFaceMapComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u})).obj
        (presheafCotangentSimplicialModule f.hom ⋙
          PresheafOfModules.toPresheaf.{u} (ringCatSheaf B).obj)).extend
      ComplexShape.embeddingDownNat) ≅
    Stacks.CategoryTheory.Sheaf.sectionwiseCotangentPresheafComplex.{u, u, u} J f := by
  let K := (AlgebraicTopology.alternatingFaceMapComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u})).obj
      (presheafCotangentSimplicialModule f.hom ⋙
        PresheafOfModules.toPresheaf.{u} (ringCatSheaf B).obj)
  let L := K.extend ComplexShape.embeddingDownNat
  let R := Stacks.CategoryTheory.Sheaf.sectionwiseCotangentPresheafComplex.{u, u, u} J f
  let isoNeg (k : ℕ) : L.X (-(k : ℤ)) ≅ R.X (-(k : ℤ)) :=
    (HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
        (by simp : (ComplexShape.embeddingDownNat).f k = -(k : ℤ))) ≪≫
      ((PresheafOfModules.toPresheaf.{u} (ringCatSheaf B).obj).mapIso
        (augmentedModuleIsoSectionwiseTerm f k)) ≪≫
      eqToIso (Stacks.CategoryTheory.Sheaf.sectionwiseCotangentTerm_presheaf.{u, u, u} J f (-(k : ℤ)))
  have isZeroPos (i : ℤ) (hi : 0 < i) : IsZero (L.X i) ∧ IsZero (R.X i) := by
    constructor
    · exact HomologicalComplex.isZero_extend_X K ComplexShape.embeddingDownNat i fun n hn => by
        simp only [ComplexShape.embeddingDownNat_f] at hn; omega
    · rw [Functor.isZero_iff]
      intro U
      exact (forget₂ (ModuleCat.{u} (B.obj.obj U)) AddCommGrpCat.{u}).map_isZero
        (Stacks.CommAlgCat.cotangentComplex_isZero_pos.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) i hi)
  let compIso (i : ℤ) : L.X i ≅ R.X i :=
    if hi : 0 < i then (isZeroPos i hi).1.iso (isZeroPos i hi).2
    else
      have hEq : i = -((-i).toNat : ℤ) := by omega
      eqToIso (congrArg L.X hEq) ≪≫ isoNeg (-i).toNat ≪≫ eqToIso (congrArg R.X hEq.symm)
  have compIso_neg (m : ℕ) : compIso (-(m : ℤ)) = isoNeg m := by
    have hnot : ¬ (0 < -(m : ℤ)) := by omega
    have hto : (- -(m : ℤ)).toNat = m := by omega
    have haux : ∀ (n : ℕ) (hnm : n = m) (hEq : -(m : ℤ) = -(n : ℤ)),
        eqToIso (congrArg L.X hEq) ≪≫ isoNeg n ≪≫ eqToIso (congrArg R.X hEq.symm) = isoNeg m := by
      rintro _ rfl _
      simp
    simp only [compIso, dite_eq_right_of_eq_false (eq_false hnot)]
    exact haux (- -(m : ℤ)).toNat hto (by omega)
  refine HomologicalComplex.Hom.isoOfComponents compIso fun i j hij => ?_
  have hrel : i + 1 = j := hij
  subst hrel
  by_cases hi : 0 < i
  · exact (isZeroPos i hi).1.eq_of_src _ _
  · by_cases hi1 : 0 < i + 1
    · exact (isZeroPos (i + 1) hi1).2.eq_of_tgt _ _
    · have hk : ∃ k : ℕ, i = -((k + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
      obtain ⟨k, rfl⟩ := hk
      have hsucc : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
      have hci : compIso (-((k + 1 : ℕ) : ℤ)) = isoNeg (k + 1) := compIso_neg (k + 1)
      have hcj : compIso (-((k + 1 : ℕ) : ℤ) + 1) =
          eqToIso (congrArg L.X hsucc) ≪≫ isoNeg k ≪≫ eqToIso (congrArg R.X hsucc.symm) := by
        have : ∀ (z : ℤ) (hz : z = -(k : ℤ)),
            compIso z = eqToIso (congrArg L.X hz) ≪≫ isoNeg k ≪≫ eqToIso (congrArg R.X hz.symm) := by
          rintro _ rfl
          simpa using compIso_neg k
        exact this _ hsucc
      rw [hci, hcj]
      ext U x
      have hL_d : L.d (-((k + 1 : ℕ) : ℤ)) (-((k + 1 : ℕ) : ℤ) + 1) =
          (HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat (by simp)).hom ≫
            K.d (k + 1) k ≫
            (HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
              (by simp)).inv :=
        HomologicalComplex.extend_d_eq K ComplexShape.embeddingDownNat (i := k + 1) (j := k)
          (by simp) (by simp)
      let KU := (AlgebraicTopology.alternatingFaceMapComplex _).obj
        (Stacks.CommAlgCat.cotangentSimplicialModule.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).object
      have hR_d : (R.d (-((k + 1 : ℕ) : ℤ)) (-((k + 1 : ℕ) : ℤ) + 1)).app U =
          (forget₂ (ModuleCat.{u} (B.obj.obj U)) AddCommGrpCat.{u}).map
            ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
              (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) (k + 1)).hom ≫
              KU.d (k + 1) k ≫
              (HomologicalComplex.extendXIso KU (ComplexShape.embeddingUpIntLE (0 : ℤ))
                (by simp)).inv) := by
        change (forget₂ (ModuleCat.{u} (B.obj.obj U)) AddCommGrpCat.{u}).map
            ((KU.extend (ComplexShape.embeddingUpIntLE (0 : ℤ))).d
              (-((k + 1 : ℕ) : ℤ)) (-((k + 1 : ℕ) : ℤ) + 1)) = _
        congr 1
        exact HomologicalComplex.extend_d_eq KU (ComplexShape.embeddingUpIntLE (0 : ℤ))
          (i := k + 1) (j := k) (by simp) (by simp)
      have hL_eval : (L.d (-((k + 1 : ℕ) : ℤ)) (-((k + 1 : ℕ) : ℤ) + 1)).app U x =
          ((HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
              (by simp : ComplexShape.embeddingDownNat.f k = -((k + 1 : ℕ) : ℤ) + 1)).inv.app U)
            (∑ j : Fin (k + 2), (-1 : ℤ) ^ (j : ℕ) •
              ((presheafCotangentSimplicialModule f.hom).δ j).app U
                (((HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
                  (by simp : ComplexShape.embeddingDownNat.f (k + 1) = -((k + 1 : ℕ) : ℤ))).hom.app U) x)) := by
        rw [hL_d]
        simp only [NatTrans.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
        congr 1
        have hd : (K.d (k + 1) k).app U =
            ∑ j : Fin (k + 2), (-1 : ℤ) ^ (j : ℕ) •
              ((PresheafOfModules.toPresheaf.{u} (ringCatSheaf B).obj).map
                ((presheafCotangentSimplicialModule f.hom).δ j)).app U := by
          simp only [K, AlgebraicTopology.alternatingFaceMapComplex_obj_d,
            AlgebraicTopology.AlternatingFaceMapComplex.objD, NatTrans.app_sum, NatTrans.app_zsmul]
          rfl
        rw [hd]
        refine (addCommGrpCat_sum_apply Finset.univ (fun j : Fin (k + 2) => (-1 : ℤ) ^ (j : ℕ) •
          ((PresheafOfModules.toPresheaf.{u} (ringCatSheaf B).obj).map
            ((presheafCotangentSimplicialModule f.hom).δ j)).app U) _).trans ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rfl
      set y := ((HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
        (by simp : ComplexShape.embeddingDownNat.f (k + 1) = -((k + 1 : ℕ) : ℤ))).hom.app U) x
      have hcancelL : ∀ z,
          (HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
            (by simp : ComplexShape.embeddingDownNat.f k = -(k : ℤ))).hom.app U
            ((eqToHom (congrArg L.X hsucc)).app U
              ((HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
                (by simp : ComplexShape.embeddingDownNat.f k = -((k + 1 : ℕ) : ℤ) + 1)).inv.app U z)) = z := by
        intro z
        have haux : ∀ (w : ℤ) (hw : w = -(k : ℤ)),
            (HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
              (by simp [hw] : ComplexShape.embeddingDownNat.f k = w)).inv ≫
            eqToHom (congrArg L.X hw) ≫
            (HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
              (by simp : ComplexShape.embeddingDownNat.f k = -(k : ℤ))).hom = 𝟙 _ := by
          rintro _ rfl
          simp
        exact congrArg (fun η => η.app U z) (haux _ hsucc)
      have hcancelR : ∀ (z : (Stacks.CategoryTheory.Sheaf.sectionwiseCotangentTerm.{u, u, u} J f (-(k : ℤ))).obj U),
          (eqToHom (congrArg R.X hsucc.symm)).app U z =
          (HomologicalComplex.extendXIso KU (ComplexShape.embeddingUpIntLE (0 : ℤ))
            (by simp : (ComplexShape.embeddingUpIntLE (0 : ℤ)).f k = -((k + 1 : ℕ) : ℤ) + 1)).inv
            ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
              (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).hom z) := by
        have haux : ∀ (w : ℤ) (hw : -(k : ℤ) = w) (z : (R.X (-(k : ℤ))).obj U),
            (eqToHom (congrArg R.X hw)).app U z =
            (HomologicalComplex.extendXIso KU (ComplexShape.embeddingUpIntLE (0 : ℤ))
              (by simpa using hw : (ComplexShape.embeddingUpIntLE (0 : ℤ)).f k = w)).inv
              ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} (A.obj.obj U)
                (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U) k).hom z) := by
          rintro _ rfl z
          exact (Iso.hom_inv_id_apply
            (HomologicalComplex.extendXIso KU (ComplexShape.embeddingUpIntLE (0 : ℤ))
              (by simp : (ComplexShape.embeddingUpIntLE (0 : ℤ)).f k = -(k : ℤ))) z).symm
        exact fun z => haux _ hsucc.symm z
      change (R.d (-((k + 1 : ℕ) : ℤ)) (-((k + 1 : ℕ) : ℤ) + 1)).app U
          ((augmentedModuleIsoSectionwiseTerm f (k + 1)).hom.app U y) =
        (eqToHom (congrArg R.X hsucc.symm)).app U
          ((augmentedModuleIsoSectionwiseTerm f k).hom.app U
            ((HomologicalComplex.extendXIso K ComplexShape.embeddingDownNat
              (by simp : ComplexShape.embeddingDownNat.f k = -(k : ℤ))).hom.app U
              ((eqToHom (congrArg L.X hsucc)).app U
                ((L.d (-((k + 1 : ℕ) : ℤ)) (-((k + 1 : ℕ) : ℤ) + 1)).app U x))))
      rw [hL_eval, hcancelL]
      erw [hcancelR]
      rw [hR_d]
      change (HomologicalComplex.extendXIso KU (ComplexShape.embeddingUpIntLE (0 : ℤ))
          (by simp : (ComplexShape.embeddingUpIntLE (0 : ℤ)).f k = -((k + 1 : ℕ) : ℤ) + 1)).inv
          (KU.d (k + 1) k
            ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} _ _ (k + 1)).hom
              ((augmentedModuleIsoSectionwiseTerm f (k + 1)).hom.app U y))) =
        (HomologicalComplex.extendXIso KU (ComplexShape.embeddingUpIntLE (0 : ℤ))
          (by simp : (ComplexShape.embeddingUpIntLE (0 : ℤ)).f k = -((k + 1 : ℕ) : ℤ) + 1)).inv
          ((Stacks.CommAlgCat.cotangentComplex_degreeIso.{u, u} _ _ k).hom
            ((augmentedModuleIsoSectionwiseTerm f k).hom.app U
              (∑ j : Fin (k + 2), (-1 : ℤ) ^ (j : ℕ) •
                ((presheafCotangentSimplicialModule f.hom).δ j).app U y)))
      congr 1
      rw [map_sum]
      erw [map_sum]
      refine (alternatingFaceMap_d_moduleCat_apply
        (Stacks.CommAlgCat.cotangentSimplicialModule.{u, u} (A.obj.obj U)
          (Stacks.CategoryTheory.Sheaf.sectionsAlgebra J f U)).object k _).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul]
      erw [map_zsmul]
      congr 1
      exact (augmentedModuleIsoSectionwiseTerm_delta f k j U y).symm

/-- The project cotangent complex of a map of sheaves of rings, viewed as a complex
of sheaves of abelian groups, is isomorphic to StacksFrontier's `cotangentComplexAb`. -/
private def cotangentCochainComplexToSheafIso
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ((SheafOfModules.toSheaf.{u} (ringCatSheaf B)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (cotangentCochainComplexOfSheafMap f) ≅
      Stacks.CategoryTheory.Sheaf.cotangentComplexAb.{u, u, u} J f := by
  let S := presheafCotangentSimplicialModule f.hom
  let shM := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf B).obj)
  let toSh := SheafOfModules.toSheaf.{u} (ringCatSheaf B)
  let toPr := PresheafOfModules.toPresheaf.{u} (ringCatSheaf B).obj
  let shAb := presheafToSheaf J AddCommGrpCat.{u}
  haveI : shAb.Additive := inferInstance
  -- Move toSheaf inside extend and alternatingFaceMapComplex.
  let e1 : (toSh.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (cotangentCochainComplexOfSheafMap f) ≅
      ((toSh.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ shM))).extend
        ComplexShape.embeddingDownNat :=
    (Stacks.HomologicalComplex.mapHomologicalComplexExtendIso toSh
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ shM))
      ComplexShape.embeddingDownNat).symm
  let e2 : (toSh.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ shM)) ≅
      (AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ shM ⋙ toSh) :=
    (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso toSh).app (S ⋙ shM)
  let e3 : (AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ shM ⋙ toSh) ≅
      (AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ toPr ⋙ shAb) :=
    (AlgebraicTopology.alternatingFaceMapComplex _).mapIso
      (Functor.isoWhiskerLeft S (PresheafOfModules.sheafificationCompToSheaf (𝟙 (ringCatSheaf B).obj)))
  let e4 : (AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ toPr ⋙ shAb) ≅
      (shAb.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ toPr)) :=
    ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso shAb).app
      (S ⋙ toPr)).symm
  let e5 : (((shAb.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ toPr))).extend
      ComplexShape.embeddingDownNat) ≅
      (shAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ toPr)).extend
          ComplexShape.embeddingDownNat) :=
    Stacks.HomologicalComplex.mapHomologicalComplexExtendIso shAb
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj (S ⋙ toPr))
      ComplexShape.embeddingDownNat
  exact e1 ≪≫
    ((ComplexShape.embeddingDownNat).extendFunctor _).mapIso (e2 ≪≫ e3 ≪≫ e4) ≪≫
    e5 ≪≫
    (shAb.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso (presheafAbComplexIsoSectionwise f) ≪≫
    Stacks.CategoryTheory.Sheaf.sheafifiedSectionwiseCotangentComplexIso.{u, u, u} J f

/-- On any small site `(C, J)` and map `f : A ⟶ B` of sheaves of commutative rings,
vanishing of `H^i` of StacksFrontier's `cotangentComplexAb J f` implies vanishing of
`H^i` of the project's `cotangentCochainComplexOfSheafMap f`. -/
private theorem isZero_homology_cotangentCochainComplexOfSheafMap_of_cotangentComplexAb
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (i : ℤ)
    (h : Limits.IsZero ((Stacks.CategoryTheory.Sheaf.cotangentComplexAb.{u, u, u} J f).homology i)) :
    Limits.IsZero ((cotangentCochainComplexOfSheafMap f).homology i) := by
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u} J
  let toSh := SheafOfModules.toSheaf.{u} (ringCatSheaf B)
  have : toSh.PreservesHomology := Stacks.SheafOfModules.preservesHomology_toSheaf (ringCatSheaf B)
  have h1 : Limits.IsZero
      ((((toSh.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (cotangentCochainComplexOfSheafMap f)).homology i)) :=
    h.of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso
      (cotangentCochainComplexToSheafIso f))
  have h2 : Limits.IsZero (toSh.obj ((cotangentCochainComplexOfSheafMap f).homology i)) :=
    h1.of_iso (Stacks.ExactHomology.mapHomologicalComplexHomologyIso toSh
      (cotangentCochainComplexOfSheafMap f) i).symm
  let X := (cotangentCochainComplexOfSheafMap f).homology i
  have h0 : Limits.IsZero (toSh.obj (0 : SheafOfModules.{u} (ringCatSheaf B))) :=
    toSh.map_isZero (Limits.isZero_zero _)
  have : IsIso (toSh.map (0 : X ⟶ 0)) := by
    rw [h2.eq_of_src (toSh.map (0 : X ⟶ 0)) (h2.iso h0).hom]
    infer_instance
  have : IsIso (0 : X ⟶ 0) := isIso_of_reflects_iso (0 : X ⟶ 0) toSh
  exact (Limits.isZero_zero _).of_iso (asIso (0 : X ⟶ 0))

/-- On any small site `(C, J)` and map `f : A ⟶ B` of sheaves of commutative rings,
vanishing of `H^i` of StacksFrontier's `cotangentComplex J f` implies vanishing of
`H^i` of the project's `cotangentCochainComplexOfSheafMap f`. -/
theorem isZero_homology_cotangentCochainComplexOfSheafMap_of_stacks
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (i : ℤ)
    (h : Limits.IsZero ((Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J f).homology i)) :
    Limits.IsZero ((cotangentCochainComplexOfSheafMap f).homology i) := by
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u} J
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, u, u} J
  let toShS := SheafOfModules.toSheaf.{u}
    (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B)
  have : toShS.PreservesHomology := Stacks.SheafOfModules.preservesHomology_toSheaf _
  have hAb : Limits.IsZero
      ((Stacks.CategoryTheory.Sheaf.cotangentComplexAb.{u, u, u} J f).homology i) :=
    (toShS.map_isZero h).of_iso
      (Stacks.ExactHomology.mapHomologicalComplexHomologyIso toShS
        (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J f) i)
  exact isZero_homology_cotangentCochainComplexOfSheafMap_of_cotangentComplexAb f i hAb

end SameSite

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import Mathlib.CategoryTheory.Monoidal.Mod
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.AffineScheme

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.DiagonalizableGroup HodgeAtoms.Stack
open CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The unit given by a character at a point of the split torus is the pullback of the monomial
of that character. -/
theorem charUnit_eq_splitTorusMonomial {S : Scheme.{u}} {r : ℕ} {T : Grp (Over S)}
    (split : T ≅ splitTorusOver S (ULift.{u} (Fin r))) (χ : ULift.{u} (Fin r) →₀ ℤ)
    {U : Over S} (g : U ⟶ T.X) :
    (charUnit split χ g).val =
      Scheme.Γ.map (g ≫ split.hom.hom.hom).left.op
        (splitTorusMonomial S (fun i : Fin r => χ ⟨i⟩)) := by
  -- Affine case: the test scheme is `Spec R`.
  have haff : ∀ (R : Type u) [CommRing R] (f : Spec (CommRingCat.of R) ⟶ S)
      (gR : Over.mk f ⟶ T.X),
      (charUnit split χ gR).val =
        Scheme.Γ.map (gR ≫ split.hom.hom.hom).left.op
          (splitTorusMonomial S (fun i : Fin r => χ ⟨i⟩)) := by
    intro R _ f gR
    let : Algebra (ULift.{u} ℤ) R :=
      ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
    let p : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of (ULift.{u} ℤ))) ⟶
        (TauCeti.DiagonalizableGroup.groupScheme (ULift.{u} ℤ)
          (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).X :=
      Over.homMk ((gR ≫ split.hom.hom.hom).left ≫ Limits.pullback.fst _ _)
        (specULiftZIsTerminal.hom_ext _ _)
    let a := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv
      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) p
    have hL : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom (charUnit split χ gR).val =
        a.ofConv (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1) := by
      have h1 := charUnit_affine split χ R f gR
      refine h1.trans ?_
      rw [TauCeti.SplitTorus.characterGroupSchemeMap_def]
      exact (congrArg Units.val
        (TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap
          (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))
          (Multiplicative.ofAdd χ) p)).trans
        (TauCeti.DiagonalizableGroup.schemePointsMulEquiv_apply_coe
          (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) p
          (Multiplicative.ofAdd χ))
    have hspec : ((gR ≫ split.hom.hom.hom).left ≫
          Limits.pullback.fst
            (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) (ULift.{u} (Fin r))).X.hom
            (specULiftZIsTerminal.from S)) ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
          (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) =
        Spec.map (CommRingCat.ofHom a.ofConv.toRingHom) := by
      have ha := (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
        (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) p).trans
        (TauCeti.CommHopfAlgCat.mapMulEquiv_left a)
      exact ha
    have hfun : (fun i : ULift.{u} (Fin r) => χ ⟨i.down⟩) = ⇑χ := by
      funext ⟨i⟩
      rfl
    have hRΓ : Scheme.Γ.map (gR ≫ split.hom.hom.hom).left.op
          (splitTorusMonomial S (fun i : Fin r => χ ⟨i⟩)) =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
          (a.ofConv (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1)) := by
      unfold splitTorusMonomial
      dsimp only
      have hcomp : Scheme.Γ.map (gR ≫ split.hom.hom.hom).left.op
            (Scheme.Γ.map
              (Limits.pullback.fst
                (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) (ULift.{u} (Fin r))).X.hom
                (specULiftZIsTerminal.from S)).op
              (Scheme.Γ.map
                (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
                  (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))).hom.op
                ((Scheme.ΓSpecIso _).inv
                  (MonoidAlgebra.single
                    (TauCeti.SplitTorus.weightCharacter
                      (fun i : ULift.{u} (Fin r) => χ ⟨i.down⟩)) 1)))) =
          Scheme.Γ.map
            (((gR ≫ split.hom.hom.hom).left ≫
                Limits.pullback.fst
                  (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) (ULift.{u} (Fin r))).X.hom
                  (specULiftZIsTerminal.from S)) ≫
              (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{u} ℤ)
                (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))).hom).op
            ((Scheme.ΓSpecIso _).inv
              (MonoidAlgebra.single
                (TauCeti.SplitTorus.weightCharacter
                  (fun i : ULift.{u} (Fin r) => χ ⟨i.down⟩)) 1)) := by
        rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
        rfl
      rw [hcomp]
      simp only [eqToIso.hom]
      rw [hspec]
      have hnat := Scheme.SpecΓIdentity.inv.naturality
        (CommRingCat.ofHom a.ofConv.toRingHom)
      have hnatm : Scheme.Γ.map
            (Spec.map (CommRingCat.ofHom a.ofConv.toRingHom)).op
            ((Scheme.ΓSpecIso _).inv
              (MonoidAlgebra.single
                (TauCeti.SplitTorus.weightCharacter
                  (fun i : ULift.{u} (Fin r) => χ ⟨i.down⟩)) 1)) =
          (Scheme.ΓSpecIso _).inv
            ((CommRingCat.ofHom a.ofConv.toRingHom)
              (MonoidAlgebra.single
                (TauCeti.SplitTorus.weightCharacter
                  (fun i : ULift.{u} (Fin r) => χ ⟨i.down⟩)) 1)) :=
        (ConcreteCategory.congr_hom hnat
          (MonoidAlgebra.single
            (TauCeti.SplitTorus.weightCharacter
              (fun i : ULift.{u} (Fin r) => χ ⟨i.down⟩))
            (1 : ULift.{u} ℤ))).symm
      refine hnatm.trans ?_
      congr 1
      rw [hfun, TauCeti.SplitTorus.weightCharacter_coe]
      rfl
    have hR : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        (Scheme.Γ.map (gR ≫ split.hom.hom.hom).left.op
          (splitTorusMonomial S (fun i : Fin r => χ ⟨i⟩))) =
        a.ofConv (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1) := by
      rw [hRΓ]
      simp
    apply (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective
    rw [hL, hR]
  -- Reduce the general test scheme to its affine open cover.
  apply Scheme.OpenCover.ext_elem _ _ U.left.affineOpenCover.openCover
  intro i
  have hchart := haff ↥(U.left.affineOpenCover.X i)
    (U.left.affineOpenCover.f i ≫ U.hom)
    ((Over.homMk (U.left.affineOpenCover.f i) rfl :
      Over.mk (U.left.affineOpenCover.f i ≫ U.hom) ⟶ U) ≫ g)
  have hright : Scheme.Γ.map
        (((Over.homMk (U.left.affineOpenCover.f i) rfl :
            Over.mk (U.left.affineOpenCover.f i ≫ U.hom) ⟶ U) ≫ g) ≫
          split.hom.hom.hom).left.op
        (splitTorusMonomial S (fun i0 : Fin r => χ ⟨i0⟩)) =
      (U.left.affineOpenCover.f i).appTop.hom
        (Scheme.Γ.map (g ≫ split.hom.hom.hom).left.op
          (splitTorusMonomial S (fun i0 : Fin r => χ ⟨i0⟩))) := by
    rw [Category.assoc, Over.comp_left]
    simp only [Over.homMk_left]
    rw [op_comp, Functor.map_comp, Scheme.Γ_map_op]
    rfl
  have hcomp := charUnit_comp_val split χ
    (Over.homMk (U.left.affineOpenCover.f i) rfl :
      Over.mk (U.left.affineOpenCover.f i ≫ U.hom) ⟶ U) g
  have hchart2 : (U.left.affineOpenCover.f i).appTop.hom (charUnit split χ g).val =
      (U.left.affineOpenCover.f i).appTop.hom
        (Scheme.Γ.map (g ≫ split.hom.hom.hom).left.op
          (splitTorusMonomial S (fun i0 : Fin r => χ ⟨i0⟩))) :=
    hcomp.symm.trans (hchart.trans hright)
  change (U.left.affineOpenCover.f i).appTop.hom (charUnit split χ g).val =
    (U.left.affineOpenCover.f i).appTop.hom
      (Scheme.Γ.map (g ≫ split.hom.hom.hom).left.op
        (splitTorusMonomial S (fun i0 : Fin r => χ ⟨i0⟩)))
  exact hchart2

end HodgeAtoms

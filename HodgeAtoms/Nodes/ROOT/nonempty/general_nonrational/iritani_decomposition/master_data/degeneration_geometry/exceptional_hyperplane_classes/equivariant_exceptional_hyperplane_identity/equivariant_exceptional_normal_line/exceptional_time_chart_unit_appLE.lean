module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Data.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)

@[blueprint "exceptional_time_chart_unit_appLE"]
theorem exceptionalTimeChartUnitAppLE :
    let a0 : pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ⟶
      ProjectiveSpace (Fin 2) S :=
    pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one)
      (terminal.hom_ext _ _)
    let V : (ProjectiveSpace (Fin 2) S).Opens :=
      (pullback.snd (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
    let t : Γ(pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))), ⊤) :=
    Scheme.Hom.appTop (pullback.snd _ _) ((Scheme.ΓSpecIso _).inv
      (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) 1
        (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2))))
    let tV : Γ(ProjectiveSpace (Fin 2) S, V) :=
    Scheme.Hom.appLE (pullback.snd (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) V le_rfl
      ((Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom
        (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) 1
          (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2))))
    ∀ ha0pre : a0 ⁻¹ᵁ V = ⊤, Scheme.Hom.appLE a0 V ⊤ ha0pre.ge tV = t := by
  intro a0' V' t' tV' ha0pre
  set mk1 : HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) :=
    HomogeneousLocalization.Away.mk
      (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) 1
      (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)) with hmkdef
  set sbasic : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) :=
    (Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom mk1 with hsdef
  set a0 : pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ⟶
      ProjectiveSpace (Fin 2) S :=
    pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ Proj.awayι
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one)
      (terminal.hom_ext _ _) with ha0def
  set t : Γ(pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))), ⊤) :=
    Scheme.Hom.appTop (pullback.snd _ _) ((Scheme.ΓSpecIso _).inv mk1) with htdef
  set V : (ProjectiveSpace (Fin 2) S).Opens :=
    (pullback.snd (terminal.from S)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) with hVdef
  set tV : Γ(ProjectiveSpace (Fin 2) S, V) :=
    Scheme.Hom.appLE (pullback.snd (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) V le_rfl sbasic with htVdef
  show Scheme.Hom.appLE a0 V ⊤ ha0pre.ge tV = t
  have hcomp : a0 ≫ pullback.snd (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) =
      pullback.snd (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one := by
    rw [ha0def]
    exact pullback.lift_snd _ _ _
  have hι0pre : Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) = ⊤ := by
    have h := Proj.opensRange_awayι
      (𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (f := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one
    rw [← h]
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
  have hθaway : (Proj.basicOpenIsoSpec
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one =
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).ι := by
    rw [← Proj.basicOpenIsoSpec_inv_ι
      (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one,
      ← CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.id_comp]
  have happTop_eq_appLE : ∀ y : Γ(Spec (CommRingCat.of
        (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))), ⊤),
      (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom.appTop y =
      (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom.appLE
        ⊤ ⊤ le_top y := by
    intro y
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop,
      CategoryTheory.ConcreteCategory.comp_apply]
    simp <;> rfl
  have hinj : Function.Injective
      ((Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom.appTop) := by
    intro x y hxy
    have h2 := congrArg (fun z => (Proj.basicOpenIsoSpec
      (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).inv.appTop z) hxy
    simpa only [← CategoryTheory.ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
      Iso.inv_hom_id, Scheme.Hom.id_appTop, CategoryTheory.ConcreteCategory.id_apply] using h2
  have hιtop : ∀ e : (⊤ : (Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).toScheme.Opens) ≤
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).ι ⁻¹ᵁ
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))),
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).ι.appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ e =
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).topIso.inv := by
    intro e
    rw [Scheme.Opens.ι_appLE]
    simp only [Scheme.Opens.topIso]
    congr 1
  have hinner : (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ hι0pre.ge sbasic =
      (Scheme.ΓSpecIso _).inv mk1 := by
    apply hinj
    have eL : (Proj.basicOpenIsoSpec
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom.appTop
        ((Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).appLE
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ hι0pre.ge sbasic) =
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).topIso.inv sbasic := by
      rw [happTop_eq_appLE]
      have eL1 := CategoryTheory.ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE
          (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom
          (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one)
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ ⊤ hι0pre.ge le_top) sbasic
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at eL1
      have htrans : ∀ (φ : (Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).toScheme ⟶
          Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))
          (hφ : φ = (Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).ι)
          (eφ : (⊤ : (Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).toScheme.Opens) ≤
            φ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))
          (eι : (⊤ : (Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).toScheme.Opens) ≤
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).ι ⁻¹ᵁ
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))),
          φ.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ eφ sbasic =
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).ι.appLE
              (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
                (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ eι sbasic := by
        intro φ hφ eφ eι
        subst hφ
        rfl
      refine eL1.trans ?_
      refine (htrans _ hθaway _
        ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).ι_preimage_self.ge)).trans ?_
      rw [hιtop]
    have eR : (Proj.basicOpenIsoSpec
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom.appTop
        ((Scheme.ΓSpecIso _).inv mk1) =
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).topIso.inv sbasic := by
      have hθ : (Proj.basicOpenIsoSpec
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom =
          Proj.basicOpenToSpec (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) :=
        Proj.basicOpenIsoSpec_hom
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one
      have happ : (Proj.basicOpenIsoSpec
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).hom.appTop =
          (Scheme.ΓSpecIso _).hom ≫
            Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) ≫
            (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))).topIso.inv := by
        rw [hθ]
        exact Proj.basicOpenToSpec_app_top
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
      rw [happ]
      simp only [CategoryTheory.ConcreteCategory.comp_apply]
      rw [Iso.inv_hom_id_apply,
        ← Proj.basicOpenIsoAway_hom
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one, ← hsdef]
    rw [eL, eR]
  have hmapid : ∀ z : Γ(Spec (CommRingCat.of
        (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))), ⊤),
      ((Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))).presheaf.map
          (homOfLE hι0pre.ge).op)
        (((Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))).presheaf.map
            (homOfLE (le_top : Proj.awayι
                (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
                (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
                (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one ⁻¹ᵁ
              Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
                (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) ≤ ⊤)).op) z) = z := by
    intro z
    simp only [← CategoryTheory.ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
    have hα : (homOfLE (le_top : Proj.awayι
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) ≤ ⊤)).op ≫
        (homOfLE hι0pre.ge).op = 𝟙 _ := Subsingleton.elim _ _
    rw [hα, CategoryTheory.Functor.map_id]
    rfl
  have hinnerW : (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).app
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) sbasic =
      ((Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))).presheaf.map
          (homOfLE (le_top : Proj.awayι
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
              (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one ⁻¹ᵁ
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) ≤ ⊤)).op)
        ((Scheme.ΓSpecIso _).inv mk1) := by
    have hinj2 : Function.Injective
        (((Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))).presheaf).map
          (homOfLE hι0pre.ge).op) := by
      have heq : (homOfLE hι0pre.ge).op = eqToHom (congrArg Opposite.op hι0pre) :=
        Subsingleton.elim _ _
      rw [heq]
      intro x y h
      have h2 := congrArg (fun z => (((Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))).presheaf).map
            (eqToHom (congrArg Opposite.op hι0pre.symm))) z) h
      simpa only [← CategoryTheory.ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
        CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl, CategoryTheory.Functor.map_id,
        CategoryTheory.ConcreteCategory.id_apply] using h2
    apply hinj2
    have eapp : (((Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))).presheaf).map
          (homOfLE hι0pre.ge).op)
        ((Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).app
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) sbasic) =
        (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).appLE
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ hι0pre.ge sbasic := by
      simp only [Scheme.Hom.appLE, CategoryTheory.ConcreteCategory.comp_apply]
    rw [eapp, hinner, hmapid]
  have e1 : (⊤ : (pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).Opens) ≤
      (a0 ≫ pullback.snd (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) := by
    have h := (Scheme.Hom.comp_preimage a0
      (pullback.snd (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))).symm
    rw [← h]
    exact ha0pre.ge
  have e2 : (⊤ : (pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).Opens) ≤
      (pullback.snd (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) := by
    rw [← hcomp]
    exact e1
  have step1 : Scheme.Hom.appLE a0 V ⊤ ha0pre.ge tV =
      Scheme.Hom.appLE (a0 ≫ pullback.snd (terminal.from S)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ e1 sbasic := by
    rw [htVdef]
    have h := CategoryTheory.ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE a0
        (pullback.snd (terminal.from S)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) V ⊤ le_rfl ha0pre.ge) sbasic
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at h
    exact h
  have step2gen : ∀ (φ : pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))
      (hφ : φ = pullback.snd (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one)
      (eφ : (⊤ : (pullback (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).Opens) ≤
        φ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))
      (eψ : (⊤ : (pullback (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).Opens) ≤
        (pullback.snd (terminal.from S)
            (terminal.from (Spec (CommRingCat.of
              (HomogeneousLocalization.Away
                (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
                (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))),
      Scheme.Hom.appLE φ (Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ eφ sbasic =
        Scheme.Hom.appLE (pullback.snd (terminal.from S)
            (terminal.from (Spec (CommRingCat.of
              (HomogeneousLocalization.Away
                (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
                (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one)
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ eψ sbasic := by
    intro φ hφ eφ eψ
    subst hφ
    rfl
  have step2 := step2gen (a0 ≫ pullback.snd (terminal.from S)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) hcomp e1 e2
  have hw : (⊤ : (pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).Opens) ≤
      pullback.snd (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ⁻¹ᵁ
        (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) := by
    rw [← Scheme.Hom.comp_preimage]
    exact e2
  have step3 : Scheme.Hom.appLE (pullback.snd (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one)
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ e2 sbasic =
      Scheme.Hom.appLE (pullback.snd (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))))
        (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ hw
        ((Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).app
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) sbasic) := by
    simp only [Scheme.Hom.comp_appLE, CategoryTheory.ConcreteCategory.comp_apply] <;> rfl
  have step4 : Scheme.Hom.appLE (pullback.snd (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))))
        (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) ⊤ hw
        ((Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one).app
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))) sbasic) = t := by
    rw [htdef, hinnerW]
    simp only [Scheme.Hom.appLE, CategoryTheory.ConcreteCategory.comp_apply]
    have hnat := CategoryTheory.ConcreteCategory.congr_hom
      ((pullback.snd (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).naturality
        (homOfLE (le_top : Proj.awayι
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) ≤ ⊤)).op)
        ((Scheme.ΓSpecIso (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))).inv mk1)
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at hnat
    rw [hnat]
    have hγ : ((TopologicalSpace.Opens.map
          (pullback.snd (terminal.from S)
            (terminal.from (Spec (CommRingCat.of
              (HomogeneousLocalization.Away
                (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
                (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).base).map
          (homOfLE (le_top : Proj.awayι
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
              (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one ⁻¹ᵁ
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) ≤ ⊤))).op ≫
        (homOfLE hw).op = 𝟙 _ := Subsingleton.elim _ _
    have hcomp2 := congrArg (fun φ => (pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).presheaf.map φ) hγ
    have hcomp3 := CategoryTheory.ConcreteCategory.congr_hom hcomp2
      ((pullback.snd (terminal.from S)
          (terminal.from (Spec (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).app ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of
            (HomogeneousLocalization.Away
              (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))).inv mk1))
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.ConcreteCategory.comp_apply] at hcomp3
    erw [CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply] at hcomp3
    exact hcomp3
  exact step1.trans (step2.trans (step3.trans step4))

end HodgeAtoms

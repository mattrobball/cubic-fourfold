module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_time_chart_unit_appLE

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The conormal unit at the zero endpoint `[1 : 0]` of `ℙ¹`, computed on the
zero chart: the point of the pullback chart `P0` over `[1 : 0]` is a closed
immersion at which the time coordinate `t = v₁ / v₀` vanishes, the unit of
`S` maps to the conormal class of `t` there, and this is the transport along
`conormalSquareMap` of a unit map to the conormal of the endpoint itself. -/
@[blueprint "exceptional_time_chart_unit"]
theorem exceptional_time_chart_unit :
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let zero := scalingActionEndpoint (B := S) (0 : Fin 2)
    let x0 := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)
    let x1 := MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)
    let h0 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)
    let h1 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)
    let R0 := CommRingCat.of (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0)
    let ι0 := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0 h0 Nat.zero_lt_one
    let P0 := Limits.pullback (terminal.from S) (terminal.from (Spec R0))
    let b0 : P0 ⟶ Spec R0 := pullback.snd _ _
    let a0 : P0 ⟶ P.left :=
      pullback.lift (pullback.fst _ _) (b0 ≫ ι0) (terminal.hom_ext _ _)
    let t := b0.appTop ((Scheme.ΓSpecIso R0).inv
      (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) h0 1 x1 h1))
    ∃ (z0 : S ⟶ P0) (hz0cl : IsClosedImmersion z0) (hz0 : z0 ≫ a0 = zero.left)
      (hm : t ∈ z0.ker.sections ⊤),
      letI := hz0cl
      ∃ (u0 : 𝟙_ (Scheme.Modules S) ⟶ z0.conormal.obj),
      u0.app ⊤ (1 : Γ(S, ⊤)) =
        Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
          (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)) ∧
      ∃ (hzcl : IsClosedImmersion zero.left),
        letI := hzcl
        ∃ (u : 𝟙_ (Scheme.Modules S) ⟶ (Scheme.Hom.conormal zero.left).obj),
        (u ≫ (pullbackId S).inv.app _ ≫ Stack.conormalSquareMap
          (i := zero.left) (i' := z0) (q := a0) (h := 𝟙 S)
          (hz0.trans (Category.id_comp _).symm)) = u0 := by
  obtain ⟨hfS, φ, hφcomp, hφapp⟩ :=
    scalingActionEndpoint_snd_awayι_zero (B := Spec (CommRingCat.of ℂ))
  set z0 : S ⟶ Limits.pullback (terminal.from S)
      (terminal.from (Spec (CommRingCat.of
        (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) :=
    pullback.lift (𝟙 S) φ (terminal.hom_ext _ _) with hz0def
  have hend_fst : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        pullback.fst (terminal.from S)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) =
      𝟙 S := by
    set_option backward.isDefEq.respectTransparency false in
    dsimp only [scalingActionEndpoint]
    simp [Over.homMk_left]
  have hz0cl : IsClosedImmersion z0 := by
    rw [hz0def]
    apply IsClosedImmersion.of_surjective_of_isAffine
    intro c
    refine ⟨Scheme.Hom.appTop (pullback.fst _ _) c, ?_⟩
    simp only [← CategoryTheory.ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
      pullback.lift_fst]
    simp
  have hz0 : z0 ≫ pullback.lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one)
        (terminal.hom_ext _ _) =
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    rw [hz0def]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      exact hend_fst.symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
      exact hφcomp
  have hz0appt : z0.appTop (Scheme.Hom.appTop (pullback.snd _ _) ((Scheme.ΓSpecIso _).inv
        (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) 1
          (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2))))) = 0 := by
    have heval1 : (MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun j => if j = (0 : Fin 2) then (1 : Γ(S, ⊤)) else 0))
        (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)) = 0 := by
      simp
    rw [hz0def]
    have hcomp : pullback.lift (𝟙 S) φ (terminal.hom_ext _ _) ≫
          pullback.snd (terminal.from S)
            (terminal.from (Spec (CommRingCat.of
              (HomogeneousLocalization.Away
                (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
                (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) = φ :=
      pullback.lift_snd _ _ _
    simp only [← CategoryTheory.ConcreteCategory.comp_apply, Category.assoc,
      ← Scheme.Hom.comp_appTop, hcomp]
    have hmk := HomogeneousLocalization.Away.lift_mk
      (𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun j => if j = (0 : Fin 2) then (1 : Γ(S, ⊤)) else 0)) hfS
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) 1
      (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2))
    rw [CategoryTheory.ConcreteCategory.comp_apply, hφapp, hmk, heval1, zero_mul]
  have hm : Scheme.Hom.appTop (pullback.snd _ _) ((Scheme.ΓSpecIso _).inv
        (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) 1
          (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)))) ∈
      z0.ker.sections ⊤ := by
    letI := hz0cl
    rw [Scheme.Hom.mem_ker_sections_iff]
    exact hz0appt
  haveI : IsSeparated (Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom :=
    inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
  have hzcl : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _
      (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  set a0 : Limits.pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))) ⟶
      ProjectiveSpace (Fin 2) S :=
    pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one)
      (terminal.hom_ext _ _) with ha0def
  set t : Γ(Limits.pullback (terminal.from S)
        (terminal.from (Spec (CommRingCat.of
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))))), ⊤) :=
    Scheme.Hom.appTop (pullback.snd _ _) ((Scheme.ΓSpecIso _).inv
      (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) 1
        (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
        (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)))) with htdef
  set V : (ProjectiveSpace (Fin 2) S).Opens :=
    (pullback.snd (terminal.from S)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
      (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) with hVdef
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
  have ha0pre : a0 ⁻¹ᵁ V = ⊤ := by
    have e1 : a0 ⁻¹ᵁ V = (a0 ≫ pullback.snd (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)) :=
      (Scheme.Hom.comp_preimage a0
        (pullback.snd (terminal.from S)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)))).symm
    have e2 : a0 ≫ pullback.snd (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) =
        pullback.snd _ _ ≫ Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) Nat.zero_lt_one := by
      rw [ha0def]
      exact pullback.lift_snd _ _ _
    rw [e1, e2, Scheme.Hom.comp_preimage, hι0pre, Scheme.Hom.preimage_top]
  set tV : Γ(ProjectiveSpace (Fin 2) S, V) :=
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
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)))) with htVdef
  have ha0t : Scheme.Hom.appLE a0 V ⊤ ha0pre.ge tV = t :=
    exceptionalTimeChartUnitAppLE ha0pre
  have hpre0 : z0 ⁻¹ᵁ (a0 ⁻¹ᵁ V) = ⊤ := by simp [ha0pre]
  have hmV : tV ∈ (scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sections V := by
    letI := hzcl
    rw [Scheme.Hom.mem_ker_sections_iff, ← hz0]
    have hcomp : (z0 ≫ a0).app V tV = z0.app (a0 ⁻¹ᵁ V) (Scheme.Hom.app a0 V tV) :=
      by erw [Scheme.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
    erw [hcomp]
    have hnat : z0.appTop (Scheme.Hom.appLE a0 V ⊤ ha0pre.ge tV) =
        (((Spec (CommRingCat.of ℂ)).presheaf).map (homOfLE hpre0.ge).op)
          (z0.app (a0 ⁻¹ᵁ V) (Scheme.Hom.app a0 V tV)) :=
      congrArg (fun f => (ConcreteCategory.hom f) (Scheme.Hom.app a0 V tV))
        (Scheme.Hom.naturality z0 (homOfLE ha0pre.ge).op)
    have hinj : Function.Injective (((Spec (CommRingCat.of ℂ)).presheaf).map (homOfLE hpre0.ge).op) := by
      have heq : (homOfLE hpre0.ge).op = eqToHom (congrArg Opposite.op hpre0) := Subsingleton.elim _ _
      rw [heq]
      intro x y h
      have h2 := congrArg (fun z => (((Spec (CommRingCat.of ℂ)).presheaf).map (eqToHom (congrArg Opposite.op hpre0.symm))) z) h
      simpa only [← CategoryTheory.ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
        CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl, CategoryTheory.Functor.map_id,
        CategoryTheory.ConcreteCategory.id_apply] using h2
    apply hinj
    rw [← hnat, ha0t, hz0appt]
    exact (map_zero _).symm
  have preTop : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ V = ⊤ := by
    rw [← hz0]
    erw [Scheme.Hom.comp_preimage, ha0pre, Scheme.Hom.preimage_top]
  have hO : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ (𝟙 S) ⁻¹ᵁ
      ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ V) := by
    simp [preTop]
  have hO' : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ z0 ⁻¹ᵁ
      (⊤ : (Limits.pullback (terminal.from S) (terminal.from (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))))))).Opens) := by simp
  have hg : (z0.ker.sheafι.val.app (Opposite.op ⊤)).hom (z0.ker.sectionMk t hm) =
      (Scheme.Hom.appLE a0 V ⊤ ha0pre.ge).hom
        (((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sheafι.val.app
          (Opposite.op V)).hom
          ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sectionMk tV hmV)) := by
    exact (z0.ker.sheafι_app_sectionMk t hm).trans
      (ha0t.symm.trans (congrArg (Scheme.Hom.appLE a0 V ⊤ ha0pre.ge).hom
        ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sheafι_app_sectionMk tV hmV).symm))
  letI := hzcl
  letI := hz0cl
  have hform := conormalSquareMap_app_pullbackSectionsLE
    (i := (scalingActionEndpoint (B := S) (0 : Fin 2)).left) (i' := z0) (h := 𝟙 S) (q := a0)
    (hz0.trans (Category.id_comp _).symm) V ⊤ ha0pre.ge
    ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sectionMk tV hmV)
    (z0.ker.sectionMk t hm) hg ⊤ hO hO'
  have hA : ∀ s : Γ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj, ⊤),
      ((pullbackId S).inv.app _).app ⊤ s = Scheme.Hom.pullbackSections (𝟙 S) _ ⊤ s := by
    intro s
    have h := Scheme.Hom.pullbackSections_id (X := S)
      (M := (scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj) (U := ⊤) s
    have h2 := congrArg (fun x => ((pullbackId S).inv.app _).app ⊤ x) h
    erw [← CategoryTheory.ConcreteCategory.comp_apply] at h2
    erw [← Scheme.Modules.Hom.comp_app] at h2
    have hid : (pullbackId S).hom.app ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj) ≫
        (pullbackId S).inv.app ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj) =
        𝟙 ((Scheme.Modules.pullback (𝟙 S)).obj ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj)) :=
      congrArg (fun η => η.app ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj))
        (Iso.hom_inv_id (pullbackId S))
    erw [hid] at h2
    exact h2.symm
  have hclass : Scheme.Hom.pullbackSections (𝟙 S) (scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj ⊤
        (((Scheme.Modules.presheaf ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj : (Spec (CommRingCat.of ℂ)).Modules)).map
          (homOfLE preTop.ge).op
          (Scheme.Modules.Hom.app (scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormalObjIsoPullbackKer.inv
            ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ V)
            ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.pullbackSections
              (scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sheaf V
              ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sectionMk tV hmV))))) =
      Scheme.Hom.pullbackSectionsLE (𝟙 S) (scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj
        ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ V) ⊤ hO
        (Scheme.Modules.Hom.app (scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormalObjIsoPullbackKer.inv
          ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ V)
          ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.pullbackSections
            (scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sheaf V
            ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sectionMk tV hmV))) := by
    erw [← Scheme.Hom.pullbackSectionsLE_top]
    exact Scheme.Hom.pullbackSectionsLE_map (𝟙 S) ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj) ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ V) ⊤ hO (homOfLE preTop.ge) _ _
  have hu0eq : Scheme.Modules.Hom.app ((unitHomEquivTop (z0.conormal.obj)).symm
        (Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
          (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)))) ⊤
        (1 : Γ(S, ⊤)) =
      Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
        (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)) := by
    exact ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_apply (z0.conormal.obj)
      ((unitHomEquivTop (z0.conormal.obj)).symm
        (Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
          (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm))))).symm.trans
      ((unitHomEquivTop (z0.conormal.obj)).apply_symm_apply _))
  have hueq : (((unitHomEquivTop ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj)).symm
        (((Scheme.Modules.presheaf ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj : (Spec (CommRingCat.of ℂ)).Modules)).map
          (homOfLE preTop.ge).op
          (Scheme.Modules.Hom.app (scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormalObjIsoPullbackKer.inv
            ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ V)
            ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.pullbackSections
              (scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sheaf V
              ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sectionMk tV hmV))))) ≫
      (pullbackId S).inv.app _ ≫ Stack.conormalSquareMap
        (i := (scalingActionEndpoint (B := S) (0 : Fin 2)).left) (i' := z0) (q := a0) (h := 𝟙 S)
        (hz0.trans (Category.id_comp _).symm)) =
      (unitHomEquivTop (z0.conormal.obj)).symm
        (Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
          (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)))) := by
    apply (unitHomEquivTop _).injective
    erw [AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp]
    erw [Scheme.Modules.Hom.comp_app]
    simp only [Equiv.apply_symm_apply, CategoryTheory.ConcreteCategory.comp_apply, hA]
    rw [hclass]
    exact hform
  refine ⟨z0, hz0cl, hz0, hm,
    (unitHomEquivTop (z0.conormal.obj)).symm
      (Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
        (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm))), hu0eq, hzcl,
    (unitHomEquivTop ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj)).symm
      (((Scheme.Modules.presheaf ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj : (Spec (CommRingCat.of ℂ)).Modules)).map
        (homOfLE preTop.ge).op
        (Scheme.Modules.Hom.app (scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormalObjIsoPullbackKer.inv
          ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ V)
          ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.pullbackSections
            (scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sheaf V
            ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sectionMk tV hmV))))),
    hueq⟩

end HodgeAtoms

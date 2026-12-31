module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.fiberWeight
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityAction
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityIndex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_center_family_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_sigma_pullback_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.time_section_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.projective_time_chart
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
local notation "U₀" => Proj.basicOpen 𝒜 (MvPolynomial.X 0)
local notation "t₀" => Proj.awayToSection 𝒜 (MvPolynomial.X 0)
  (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
    (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2))
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)))
local notation "χℂ[" b "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))

set_option backward.isDefEq.respectTransparency false

private lemma degenerationCenter_exceptional_timeSquare
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let C := masterBlowupCentre X I
    let E := C.exceptionalDivisor
    let Dhat : Over S := Over.mk (E.subschemeι ≫ C.blowUpπ ≫ (X ⊗ Pline).hom)
    let ψ : masterBlowup X I ⟶ Pline := masterBlowupBlowdown X I ≫ snd X Pline
    let j₀ : S ⟶ (Pline).left := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
    (masterBlowupExceptionalι X I).left ≫ ψ.left = Dhat.hom ≫ j₀ := by
  intro C E Dhat ψ j₀
  have hEπ : E.subschemeι ≫ C.blowUpπ =
      ((C.comapIso C.blowUpπ).hom ≫ pullback.snd C.blowUpπ C.subschemeι) ≫ C.subschemeι := by
    have h1 := C.comapIso_inv_subschemeι C.blowUpπ
    have h2 : E.subschemeι = (C.comapIso C.blowUpπ).hom ≫ pullback.fst C.blowUpπ C.subschemeι := by
      dsimp only [E, Scheme.IdealSheafData.exceptionalDivisor]
      calc (C.comap C.blowUpπ).subschemeι
          = (C.comapIso C.blowUpπ).hom ≫ (C.comapIso C.blowUpπ).inv ≫
              (C.comap C.blowUpπ).subschemeι := by
            rw [Iso.hom_inv_id_assoc]
        _ = (C.comapIso C.blowUpπ).hom ≫ pullback.fst C.blowUpπ C.subschemeι := by
            rw [h1]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← h2]
  have h1 : (masterBlowupExceptionalι X I).left ≫ (masterBlowupBlowdown X I).left =
      ((C.comapIso C.blowUpπ).hom ≫ pullback.snd C.blowUpπ C.subschemeι) ≫ C.subschemeι := by
    rw [masterBlowupExceptionalι_left, masterBlowupBlowdown_left, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hEπ]
  have hC_snd : C.subschemeι ≫ (snd X Pline).left =
      g.centerIso.hom ≫ I.subschemeι ≫ X.hom ≫ j₀ := by
    rw [← g.centerIso_over]
    have hslice : (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))) ≫ snd X Pline =
        toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2) :=
      CartesianMonoidalCategory.lift_snd _ _
    have hsliceL : (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫ (snd X Pline).left =
        X.hom ≫ j₀ := by
      have h := congrArg CommaMorphism.left hslice
      exact h.trans (by simp [j₀])
    rw [Category.assoc, Category.assoc, hsliceL]
  have hC_hom : C.subschemeι ≫ (X ⊗ Pline).hom = g.centerIso.hom ≫ I.subschemeι ≫ X.hom := by
    rw [← g.centerIso_over, Category.assoc, Category.assoc]
    have hw1 : (CartesianMonoidalCategory.lift (𝟙 X)
          (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫ (X ⊗ Pline).hom =
        X.hom :=
      Over.w (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)))
    rw [hw1]
  have hDhom : Dhat.hom = ((C.comapIso C.blowUpπ).hom ≫ pullback.snd C.blowUpπ C.subschemeι) ≫
      g.centerIso.hom ≫ I.subschemeι ≫ X.hom := by
    change E.subschemeι ≫ C.blowUpπ ≫ (X ⊗ Pline).hom = _
    rw [← Category.assoc, hEπ, Category.assoc, hC_hom]
  change (masterBlowupExceptionalι X I).left ≫ (masterBlowupBlowdown X I).left ≫ (snd X Pline).left =
    Dhat.hom ≫ j₀
  calc (masterBlowupExceptionalι X I).left ≫ (masterBlowupBlowdown X I).left ≫ (snd X Pline).left
      = ((masterBlowupExceptionalι X I).left ≫ (masterBlowupBlowdown X I).left) ≫
          (snd X Pline).left := (Category.assoc _ _ _).symm
    _ = (((C.comapIso C.blowUpπ).hom ≫ pullback.snd C.blowUpπ C.subschemeι) ≫ C.subschemeι) ≫
          (snd X Pline).left := by rw [h1]
    _ = ((C.comapIso C.blowUpπ).hom ≫ pullback.snd C.blowUpπ C.subschemeι) ≫
          (g.centerIso.hom ≫ I.subschemeι ≫ X.hom ≫ j₀) := by rw [Category.assoc, hC_snd]
    _ = (((C.comapIso C.blowUpπ).hom ≫ pullback.snd C.blowUpπ C.subschemeι) ≫
          g.centerIso.hom ≫ I.subschemeι ≫ X.hom) ≫ j₀ := by simp only [Category.assoc]
    _ = Dhat.hom ≫ j₀ := by rw [hDhom]

private lemma degenerationCenter_timeMap_hasRetract
    (X : Over S) (I : X.left.IdealSheafData) [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [IsClosedImmersion g.centerComponent.left]
    (hj₀cl : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left) :
    letI : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left := hj₀cl
    ∀ (c_Z : g.centerComponent.left ≫ (masterBlowupBlowdown X I ≫ snd X Pline).left =
        (Over.mk (I.subschemeι ≫ X.hom)).hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
      (v : 𝟙_ (S).Modules ≅ (scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormal.obj),
      let Z₀ : Over S := Over.mk (I.subschemeι ≫ X.hom)
      let τ_Z : 𝟙_ I.subscheme.Modules ⟶ g.centerComponent.left.conormal.obj :=
        (Scheme.Modules.pullbackObjUnitIso Z₀.hom).inv ≫
          (Scheme.Modules.pullback Z₀.hom).map v.hom ≫ Stack.conormalSquareMap c_Z
      ∃ r : g.centerComponent.left.conormal.obj ⟶ 𝟙_ I.subscheme.Modules,
        τ_Z ≫ r = 𝟙 (𝟙_ I.subscheme.Modules) := by
  intro c_Z v Z₀ τ_Z
  let ψ : masterBlowup X I ⟶ Pline := masterBlowupBlowdown X I ≫ snd X Pline
  let j₀ : S ⟶ (Pline).left := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hj₀ : j₀ ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    Over.w (scalingActionEndpoint (B := S) (0 : Fin 2))
  obtain ⟨liftZP, hliftOver, -, hliftZero, -, -⟩ := exceptionalCenterFamilyLift g
  let slice0 : Z₀ ⟶ Z₀ ⊗ Pline :=
    CartesianMonoidalCategory.lift (𝟙 Z₀) (toUnit Z₀ ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
  have hslice0_fst : slice0 ≫ fst Z₀ Pline = 𝟙 Z₀ := CartesianMonoidalCategory.lift_fst _ _
  have hslice0_snd : slice0 ≫ snd Z₀ Pline = toUnit Z₀ ≫ scalingActionEndpoint (B := S) (0 : Fin 2) :=
    CartesianMonoidalCategory.lift_snd _ _
  have hlift_ψ : liftZP ≫ ψ = snd Z₀ Pline := by
    dsimp only [ψ]
    rw [← Category.assoc, hliftOver, CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
  have hclSlice0 : IsClosedImmersion slice0.left := by
    have hfstL : slice0.left ≫ (fst Z₀ Pline).left = 𝟙 I.subscheme := by
      have h := congrArg CommaMorphism.left hslice0_fst
      simpa [Z₀] using h
    have : IsSeparated (fst Z₀ Pline).left := by
      have hsq : IsPullback (fst Z₀ Pline).left (snd Z₀ Pline).left Z₀.hom (Pline).hom :=
        IsPullback.of_hasPullback Z₀.hom (Pline).hom
      exact MorphismProperty.of_isPullback hsq.flip
        (inferInstance : IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
    exact Scheme.Hom.isClosedImmersion_of_comp_eq_id slice0.left hfstL
  have c_lift : slice0.left ≫ liftZP.left = 𝟙 I.subscheme ≫ g.centerComponent.left := by
    rw [Category.id_comp]
    exact congrArg CommaMorphism.left hliftZero
  have c_outer : slice0.left ≫ (liftZP.left ≫ ψ.left) = (𝟙 I.subscheme ≫ Z₀.hom) ≫ j₀ := by
    rw [Category.id_comp, ← Over.comp_left, hlift_ψ]
    have h := congrArg CommaMorphism.left hslice0_snd
    simpa [j₀] using h
  have hliftψ_eq : liftZP.left ≫ ψ.left = (snd Z₀ Pline).left := by
    rw [← Over.comp_left, hlift_ψ]
  have sq_outer : IsPullback slice0.left (𝟙 I.subscheme ≫ Z₀.hom) (liftZP.left ≫ ψ.left) j₀ := by
    have hright : IsPullback (fst Z₀ Pline).left (snd Z₀ Pline).left Z₀.hom (Pline).hom :=
      IsPullback.of_hasPullback Z₀.hom (Pline).hom
    have htop : slice0.left ≫ (fst Z₀ Pline).left = 𝟙 I.subscheme := by
      have h := congrArg CommaMorphism.left hslice0_fst
      simpa [Z₀] using h
    have hbot : j₀ ≫ (Pline).hom = 𝟙 S := hj₀
    have hbig : IsPullback (slice0.left ≫ (fst Z₀ Pline).left) (𝟙 I.subscheme ≫ Z₀.hom)
        Z₀.hom (j₀ ≫ (Pline).hom) := by
      rw [htop, hbot]
      have : IsIso (𝟙 I.subscheme) := IsIso.id _
      have : IsIso (𝟙 S) := IsIso.id _
      exact IsPullback.of_horiz_isIso ⟨by simp [Z₀]⟩
    have hsq1 : IsPullback slice0.left (𝟙 I.subscheme ≫ Z₀.hom) (snd Z₀ Pline).left j₀ :=
      IsPullback.of_right (by simpa [hliftψ_eq] using hbig)
        (by rw [← hliftψ_eq]; exact c_outer) hright
    rw [hliftψ_eq]
    exact hsq1
  have hflat_snd : Flat (liftZP.left ≫ ψ.left) := by
    rw [hliftψ_eq]
    have hright : IsPullback (fst Z₀ Pline).left (snd Z₀ Pline).left Z₀.hom (Pline).hom :=
      IsPullback.of_hasPullback Z₀.hom (Pline).hom
    have : Flat Z₀.hom := inferInstance
    exact MorphismProperty.of_isPullback hright inferInstance
  have : IsIso (Stack.conormalSquareMap c_outer) := conormalSquareFlatIso sq_outer
  have hpaste_lift := conormalSquareMap_pasting c_Z c_lift c_outer
  let retractMap : g.centerComponent.left.conormal.obj ⟶ slice0.left.conormal.obj :=
    (Scheme.Modules.pullbackId I.subscheme).inv.app g.centerComponent.left.conormal.obj ≫
      Stack.conormalSquareMap c_lift
  let targetIso : 𝟙_ I.subscheme.Modules ≅ slice0.left.conormal.obj :=
    (Scheme.Modules.pullbackObjUnitIso (𝟙 I.subscheme ≫ Z₀.hom)).symm ≪≫
      (Scheme.Modules.pullback (𝟙 I.subscheme ≫ Z₀.hom)).mapIso v ≪≫
      asIso (Stack.conormalSquareMap c_outer)
  have hτ_retract : τ_Z ≫ retractMap = targetIso.hom := by
    have hnat_id : (Scheme.Modules.pullbackId I.subscheme).inv.app
          ((Scheme.Modules.pullback Z₀.hom).obj j₀.conormal.obj) ≫
        (Scheme.Modules.pullback (𝟙 I.subscheme)).map (Stack.conormalSquareMap c_Z) =
        Stack.conormalSquareMap c_Z ≫
          (Scheme.Modules.pullbackId I.subscheme).inv.app g.centerComponent.left.conormal.obj :=
      ((Scheme.Modules.pullbackId I.subscheme).inv.naturality (Stack.conormalSquareMap c_Z)).symm
    have hnat_id_v : (Scheme.Modules.pullbackId I.subscheme).inv.app
          ((Scheme.Modules.pullback Z₀.hom).obj (𝟙_ (S).Modules)) ≫
        (Scheme.Modules.pullback (𝟙 I.subscheme)).map ((Scheme.Modules.pullback Z₀.hom).map v.hom) =
        (Scheme.Modules.pullback Z₀.hom).map v.hom ≫
          (Scheme.Modules.pullbackId I.subscheme).inv.app
            ((Scheme.Modules.pullback Z₀.hom).obj j₀.conormal.obj) :=
      ((Scheme.Modules.pullbackId I.subscheme).inv.naturality
        ((Scheme.Modules.pullback Z₀.hom).map v.hom)).symm
    have hnat_comp_v : (Scheme.Modules.pullback (𝟙 I.subscheme)).map
          ((Scheme.Modules.pullback Z₀.hom).map v.hom) ≫
        (Scheme.Modules.pullbackComp (𝟙 I.subscheme) Z₀.hom).hom.app j₀.conormal.obj =
        (Scheme.Modules.pullbackComp (𝟙 I.subscheme) Z₀.hom).hom.app (𝟙_ (S).Modules) ≫
          (Scheme.Modules.pullback (𝟙 I.subscheme ≫ Z₀.hom)).map v.hom :=
      (Scheme.Modules.pullbackComp (𝟙 I.subscheme) Z₀.hom).hom.naturality v.hom
    have hunit_id : (Scheme.Modules.pullbackObjUnitIso Z₀.hom).inv ≫
        (Scheme.Modules.pullbackId I.subscheme).inv.app
          ((Scheme.Modules.pullback Z₀.hom).obj (𝟙_ (S).Modules)) ≫
        (Scheme.Modules.pullbackComp (𝟙 I.subscheme) Z₀.hom).hom.app (𝟙_ (S).Modules) =
        (Scheme.Modules.pullbackObjUnitIso (𝟙 I.subscheme ≫ Z₀.hom)).inv := by
      have h1 : (Scheme.Modules.pullbackObjUnitIso (𝟙 I.subscheme)).inv ≫
          (Scheme.Modules.pullback (𝟙 I.subscheme)).map (Scheme.Modules.pullbackObjUnitIso Z₀.hom).inv ≫
          (Scheme.Modules.pullbackComp (𝟙 I.subscheme) Z₀.hom).hom.app (𝟙_ (S).Modules) =
          (Scheme.Modules.pullbackObjUnitIso (𝟙 I.subscheme ≫ Z₀.hom)).inv :=
        Scheme.Modules.pullbackObjUnitIso_inv_comp (𝟙 I.subscheme) Z₀.hom
      have h2 : (Scheme.Modules.pullbackObjUnitIso (𝟙 I.subscheme)).inv =
          (Scheme.Modules.pullbackId I.subscheme).inv.app (𝟙_ I.subscheme.Modules) := by
        apply (cancel_mono (Scheme.Modules.pullbackObjUnitIso (𝟙 I.subscheme)).hom).mp
        rw [Iso.inv_hom_id, Scheme.Modules.pullbackObjUnitIso_id, Iso.inv_hom_id_app]
        rfl
      have hnat_u := (Scheme.Modules.pullbackId I.subscheme).inv.naturality
        (Scheme.Modules.pullbackObjUnitIso Z₀.hom).inv
      dsimp only [Functor.id_map] at hnat_u
      rw [← h1, h2, ← Category.assoc, hnat_u, Category.assoc]
      rfl
    dsimp only [τ_Z, retractMap, targetIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      asIso_hom]
    rw [Category.assoc, Category.assoc, ← Category.assoc (Stack.conormalSquareMap c_Z),
      ← hnat_id, Category.assoc, hpaste_lift,
      ← Category.assoc ((Scheme.Modules.pullback Z₀.hom).map v.hom), ← hnat_id_v,
      Category.assoc, reassoc_of% hnat_comp_v, reassoc_of% hunit_id]
  exact ⟨retractMap ≫ targetIso.inv, by rw [← Category.assoc, hτ_retract, Iso.hom_inv_id]⟩

private lemma degenerationCenter_timeMap_weight
    {B : Scheme.{0}} {G : Over B} [GrpObj G] [Flat G.hom]
    {Z W P : Over B} [ModObj G W]
    (i : Z ⟶ W) [IsClosedImmersion i.left]
    (ψ : W ⟶ P) (j₀ : B ⟶ P.left) [IsClosedImmersion j₀]
    (c : i.left ≫ ψ.left = Z.hom ≫ j₀)
    (v : 𝟙_ B.Modules ≅ j₀.conormal.obj)
    (U : P.left.Opens) (g_sec : Γ(j₀.ker.sheaf, U)) (hg : ⊤ ≤ j₀ ⁻¹ᵁ U)
    (hv : v.hom.app ⊤ (1 : Γ(B, ⊤)) =
      Scheme.Modules.Hom.app j₀.conormalObjIsoPullbackKer.inv ⊤
        (j₀.pullbackSectionsLE j₀.ker.sheaf U ⊤ hg g_sec))
    (wW : Γ((G ⊗ W).left, ⊤)) (wZ wZinv : Γ((G ⊗ Z).left, ⊤))
    (hle : ((snd G W).left ≫ ψ.left) ⁻¹ᵁ U ≤
      ((ModObj.smul (M := G) (X := W)).left ≫ ψ.left) ⁻¹ᵁ U)
    (hweq : (((ModObj.smul (M := G) (X := W)).left ≫ ψ.left).appLE U
          (((snd G W).left ≫ ψ.left) ⁻¹ᵁ U) hle).hom
        ((j₀.ker.sheafι.val.app (Opposite.op U)).hom g_sec) =
      (G ⊗ W).left.presheaf.map (((snd G W).left ≫ ψ.left) ⁻¹ᵁ U).leTop.op wW *
        (((snd G W).left ≫ ψ.left).appLE U (((snd G W).left ≫ ψ.left) ⁻¹ᵁ U) le_rfl).hom
          ((j₀.ker.sheafι.val.app (Opposite.op U)).hom g_sec))
    (hw_app : (G ◁ i).left.appTop wW = wZ)
    (hmul_eq : wZ * wZinv = 1) :
    letI : ModObj G Z := ModObj.trivialAction G Z
    ∀ [IsModHom G i],
      let qZ := (snd G Z).left
      let τ_Z : 𝟙_ Z.left.Modules ⟶ i.left.conormal.obj :=
        (Scheme.Modules.pullbackObjUnitIso Z.hom).inv ≫
          (Scheme.Modules.pullback Z.hom).map v.hom ≫ Stack.conormalSquareMap c
      (Scheme.Modules.pullback qZ).map τ_Z ≫
          (equivariantConormalPullbackIso (G := G) i).inv =
        globalSectionsSmul ((Scheme.Modules.pullback qZ).obj (𝟙_ Z.left.Modules)) wZinv ≫
          (Scheme.Modules.pullback qZ).map τ_Z := by
  let : ModObj G Z := ModObj.trivialAction G Z
  intro hmodZ qZ τ_Z
  have hsq := equivariantActionSquares (G := G) i
  have : IsClosedImmersion (G ◁ i).left :=
    MorphismProperty.of_isPullback hsq.1.flip inferInstance
  have : Flat (snd G W).left := hsq.2.2.1
  have : Flat (ModObj.smul (M := G) (X := W)).left := hsq.2.2.2
  have : IsIso (Stack.conormalCartesianMap hsq.1) :=
    Stack.relativeAmbientDifferenceFlatConormalIso hsq.1
  let aW := (ModObj.smul (M := G) (X := W)).left
  let qW := (snd G W).left
  have ca : (G ◁ i).left ≫ (aW ≫ ψ.left) = (qZ ≫ Z.hom) ≫ j₀ := by
    rw [← Category.assoc, hsq.2.1.w, Category.assoc, c, Category.assoc]
    rfl
  have cp : (G ◁ i).left ≫ (qW ≫ ψ.left) = (qZ ≫ Z.hom) ≫ j₀ := by
    rw [← Category.assoc, hsq.1.w, Category.assoc, c, Category.assoc]
  have hwt := conormalSquareMap_weight ca cp U g_sec hg v.hom hv wW hle hweq
  rw [hw_app] at hwt
  have hsq2w : (G ◁ i).left ≫ aW = qZ ≫ i.left := hsq.2.1.w
  have hsq1w : (G ◁ i).left ≫ qW = qZ ≫ i.left := hsq.1.w
  have hp_a := conormalSquareMap_pasting c hsq2w ca
  have hp_q := conormalSquareMap_pasting c hsq1w cp
  have hτ_wt : (Scheme.Modules.pullback qZ).map τ_Z ≫ Stack.conormalCartesianMap hsq.2.1 =
      ((Scheme.Modules.pullback qZ).map τ_Z ≫ Stack.conormalCartesianMap hsq.1) ≫
        globalSectionsSmul _ wZ := by
    have hsq2_eq : Stack.conormalCartesianMap hsq.2.1 = Stack.conormalSquareMap hsq2w :=
      Stack.conormalCartesianMap_eq_conormalSquareMap hsq.2.1
    have hsq1_eq : Stack.conormalCartesianMap hsq.1 = Stack.conormalSquareMap hsq1w :=
      Stack.conormalCartesianMap_eq_conormalSquareMap hsq.1
    rw [hsq2_eq, hsq1_eq]
    dsimp only [τ_Z]
    simp only [Functor.map_comp, Category.assoc]
    rw [hp_a, reassoc_of% hp_q]
    have hnat_v : (Scheme.Modules.pullback qZ).map ((Scheme.Modules.pullback Z.hom).map v.hom) ≫
        (Scheme.Modules.pullbackComp qZ Z.hom).hom.app j₀.conormal.obj =
        (Scheme.Modules.pullbackComp qZ Z.hom).hom.app (𝟙_ B.Modules) ≫
          (Scheme.Modules.pullback (qZ ≫ Z.hom)).map v.hom :=
      (Scheme.Modules.pullbackComp qZ Z.hom).hom.naturality v.hom
    rw [reassoc_of% hnat_v, reassoc_of% hnat_v, hwt, Category.assoc]
  have hhom_comp : (equivariantConormalPullbackIso (G := G) i).hom ≫
      Stack.conormalCartesianMap hsq.1 = Stack.conormalCartesianMap hsq.2.1 :=
    equivariantConormalPullbackIso_hom_comp (G := G) i hsq.2.1 hsq.1
  have hhom_eq : (Scheme.Modules.pullback qZ).map τ_Z ≫
      (equivariantConormalPullbackIso (G := G) i).hom =
      globalSectionsSmul ((Scheme.Modules.pullback qZ).obj (𝟙_ Z.left.Modules)) wZ ≫
        (Scheme.Modules.pullback qZ).map τ_Z := by
    apply (cancel_mono (Stack.conormalCartesianMap hsq.1)).mp
    rw [Category.assoc, hhom_comp, hτ_wt, Category.assoc,
      ← globalSectionsSmul_naturality (Stack.conormalCartesianMap hsq.1),
      ← Category.assoc, ← globalSectionsSmul_naturality ((Scheme.Modules.pullback qZ).map τ_Z),
      Category.assoc]
  have hmul : globalSectionsSmul ((Scheme.Modules.pullback qZ).obj (𝟙_ Z.left.Modules)) wZinv ≫
      globalSectionsSmul ((Scheme.Modules.pullback qZ).obj (𝟙_ Z.left.Modules)) wZ = 𝟙 _ := by
    rw [← globalSectionsSmul_mul, hmul_eq, globalSectionsSmul_one]
  calc (Scheme.Modules.pullback qZ).map τ_Z ≫
        (equivariantConormalPullbackIso (G := G) i).inv
      = (globalSectionsSmul ((Scheme.Modules.pullback qZ).obj (𝟙_ Z.left.Modules)) wZinv ≫
          globalSectionsSmul ((Scheme.Modules.pullback qZ).obj (𝟙_ Z.left.Modules)) wZ) ≫
        (Scheme.Modules.pullback qZ).map τ_Z ≫
        (equivariantConormalPullbackIso (G := G) i).inv := by
        rw [hmul, Category.id_comp]
    _ = globalSectionsSmul ((Scheme.Modules.pullback qZ).obj (𝟙_ Z.left.Modules)) wZinv ≫
        ((Scheme.Modules.pullback qZ).map τ_Z ≫
          (equivariantConormalPullbackIso (G := G) i).hom) ≫
        (equivariantConormalPullbackIso (G := G) i).inv := by
        simp only [Category.assoc]
        rw [← reassoc_of% hhom_eq]
    _ = globalSectionsSmul ((Scheme.Modules.pullback qZ).obj (𝟙_ Z.left.Modules)) wZinv ≫
        (Scheme.Modules.pullback qZ).map τ_Z := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma conormalTimeMap_factor_isIso
    {B Z E W P : Scheme.{0}}
    (s : Z ⟶ E) (j : E ⟶ W) (iZ : Z ⟶ W)
    [IsClosedImmersion s] [IsClosedImmersion j] [IsClosedImmersion iZ]
    (hcomp : s ≫ j = iZ)
    (pE : E ⟶ B) (pZ : Z ⟶ B) (hp : s ≫ pE = pZ)
    (ψ : W ⟶ P) (j₀ : B ⟶ P) [IsClosedImmersion j₀]
    (c_E : j ≫ ψ = pE ≫ j₀) (c_Z : iZ ≫ ψ = pZ ≫ j₀)
    (v : 𝟙_ B.Modules ≅ j₀.conormal.obj)
    (r : iZ.conormal.obj ⟶ 𝟙_ Z.Modules)
    (hτr : ((Scheme.Modules.pullbackObjUnitIso pZ).inv ≫
        (Scheme.Modules.pullback pZ).map v.hom ≫ Stack.conormalSquareMap c_Z) ≫ r =
      𝟙 (𝟙_ Z.Modules))
    (e_triv : (Scheme.Modules.pullback s).obj j.conormal.obj ≅ 𝟙_ Z.Modules) :
    let α : (Scheme.Modules.pullback s).obj j.conormal.obj ⟶ iZ.conormal.obj :=
      HodgeAtoms.Stack.conormalSquareMap (i := j) (i' := iZ) (h := s) (q := 𝟙 W)
        (by rw [Category.comp_id, hcomp])
    ∃ lam : 𝟙_ Z.Modules ≅ (Scheme.Modules.pullback s).obj j.conormal.obj,
      lam.hom ≫ α =
        (Scheme.Modules.pullbackObjUnitIso pZ).inv ≫
          (Scheme.Modules.pullback pZ).map v.hom ≫ Stack.conormalSquareMap c_Z := by
  intro α
  let τ_E : 𝟙_ E.Modules ⟶ j.conormal.obj :=
    (Scheme.Modules.pullbackObjUnitIso pE).inv ≫
      (Scheme.Modules.pullback pE).map v.hom ≫ Stack.conormalSquareMap c_E
  let lam₀ : 𝟙_ Z.Modules ⟶ (Scheme.Modules.pullback s).obj j.conormal.obj :=
    (Scheme.Modules.pullbackObjUnitIso s).inv ≫ (Scheme.Modules.pullback s).map τ_E
  let τ_Z : 𝟙_ Z.Modules ⟶ iZ.conormal.obj :=
    (Scheme.Modules.pullbackObjUnitIso pZ).inv ≫
      (Scheme.Modules.pullback pZ).map v.hom ≫ Stack.conormalSquareMap c_Z
  have hlamα : lam₀ ≫ α = τ_Z := by
    have hp1 := conormalSquareMap_pasting c_E
      (by rw [Category.comp_id, hcomp] : iZ ≫ 𝟙 W = s ≫ j)
      (by rw [Category.id_comp, c_Z, ← hp] : iZ ≫ (𝟙 W ≫ ψ) = (s ≫ pE) ≫ j₀)
    have hcongr := conormalSquareMap_congr
      (by rw [Category.id_comp, c_Z, ← hp] : iZ ≫ (𝟙 W ≫ ψ) = (s ≫ pE) ≫ j₀)
      c_Z (Category.id_comp ψ) hp
    dsimp only [lam₀, τ_E, α, τ_Z]
    simp only [Functor.map_comp, Category.assoc]
    rw [hp1, hcongr]
    have hnat1 : (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback pE).map v.hom) ≫
        (Scheme.Modules.pullbackComp s pE).hom.app j₀.conormal.obj =
        (Scheme.Modules.pullbackComp s pE).hom.app (𝟙_ B.Modules) ≫
          (Scheme.Modules.pullback (s ≫ pE)).map v.hom :=
      (Scheme.Modules.pullbackComp s pE).hom.naturality v.hom
    have hnat2 : (Scheme.Modules.pullback (s ≫ pE)).map v.hom ≫
        (Scheme.Modules.pullbackCongr hp).hom.app j₀.conormal.obj =
        (Scheme.Modules.pullbackCongr hp).hom.app (𝟙_ B.Modules) ≫
          (Scheme.Modules.pullback pZ).map v.hom :=
      (Scheme.Modules.pullbackCongr hp).hom.naturality v.hom
    rw [reassoc_of% hnat1, reassoc_of% hnat2]
    have hunit : (Scheme.Modules.pullbackObjUnitIso s).inv ≫
        (Scheme.Modules.pullback s).map (Scheme.Modules.pullbackObjUnitIso pE).inv ≫
        (Scheme.Modules.pullbackComp s pE).hom.app (𝟙_ B.Modules) ≫
        (Scheme.Modules.pullbackCongr hp).hom.app (𝟙_ B.Modules) =
        (Scheme.Modules.pullbackObjUnitIso pZ).inv := by
      have h := Scheme.Modules.pullbackObjUnitIso_inv_comp_congr s pE hp
      simpa [Iso.trans_hom, Category.assoc] using h
    rw [reassoc_of% hunit]
  have hlam_iso : IsIso lam₀ := by
    let f : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules := lam₀ ≫ e_triv.hom
    let g' : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules := e_triv.inv ≫ α ≫ r
    have hfg : f ≫ g' = 𝟙 (𝟙_ Z.Modules) := by
      dsimp only [f, g']
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hlamα, hτr]
    have : SheafOfModules.isInvertible Z (𝟙_ Z.Modules) :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit Z
    obtain ⟨a, ha, _⟩ := Scheme.Modules.existsUnique_globalSectionsSmul_eq (𝟙_ Z.Modules) f
    obtain ⟨b, hb, _⟩ := Scheme.Modules.existsUnique_globalSectionsSmul_eq (𝟙_ Z.Modules) g'
    have hgf : g' ≫ f = 𝟙 (𝟙_ Z.Modules) := by
      rw [← ha, ← hb, ← Scheme.Modules.globalSectionsSmul_mul, mul_comm,
        Scheme.Modules.globalSectionsSmul_mul, hb, ha, hfg]
    have : IsIso f := ⟨⟨g', hfg, hgf⟩⟩
    have hlameq : lam₀ = f ≫ e_triv.inv := by
      dsimp only [f]
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hlameq]
    infer_instance
  exact ⟨asIso lam₀, by rw [asIso_hom, hlamα]⟩

/-- For any degeneration geometry `g` of `(X, I)` over `ℂ`, the left term `s^* C_{Dhat/W}` of the
conormal sequence for `Z ↪ Dhat ↪ W` is isomorphic to `𝒪_Z`, and its image in `C_{Z/W}` is an
eigensheaf of `(equivariantConormalPullbackIso g.centerComponent).inv` with character `χℂ[-1]`. -/
theorem degenerationCenter_timeSummand
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (T).X (masterBlowup X I) := g.action
    letI : ModObj (T).X (Over.mk (I.subschemeι ≫ X.hom)) :=
      ModObj.trivialAction (T).X (Over.mk (I.subschemeι ≫ X.hom))
    letI : IsClosedImmersion g.centerComponent.left :=
      (degenerationCenter_conormal_locallyFree g).1
    letI : IsModHom (T).X g.centerComponent :=
      (degenerationCenter_conormal_locallyFree g).2.1
    let j : (masterBlowupCentre X I).exceptionalDivisor.subscheme ⟶ (masterBlowup X I).left :=
      (masterBlowupExceptionalι X I).left
    letI : IsClosedImmersion j := by
      dsimp only [j]
      rw [masterBlowupExceptionalι_left]
      infer_instance
    let s : I.subscheme ⟶ (masterBlowupCentre X I).exceptionalDivisor.subscheme := g.zeroSection
    have hcomp : s ≫ j = g.centerComponent.left := by
      have h1 := g.center_eq
      have h2 := congrArg (· ≫ eqToHom (masterBlowup_left X I).symm) h1
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
      dsimp only [s, j]
      rw [masterBlowupExceptionalι_left]
      exact h2.symm
    letI : IsClosedImmersion s := by
      have : IsClosedImmersion (s ≫ j) := by rw [hcomp]; infer_instance
      exact IsClosedImmersion.of_comp_isClosedImmersion s j
    let α : (Scheme.Modules.pullback s).obj j.conormal.obj ⟶
        g.centerComponent.left.conormal.obj :=
      HodgeAtoms.Stack.conormalSquareMap (i := j) (i' := g.centerComponent.left)
        (h := s) (q := 𝟙 (masterBlowup X I).left) (by rw [Category.comp_id, hcomp])
    let qZ := (snd (T).X (Over.mk (I.subschemeι ≫ X.hom))).left
    ∃ (lam : 𝟙_ I.subscheme.Modules ≅ (Scheme.Modules.pullback s).obj j.conormal.obj),
      (Scheme.Modules.pullback qZ).map (lam.hom ≫ α) ≫
          (equivariantConormalPullbackIso (G := (T).X) g.centerComponent).inv =
        globalSectionsSmul ((Scheme.Modules.pullback qZ).obj (𝟙_ I.subscheme.Modules))
            ((fst (T).X (Over.mk (I.subschemeι ≫ X.hom))).left.appTop χℂ[-1]) ≫
          (Scheme.Modules.pullback qZ).map (lam.hom ≫ α) := by
  intro j s hcomp α qZ
  let : ModObj (T).X (masterBlowup X I) := g.action
  let : ModObj (T).X (Over.mk (I.subschemeι ≫ X.hom)) :=
    ModObj.trivialAction (T).X (Over.mk (I.subschemeι ≫ X.hom))
  have : IsClosedImmersion g.centerComponent.left :=
    (degenerationCenter_conormal_locallyFree g).1
  have : IsModHom (T).X g.centerComponent :=
    (degenerationCenter_conormal_locallyFree g).2.1
  have : IsClosedImmersion j := by
    dsimp only [j]
    rw [masterBlowupExceptionalι_left]
    infer_instance
  have : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ j) := by rw [hcomp]; infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion s j
  let Z₀ : Over S := Over.mk (I.subschemeι ≫ X.hom)
  let C := masterBlowupCentre X I
  let E := C.exceptionalDivisor
  let Dhat : Over S := Over.mk (E.subschemeι ≫ C.blowUpπ ≫ (X ⊗ Pline).hom)
  have hs_over_w : s ≫ Dhat.hom = Z₀.hom := by
    have h1 := Over.w g.centerComponent
    have h2 := Over.w (masterBlowupExceptionalι X I)
    change s ≫ Dhat.hom = Z₀.hom
    rw [← h2, ← Category.assoc]
    change (s ≫ j) ≫ (masterBlowup X I).hom = Z₀.hom
    rw [hcomp]
    exact h1
  let s_over : Z₀ ⟶ Dhat := Over.homMk s hs_over_w
  have hs_over : s_over ≫ masterBlowupExceptionalι X I = g.centerComponent := by
    ext
    exact hcomp
  let ψ : masterBlowup X I ⟶ Pline := masterBlowupBlowdown X I ≫ snd X Pline
  let j₀ : S ⟶ (Pline).left := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  have hj₀ : j₀ ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    Over.w (scalingActionEndpoint (B := S) (0 : Fin 2))
  have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S)).1
  have hj₀cl : IsClosedImmersion j₀ := Scheme.Hom.isClosedImmersion_of_comp_eq_id j₀ hj₀
  obtain ⟨k, hk, hkU, hz, hrange, hr, hzero⟩ := projectiveTimeChart
  have prod : IsPullback (ProjectiveSpace.toBase (Fin 2) S) π₂
      (terminal.from S) (terminal.from (Proj 𝒜)) := IsPullback.of_hasPullback _ _
  obtain ⟨v, g_sec, hg, hgs, hv⟩ :=
    productSectionConormalGenerator prod hj₀ k U₀ hrange t₀ hkU hr hz hzero
  have c_E : j ≫ ψ.left = Dhat.hom ≫ j₀ := degenerationCenter_exceptional_timeSquare X I g
  have c_Z : g.centerComponent.left ≫ ψ.left = Z₀.hom ≫ j₀ := by
    rw [← hcomp, Category.assoc, c_E, ← Category.assoc, hs_over_w]
  obtain ⟨r, hτr⟩ := degenerationCenter_timeMap_hasRetract X I g hj₀cl c_Z v
  obtain ⟨e_triv0⟩ := exceptionalSigmaPullbackTrivial g s_over hs_over
  have heJ : Nonempty (j.conormal.obj ≅
      ((InvertibleSheaf.pullback E.subschemeι).obj g.deformationCartier.toInvertibleSheaf).obj) := by
    have haux : ∀ {A B : Scheme.{0}} (e : A = B) (K : A.IdealSheafData)
        (hK : K.IsEffectiveCartier) (j' : K.subscheme ⟶ B) [IsClosedImmersion j']
        (hj' : j' = K.subschemeι ≫ eqToHom e),
        Nonempty (j'.conormal.obj ≅
          ((InvertibleSheaf.pullback K.subschemeι).obj hK.toInvertibleSheaf).obj) := by
      rintro A _ rfl K hK j' _ hj'
      rw [eqToHom_refl, Category.comp_id] at hj'
      subst hj'
      exact ⟨K.subschemeι.conormalObjIsoPullbackKer ≪≫
        (Scheme.Modules.pullback K.subschemeι).mapIso
          (eqToIso ((congrArg Scheme.IdealSheafData.sheaf K.ker_subschemeι).trans
            hK.toInvertibleSheaf_obj.symm)) ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj K.subschemeι _).symm⟩
    exact haux (masterBlowup_left X I).symm E g.deformationCartier j
      (masterBlowupExceptionalι_left X I)
  obtain ⟨eJ_obj⟩ := heJ
  let e_triv : (Scheme.Modules.pullback s).obj j.conormal.obj ≅ 𝟙_ I.subscheme.Modules :=
    (Scheme.Modules.pullback s).mapIso eJ_obj ≪≫ e_triv0
  obtain ⟨lam, hlamα⟩ := conormalTimeMap_factor_isIso s j g.centerComponent.left hcomp
    Dhat.hom Z₀.hom hs_over_w ψ.left j₀ c_E c_Z v r hτr e_triv
  refine ⟨lam, ?_⟩
  rw [hlamα]
  obtain ⟨hl, he⟩ := timeSection_weight ψ (masterProjection_scaling X I g)
  refine degenerationCenter_timeMap_weight (G := (T).X) g.centerComponent ψ j₀ c_Z v
    (π₂ ⁻¹ᵁ U₀) g_sec hg hv ((fst (T).X (masterBlowup X I)).left.appTop χℂ[1])
    ((fst (T).X Z₀).left.appTop χℂ[1]) ((fst (T).X Z₀).left.appTop χℂ[-1]) hl ?_ ?_ ?_
  · have hgs' : (j₀.ker.sheafι.val.app (Opposite.op (π₂ ⁻¹ᵁ U₀))).hom g_sec =
        (π₂).app U₀ t₀ := hgs
    rw [hgs']
    exact he
  · have ht : ((T).X ◁ g.centerComponent).left ≫ (fst (T).X (masterBlowup X I)).left =
        (fst (T).X Z₀).left :=
      congrArg CommaMorphism.left (whiskerLeft_fst (T).X g.centerComponent)
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ht]
  · rw [← map_mul, infinityCharacters_mul, map_one]

end HodgeAtoms

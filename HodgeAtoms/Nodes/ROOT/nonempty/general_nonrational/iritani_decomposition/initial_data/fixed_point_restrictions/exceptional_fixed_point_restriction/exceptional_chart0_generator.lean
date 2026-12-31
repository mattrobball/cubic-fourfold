module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_center_family_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.invertible_ideal_local_frame_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import StacksFrontier.AlgebraicGeometry.ProjTwistPinnedChart.Pinning
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.GradedNaturality

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bundle
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Bundle

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "ℤᵘ" => ULift.{0} ℤ
set_option hygiene false in
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) ℤᵘ
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Wbl[" X "," I "]" => Bl[X ⊗ Pline, C[X,I]]
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" =>
  Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

/-- The exceptional ideal line has a local generator at the point over the
fixed section given by the chart-0 coordinate `r = X₁/X₀` pulled back along
the blowdown followed by the projection to the projective line: it is
nonvanishing at that point as a section of the line. -/
@[blueprint "exceptional_chart0_generator"]
theorem exceptionalChart0Generator
    {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (σ : Z[X,I] ⟶ D̂[X,I])
    (hσ : σ ≫ masterBlowupExceptionalι X I = g.centerComponent)
    (z : ComplexPoint Z[X,I]) :
    let jOver : D̂[X,I] ⟶ Wbl[X,I] := Over.homMk (E[X,I]).subschemeι rfl
    let L := g.deformationCartier.toInvertibleSheaf.obj
    let iW : L ⟶ 𝟙_ (Wbl[X,I]).left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ (E[X,I]).sheafι
    letI : SheafOfModules.isInvertible (Wbl[X,I]).left L :=
      inferInstanceAs (SheafOfModules.isInvertible (Wbl[X,I]).left
        g.deformationCartier.toInvertibleSheaf.obj)
    let y : ComplexPoint D̂[X,I] := Point.continuousMap σ z
    let x : ComplexPoint Wbl[X,I] := Point.continuousMap jOver y
    let F : (Wbl[X,I]).left ⟶ (Pline).left := (C[X,I]).blowUpπ ≫ (snd X Pline).left
    let U0 : (Pline).left.Opens :=
      (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)
    let r : Γ(𝟙_ (Pline).left.Modules, U0) :=
      (Scheme.Modules.pullbackObjUnitIso
        (pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))).hom.app U0
        ((pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))).pullbackSectionsLE
          (𝟙_ (Proj 𝒜).Modules) (AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)) U0 le_rfl
          (AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
              (MvPolynomial.X (1 - (0 : Fin 2)))
              (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ (1 - (0 : Fin 2))))))
    ∃ (V : (Wbl[X,I]).left.Opens) (s : Γ(L, V)) (hV : V ≤ F ⁻¹ᵁ U0),
      x.underlying ∈ V ∧ x.underlying ∈ L.nonvanishingLocus s ∧
        iW.app V s =
          (Scheme.Modules.pullbackObjUnitIso F).hom.app V (F.pullbackSectionsLE (𝟙_ (Pline).left.Modules) U0 V hV r) := by
  intro jOver L iW y x F U0 r
  -- Transported pullback of a regular function is the scheme `appLE` ring hom.
  have hPB : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) (U : X.Opens) (W : Z.Opens) (hW : W ≤ f ⁻¹ᵁ U)
      (s : Γ(𝟙_ X.Modules, U)),
      (Scheme.Modules.pullbackObjUnitIso f).hom.app W
        (f.pullbackSectionsLE (𝟙_ X.Modules) U W hW s) = f.appLE U W hW s := by
    intro Z X f U W hW s
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    have hn := PresheafOfModules.naturality_apply (Scheme.Modules.pullbackObjUnitIso f).hom.val
      (homOfLE hW).op (f.pullbackSections (𝟙_ X.Modules) U s)
    erw [hn]
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε f U s
    simp only [Scheme.Modules.sectionsFunctor_ε] at hε
    erw [hε]
    rfl
  have hcomp : ∀ {Z Y X : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (U : X.Opens) (V' : Y.Opens)
      (W : Z.Opens) (e₁ : V' ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V') (s : Γ(X, U)),
      f.appLE V' W e₂ (g.appLE U V' e₁ s) =
        (f ≫ g).appLE U W (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s := by
    intro Z Y X f g U V' W e₁ e₂ s
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.appLE_comp_appLE f g U V' W e₁ e₂)) s
    exact h
  have happLE_congr' : ∀ {Z X : Scheme.{0}} {f g : Z ⟶ X} (h : f = g) (U : X.Opens)
      (V : Z.Opens) (e₁ : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)),
      f.appLE U V e₁ s = g.appLE U V (h ▸ e₁) s := by
    intro Z X f g h U V e₁ s
    subst h
    rfl
  set π₂ : (Pline).left ⟶ AlgebraicGeometry.Proj 𝒜 :=
    pullback.snd (terminal.from S) (terminal.from (AlgebraicGeometry.Proj 𝒜)) with hπ₂def
  set basic : (AlgebraicGeometry.Proj 𝒜).Opens :=
    AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0) with hbasicdef
  set frac : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0) :=
    HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
      (MvPolynomial.X (1 - (0 : Fin 2)))
      (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ (1 - (0 : Fin 2))) with hfracdef
  have hr_eq : r = π₂.appLE basic U0 le_rfl
      ((AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)).hom frac) :=
    hPB π₂ basic U0 le_rfl _
  have hendU0 : (⊤ : (S).Opens) ≤
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ U0 := by
    intro pt _
    have hpre := scalingActionEndpoint_preimage_basicOpen (B := S) (0 : Fin 2) (0 : Fin 2)
    rw [if_pos rfl, Scheme.basicOpen_one] at hpre
    have hmem : pt ∈ ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂) ⁻¹ᵁ basic := by
      rw [hpre]
      trivial
    exact hmem
  -- The pullback of `r` to the endpoint `0 = [1:0]` is zero.
  have hr_end : (scalingActionEndpoint (B := S) (0 : Fin 2)).left.appLE U0 ⊤ hendU0 r = 0 := by
    set fe : MvPolynomial (Fin 2) ℤᵘ →+* Γ(S, ⊤) :=
      MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun j => if j = (0 : Fin 2) then (1 : Γ(S, ⊤)) else 0) with hedef
    have hfe0 : fe (MvPolynomial.X 0) = 1 := by simp [hedef]
    have hfe1 : fe (MvPolynomial.X (1 - (0 : Fin 2))) = 0 := by simp [hedef]
    have hfe : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map fe = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← hfe0]
      exact Ideal.mem_map_of_mem fe
        (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one
          (MvPolynomial.isHomogeneous_X _ 0))
    set_option backward.isDefEq.respectTransparency false in
    have hendπ : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂ =
        AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 fe hfe := by
      rw [hπ₂def]
      dsimp only [scalingActionEndpoint]
      simp only [Over.homMk_left, pullback.lift_snd]
      rfl
    have hleπ : (⊤ : (S).Opens) ≤
        ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂) ⁻¹ᵁ basic := hendU0
    have hVtop : (⊤ : (S).Opens) ≤ (S).basicOpen (fe (MvPolynomial.X 0)) := by
      rw [hfe0, Scheme.basicOpen_one]
    have hleπ' : (⊤ : (S).Opens) ≤
        (AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 fe hfe) ⁻¹ᵁ basic := hendπ ▸ hleπ
    calc (scalingActionEndpoint (B := S) (0 : Fin 2)).left.appLE U0 ⊤ hendU0 r
        = ((scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂).appLE basic ⊤ hleπ
            ((AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)).hom frac) := by
          rw [hr_eq]
          exact hcomp _ _ _ _ _ _ _ _
      _ = (AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 fe hfe).appLE basic ⊤ hleπ'
            ((AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)).hom frac) :=
          happLE_congr' hendπ _ _ _ _
      _ = 0 := by
          refine ((happLE_congr' hendπ basic ⊤ hleπ
            ((AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)).hom frac)).symm.trans ?_)
          refine (Stacks.AlgebraicGeometry.ProjTwistPinnedChart.appLE_awayToSection_fromOfGlobalSections 𝒜 fe hfe Nat.zero_lt_one
            (MvPolynomial.isHomogeneous_X _ 0) hendπ hleπ hVtop frac).trans ?_
          rw [hfracdef]
          simp only [Stacks.AlgebraicGeometry.ProjTwistPinnedChart.projAwayHom_mk_of_app_eq_one 𝒜 fe (MvPolynomial.isHomogeneous_X _ 0) hfe0 1 (MvPolynomial.X (1 - (0 : Fin 2))) (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ (1 - (0 : Fin 2))), hfe1, map_zero]
  -- The pullback of `r` to `X × ℙ¹` lies in the sections of the centre ideal.
  set sndXP : (X ⊗ Pline).left ⟶ (Pline).left := (snd X Pline).left with hsndXPdef
  set rXP : Γ((X ⊗ Pline).left, sndXP ⁻¹ᵁ U0) :=
    sndXP.appLE U0 (sndXP ⁻¹ᵁ U0) le_rfl r with hrXPdef
  have hrC : rXP ∈ (C[X,I]).sections (sndXP ⁻¹ᵁ U0) := by
    rw [Scheme.IdealSheafData.mem_sections_iff]
    have hinj : Function.Injective
        ((masterBlowupCentreSubschemeIso X I).hom.app
          ((C[X,I]).subschemeι ⁻¹ᵁ (sndXP ⁻¹ᵁ U0))) :=
      (ConcreteCategory.bijective_of_isIso _).1
    rw [← (map_eq_zero_iff _ hinj), ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_app]
    have hgsnd : ((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι) ≫ sndXP =
        I.subschemeι ≫ X.hom ≫ (scalingActionEndpoint (B := S) (0 : Fin 2)).left :=
      masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd X I
    have happ2 : ((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι).appLE
          (sndXP ⁻¹ᵁ U0)
          (((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι) ⁻¹ᵁ
            (sndXP ⁻¹ᵁ U0)) le_rfl rXP =
        (((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι) ≫ sndXP).appLE
          U0
          (((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι) ⁻¹ᵁ
            (sndXP ⁻¹ᵁ U0)) le_rfl r := by
      rw [hrXPdef]
      exact hcomp _ sndXP U0 (sndXP ⁻¹ᵁ U0) _ le_rfl le_rfl r
    have happ : ((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι).app
          (sndXP ⁻¹ᵁ U0) rXP =
        ((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι).appLE
          (sndXP ⁻¹ᵁ U0)
          (((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι) ⁻¹ᵁ
            (sndXP ⁻¹ᵁ U0)) le_rfl rXP := by
      rw [Scheme.Hom.appLE_eq_app]
    show ((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι).app
        (sndXP ⁻¹ᵁ U0) rXP = 0
    erw [happ, happ2, happLE_congr' hgsnd,
      ← hcomp (I.subschemeι ≫ X.hom)
        (scalingActionEndpoint (B := S) (0 : Fin 2)).left U0 ⊤
        (((masterBlowupCentreSubschemeIso X I).hom ≫ (C[X,I]).subschemeι) ⁻¹ᵁ
          (sndXP ⁻¹ᵁ U0)) hendU0 le_top r,
      hr_end, map_zero]
  -- Hence the pullback of `r` along `F` lies in the exceptional ideal, giving a section of `L`.
  set W0 : (Wbl[X,I]).left.Opens := F ⁻¹ᵁ U0 with hW0def
  set rF : Γ((Wbl[X,I]).left, W0) := F.appLE U0 W0 le_rfl r with hrFdef
  have hrFmem : rF ∈ (C[X,I]).exceptionalDivisor.sections W0 := by
    have hE : (C[X,I]).exceptionalDivisor = (C[X,I]).comap (C[X,I]).blowUpπ := rfl
    have hF : F = (C[X,I]).blowUpπ ≫ sndXP := rfl
    have hmem := (C[X,I]).appLE_mem_sections_comap (C[X,I]).blowUpπ
      (U := sndXP ⁻¹ᵁ U0) (V := W0) le_rfl hrC
    have hrF : rF = (C[X,I]).blowUpπ.appLE (sndXP ⁻¹ᵁ U0) W0 le_rfl rXP := by
      have h := hcomp (C[X,I]).blowUpπ sndXP U0 (sndXP ⁻¹ᵁ U0) W0 le_rfl le_rfl r
      rw [hrFdef, hrXPdef]
      exact h.symm
    rw [hE, hrF]
    exact hmem
  have hobj : L = (E[X,I]).sheaf := g.deformationCartier.toInvertibleSheaf_obj
  set sE : Γ((E[X,I]).sheaf, W0) := (E[X,I]).sectionMk rF hrFmem with hsEdef
  set s0 : Γ(L, W0) := (eqToHom hobj.symm).app W0 sE with hs0def
  have hs0i : iW.app W0 s0 = rF := by
    have hcomp2 : (eqToHom hobj.symm ≫ eqToHom hobj) = 𝟙 (E[X,I]).sheaf := by
      rw [eqToHom_trans]
      rfl
    have hinner : (eqToHom hobj).app W0 ((eqToHom hobj.symm).app W0 sE) = sE := by
      have hcc := congrArg (fun φ => φ.app W0 sE) hcomp2
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hcc
      simpa using hcc
    have h1 : iW.app W0 s0 = (E[X,I]).sheafι.app W0 sE :=
      congrArg ((E[X,I]).sheafι.app W0) hinner
    rw [h1, hsEdef]
    exact Scheme.IdealSheafData.sheafι_app_sectionMk (E[X,I]) rF hrFmem
  -- The point `x` lies in the chart preimage: its `F`-image is the endpoint `[1:0]`.
  have hFx : (z ≫ σ ≫ masterBlowupExceptionalι X I ≫ (masterBlowupIso X I).hom ≫
        (Over.homMk (C[X,I]).blowUpπ rfl : Wbl[X,I] ⟶ X ⊗ Pline) ≫ snd X Pline) =
      z ≫ toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2) := by
    have hbd : (masterBlowupIso X I).hom ≫
          (Over.homMk (C[X,I]).blowUpπ rfl : Wbl[X,I] ⟶ X ⊗ Pline) =
        masterBlowupBlowdown X I := masterBlowupIso_hom_comp_blowdown X I
    have hcent : g.centerComponent ≫ masterBlowupBlowdown X I =
        (Over.homMk I.subschemeι rfl : Z[X,I] ⟶ X) ≫
          CartesianMonoidalCategory.lift (𝟙 X)
            (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left]
      rw [g.center_over]
    have e1 := congrArg (fun f => z ≫ f) hσ
    calc (z ≫ σ ≫ masterBlowupExceptionalι X I ≫ (masterBlowupIso X I).hom ≫
          (Over.homMk (C[X,I]).blowUpπ rfl : Wbl[X,I] ⟶ X ⊗ Pline) ≫ snd X Pline)
        = ((z ≫ σ ≫ masterBlowupExceptionalι X I) ≫ ((masterBlowupIso X I).hom ≫
          (Over.homMk (C[X,I]).blowUpπ rfl : Wbl[X,I] ⟶ X ⊗ Pline))) ≫ snd X Pline := by
          simp only [Category.assoc]
      _ = z ≫ ((g.centerComponent ≫ masterBlowupBlowdown X I) ≫ snd X Pline) := by
          rw [e1, hbd]
          simp only [Category.assoc]
      _ = z ≫ toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2) := by
          rw [hcent]
          simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
          congr 1
  have hpt : F x.underlying =
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left (IsLocalRing.closedPoint ℂ) := by
    have h := congrArg (fun f : (Over.mk (𝟙 S)) ⟶ Pline =>
      f.left (IsLocalRing.closedPoint ℂ)) hFx
    have hyu : y.underlying = σ.left z.underlying := by
      have hy_eq : y = Point.map σ z := by
        show (Point.continuousMap σ) z = Point.map σ z
        rfl
      rw [hy_eq]
      exact Point.underlying_map σ z
    have hxu : x.underlying = jOver.left y.underlying := by
      have hx_eq : x = Point.map jOver y := by
        show (Point.continuousMap jOver) y = Point.map jOver y
        rfl
      rw [hx_eq]
      exact Point.underlying_map jOver y
    have hzPt : z.underlying = z.left (IsLocalRing.closedPoint ℂ) :=
      (AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst (Z[X,I]).left
        (CommRingCat.of ℂ) z.left).symm
    have hcompiso := masterBlowupExceptionalι_comp_iso X I
    have hleft := congrArg (fun f : D̂[X,I] ⟶ Wbl[X,I] => f.left (σ.left z.underlying)) hcompiso
    simp only [Over.comp_left, Scheme.Hom.comp_apply, Over.homMk_left] at hleft
    calc F x.underlying
        = sndXP ((C[X,I]).blowUpπ (jOver.left (σ.left z.underlying))) := by
          rw [hxu, hyu]
          rfl
      _ = sndXP ((C[X,I]).blowUpπ
            ((C[X,I]).exceptionalDivisor.subschemeι (σ.left z.underlying))) := by
          rw [show jOver.left = (C[X,I]).exceptionalDivisor.subschemeι from
            Over.homMk_left _ _]
      _ = sndXP ((C[X,I]).blowUpπ
            ((masterBlowupIso X I).hom.left
              ((masterBlowupExceptionalι X I).left (σ.left z.underlying)))) := by
          rw [← hleft]
      _ = (scalingActionEndpoint (B := S) (0 : Fin 2)).left (IsLocalRing.closedPoint ℂ) := by
          rw [hzPt, hsndXPdef]
          show ((z ≫ σ ≫ masterBlowupExceptionalι X I ≫ (masterBlowupIso X I).hom ≫
              (Over.homMk (C[X,I]).blowUpπ rfl : Wbl[X,I] ⟶ X ⊗ Pline) ≫ snd X Pline).left
              (IsLocalRing.closedPoint ℂ)) = _
          rw [h]
          have hto : z ≫ toUnit Z[X,I] = toUnit (Over.mk (𝟙 S)) := by simp
          rw [show (z ≫ toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) =
              toUnit (Over.mk (𝟙 S)) ≫ scalingActionEndpoint (B := S) (0 : Fin 2) from by
            rw [← Category.assoc, hto]]
          simp only [Over.comp_left, Scheme.Hom.comp_apply]
          congr 1
  have hxW0 : x.underlying ∈ W0 := by
    show F x.underlying ∈ U0
    rw [hpt]
    exact hendU0 (by trivial)
  -- Shrink to a trivializing open at `x`, where `s0` is a multiple `u • e` of the frame.
  obtain ⟨Vf, tfr, hxVf⟩ := Scheme.Modules.exists_mem_trivialization L x.underlying
  set e0 : Γ(L, Vf) := Scheme.Modules.trivializationGenerator L tfr with he0def
  have he0nv : L.nonvanishingLocus e0 = Vf :=
    Scheme.Modules.nonvanishingLocus_trivializationGenerator tfr
  set V : (Wbl[X,I]).left.Opens := Vf ⊓ W0 with hVdef
  have hxV : x.underlying ∈ V := ⟨hxVf, hxW0⟩
  set e : Γ(L, V) := L.presheaf.map (homOfLE inf_le_left).op e0 with hedef
  have heV : V ≤ L.nonvanishingLocus e := by
    rw [hedef, Scheme.Modules.nonvanishingLocus_map, he0nv]
    exact le_inf le_rfl inf_le_left
  set sV : Γ(L, V) := L.presheaf.map (homOfLE inf_le_right).op s0 with hsVdef
  obtain ⟨u, hu⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus heV sV
  change u • e = sV at hu
  have happTop : ∀ {Z X : Scheme.{0}} (f : Z ⟶ X) (h : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ ⊤)
      (s : Γ(X, ⊤)), f.appLE ⊤ ⊤ h s = f.appTop.hom s := by
    intro Z X f h s
    show f.appLE ⊤ ⊤ le_top s = f.appTop.hom s
    rw [Stacks.Smooth.appLE_top_top]
  have hVle : V ≤ F ⁻¹ᵁ U0 := inf_le_right
  have heq : iW.app V sV = F.appLE U0 V hVle r := by
    rw [hsVdef, Stacks.AlgebraicGeometry.Scheme.Modules.Hom.app_presheaf_map, hs0i, hrFdef]
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.appLE_map (f := F) le_rfl
        (homOfLE (show V ≤ W0 from inf_le_right)).op)) r
    show ((Wbl[X,I]).left.presheaf.map (homOfLE (show V ≤ W0 from inf_le_right)).op).hom
        (F.appLE U0 W0 le_rfl r) = F.appLE U0 V hVle r
    exact h
  -- The dual-number test curve: constant `z` paired with `[1:ε]`, lifted to the blowup.
  obtain ⟨lift, hlift_blow, _hlift_eqv, hlift_slice, _hlift_comap, _hlift_exc⟩ :=
    exceptionalCenterFamilyLift g
  have hid : CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)) ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom = 𝟙 _ := by
    ext c
    simp
  have hspan : Ideal.span (Set.range (fun i : Fin 2 =>
      if i = 0 then (1 : DualNumber ℂ) else DualNumber.eps)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    apply Ideal.subset_span
    exact ⟨0, by simp⟩
  have hspan0 : Ideal.span (Set.range (fun i : Fin 2 =>
      if i = 0 then (1 : ℂ) else 0)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    apply Ideal.subset_span
    exact ⟨0, by simp⟩
  have hfun : (fun i : Fin 2 => (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
      (if i = 0 then (1 : DualNumber ℂ) else DualNumber.eps)) =
      (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0) := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  set pε : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ (Pline).left :=
    projectiveCoordinatePoint (R := ℂ)
      (fun i : Fin 2 => if i = 0 then (1 : DualNumber ℂ) else DualNumber.eps) hspan with hpεdef
  have hredpε : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ pε =
      (scalingActionEndpoint (B := S) (0 : Fin 2)).left := by
    have hmap := projectiveCoordinatePoint_map (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
      (fun i : Fin 2 => if i = 0 then (1 : DualNumber ℂ) else DualNumber.eps) hspan
      (by rw [hfun]; exact hspan0)
    set fe : MvPolynomial (Fin 2) ℤᵘ →+* Γ(S, ⊤) :=
      MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun j => if j = (0 : Fin 2) then (1 : Γ(S, ⊤)) else 0) with hedef
    have hfe : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map fe = ⊤ := by
      have hfe0 : fe (MvPolynomial.X 0) = 1 := by simp [hedef]
      rw [Ideal.eq_top_iff_one, ← hfe0]
      exact Ideal.mem_map_of_mem fe
        (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one
          (MvPolynomial.isHomogeneous_X _ 0))
    set_option backward.isDefEq.respectTransparency false in
    have hendπ2 : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        pullback.snd (terminal.from S) (terminal.from (AlgebraicGeometry.Proj 𝒜)) =
        AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 fe hfe := by
      dsimp only [scalingActionEndpoint]
      simp only [Over.homMk_left, pullback.lift_snd]
      rfl
    have hendfst : (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫
        pullback.fst (terminal.from S) (terminal.from (AlgebraicGeometry.Proj 𝒜)) = 𝟙 S := by
      dsimp only [scalingActionEndpoint]
      simp only [Over.homMk_left, pullback.lift_fst]
    rw [hpεdef, hmap]
    apply pullback.hom_ext
    · rw [hendfst]
      show projectiveCoordinatePoint (R := ℂ)
          (fun i : Fin 2 => (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
            (if i = 0 then (1 : DualNumber ℂ) else DualNumber.eps)) _ ≫
          ProjectiveSpace.toBase (Fin 2) S = 𝟙 S
      rw [projectiveCoordinatePoint_toBase]
      simp
    · obtain ⟨hf0, hsnd0⟩ := projectiveCoordinatePoint_snd (R := ℂ)
        (fun i : Fin 2 => (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
          (if i = 0 then (1 : DualNumber ℂ) else DualNumber.eps))
        (by rw [hfun]; exact hspan0)
      dsimp only at hsnd0
      rw [hsnd0, hendπ2]
      apply Stacks.AlgebraicGeometry.Proj.fromOfGlobalSections_congr
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [hedef]
      · intro j
        by_cases hj : j = 0 <;> simp [hj, hedef]
  set DNpt : Over S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))) with
    hDNptdef
  set zDN : DNpt ⟶ Z[X,I] := Over.homMk
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ z.left) (by
      show (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ z.left) ≫
          (Z[X,I]).hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))
      rw [Category.assoc, Over.w z]
      simp) with
    hzDNdef
  set pεOver : DNpt ⟶ Pline := Over.homMk pε
    (projectiveCoordinatePoint_toBase _ _) with hpεOverdef
  set pairOver : DNpt ⟶ Z[X,I] ⊗ Pline :=
    CartesianMonoidalCategory.lift zDN pεOver with hpairdef
  set φOver : DNpt ⟶ Wbl[X,I] := pairOver ≫ lift ≫ (masterBlowupIso X I).hom with hφOverdef
  set φ : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ (Wbl[X,I]).left := φOver.left with hφdef
  set redOver : (Over.mk (𝟙 S)) ⟶ DNpt := Over.homMk
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)) (by
      show Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) = 𝟙 S
      rw [← Spec.map_comp, hid]
      simp) with hredOverdef
  have hredpair : redOver ≫ pairOver =
      z ≫ CartesianMonoidalCategory.lift (𝟙 Z[X,I])
        (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [hpairdef, CartesianMonoidalCategory.lift_fst, Category.assoc,
        Category.comp_id]
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, hredOverdef, hzDNdef, Over.homMk_left, ← Category.assoc,
        ← Spec.map_comp, hid]
      simp
    · simp only [hpairdef, CartesianMonoidalCategory.lift_snd, Category.assoc, Category.comp_id]
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, hredOverdef, hpεOverdef, Over.homMk_left]
      rw [hredpε]
      have hto : z ≫ toUnit Z[X,I] = toUnit (Over.mk (𝟙 S)) := by simp
      have htoL := congrArg Over.Hom.left hto
      simp only [Over.comp_left] at htoL
      rw [← Category.assoc, htoL]
      simp [Over.toUnit_left]
  have hφF : φ ≫ F = pε := by
    have hbd : (masterBlowupIso X I).hom ≫
          (Over.homMk (C[X,I]).blowUpπ rfl : Wbl[X,I] ⟶ X ⊗ Pline) =
        masterBlowupBlowdown X I := masterBlowupIso_hom_comp_blowdown X I
    have hOver : φOver ≫ (Over.homMk (C[X,I]).blowUpπ rfl : Wbl[X,I] ⟶ X ⊗ Pline) ≫
        snd X Pline = pεOver := by
      calc φOver ≫ (Over.homMk (C[X,I]).blowUpπ rfl : Wbl[X,I] ⟶ X ⊗ Pline) ≫ snd X Pline
          = pairOver ≫ lift ≫ (((masterBlowupIso X I).hom ≫
              (Over.homMk (C[X,I]).blowUpπ rfl : Wbl[X,I] ⟶ X ⊗ Pline)) ≫ snd X Pline) := by
            simp only [hφOverdef, Category.assoc]
        _ = pairOver ≫ (lift ≫ masterBlowupBlowdown X I) ≫ snd X Pline := by
            rw [hbd]
            simp only [Category.assoc]
        _ = pairOver ≫ snd Z[X,I] Pline := by
            rw [hlift_blow]
            simp [CartesianMonoidalCategory.tensorHom_snd]
        _ = pεOver := by simp [hpairdef, CartesianMonoidalCategory.lift_snd]
    have hleft := congrArg Over.Hom.left hOver
    rw [hpεOverdef] at hleft
    simp only [Over.comp_left, Over.homMk_left] at hleft
    show φOver.left ≫ ((C[X,I]).blowUpπ ≫ sndXP) = pεOver.left
    rw [← Category.assoc]
    exact hleft
  have hredOver : redOver ≫ φOver = x := by
    have e1 := congrArg (fun f => z ≫ f) hσ
    have hx_eq : x = z ≫ σ ≫ jOver := by
      show (Point.continuousMap jOver) ((Point.continuousMap σ) z) = z ≫ σ ≫ jOver
      simp [Point.continuousMap, Point.map, Category.assoc]
    calc redOver ≫ φOver
        = ((redOver ≫ pairOver) ≫ lift) ≫ (masterBlowupIso X I).hom := by
          simp only [hφOverdef, Category.assoc]
      _ = ((z ≫ CartesianMonoidalCategory.lift (𝟙 Z[X,I])
            (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2))) ≫ lift) ≫
            (masterBlowupIso X I).hom := by
          rw [hredpair]
      _ = (z ≫ g.centerComponent) ≫ (masterBlowupIso X I).hom := by
          rw [Category.assoc z _ lift, hlift_slice]
      _ = x := by
          rw [hx_eq, ← e1]
          simp only [Category.assoc, masterBlowupExceptionalι_comp_iso]
          rfl
  have hred : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ φ =
      x.left := by
    have hleft := congrArg Over.Hom.left hredOver
    rw [hredOverdef] at hleft
    simp only [Over.comp_left, Over.homMk_left] at hleft
    exact hleft
  -- The three hypotheses of the local frame criterion, then assembly.
  have hSpt4 : ∀ pt : (S), pt = IsLocalRing.closedPoint ℂ := by
    intro pt
    apply PrimeSpectrum.ext_iff.mpr
    have h1 : pt.asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top pt.asIdeal with h | h
      · exact h
      · exact absurd h pt.isPrime.ne_top
    have h2 : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ := by
      show IsLocalRing.maximalIdeal ℂ = ⊥
      rcases Ideal.eq_bot_or_top (IsLocalRing.maximalIdeal ℂ) with h | h
      · exact h
      · exact absurd h (IsLocalRing.maximalIdeal.isMaximal (R := ℂ)).isPrime.ne_top'
    rw [h1, h2]
  have hxpt : x.underlying = x.left (default : Spec (CommRingCat.of ℂ)) := by
    rw [hSpt4 (default : Spec (CommRingCat.of ℂ))]
    exact (AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst (Wbl[X,I]).left
      (CommRingCat.of ℂ) x.left).symm
  have he_nv : (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ φ).base
        (default : Spec (CommRingCat.of ℂ)) ∈ L.nonvanishingLocus e := by
    rw [hred, ← hxpt, hedef, Scheme.Modules.nonvanishingLocus_map, he0nv]
    exact ⟨hxV, hxVf⟩
  have hUφ : (⊤ : (Spec (CommRingCat.of (DualNumber ℂ))).Opens) ≤ φ ⁻¹ᵁ V := by
    haveI : IsLocalHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom :=
      ⟨fun a ha => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ha⟩
    have hcp : (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
        (IsLocalRing.closedPoint ℂ) = IsLocalRing.closedPoint (DualNumber ℂ) :=
      IsLocalRing.comap_closedPoint _
    have htop : φ ⁻¹ᵁ V = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem (f := φ) (by
      have hcpDN : φ (IsLocalRing.closedPoint (DualNumber ℂ)) = x.underlying := by
        rw [← hcp]
        show (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ φ)
          (IsLocalRing.closedPoint ℂ) = x.underlying
        rw [hred]
        exact (AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst (Wbl[X,I]).left
          (CommRingCat.of ℂ) x.left).symm
      rw [hcpDN]
      exact hxV)
    rw [htop]
  have hpU0 : (⊤ : (Spec (CommRingCat.of (DualNumber ℂ))).Opens) ≤ pε ⁻¹ᵁ U0 := by
    intro pt _
    show pε pt ∈ U0
    have hptV : φ pt ∈ V := hUφ (by trivial)
    have h1 : pε pt = F (φ pt) := by
      rw [← hφF, Scheme.Hom.comp_apply]
    rw [h1]
    exact hVle hptV
  obtain ⟨hfε, hpεπ⟩ := projectiveCoordinatePoint_snd (R := ℂ)
    (fun i : Fin 2 => if i = 0 then (1 : DualNumber ℂ) else DualNumber.eps) hspan
  dsimp only at hpεπ
  set fε : MvPolynomial (Fin 2) ℤᵘ →+*
      Γ(Spec (CommRingCat.of (DualNumber ℂ)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv.hom.comp
      (MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun i : Fin 2 => if i = 0 then (1 : DualNumber ℂ) else DualNumber.eps)) with hfεdef
  have hfε0 : fε (MvPolynomial.X 0) = 1 := by simp [hfεdef]
  have hfε1 : fε (MvPolynomial.X (1 - (0 : Fin 2))) =
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv.hom DualNumber.eps := by
    simp only [hfεdef, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
    rw [if_neg (by decide)]
  have hfε0top : (⊤ : (Spec (CommRingCat.of (DualNumber ℂ))).Opens) ≤
      (Spec (CommRingCat.of (DualNumber ℂ))).basicOpen (fε (MvPolynomial.X 0)) := by
    rw [hfε0, Scheme.basicOpen_one]
  have hprod : (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom.hom
      ((φ.appLE V ⊤ hUφ).hom (iW.app V (u • e))) = DualNumber.eps := by
    rw [hu, heq, hcomp φ F U0 V ⊤ hVle hUφ r]
    erw [happLE_congr' hφF]
    rw [hr_eq, hcomp pε π₂ basic U0 ⊤ le_rfl hpU0
        ((AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)).hom frac)]
    have hleptop : (⊤ : (Spec (CommRingCat.of (DualNumber ℂ))).Opens) ≤
        (pε ≫ π₂) ⁻¹ᵁ basic := by
      have h1 : (pε ≫ π₂) ⁻¹ᵁ
          AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0) = ⊤ := by
        show (projectiveCoordinatePoint (fun i : Fin 2 =>
            if i = 0 then (1 : DualNumber ℂ) else DualNumber.eps) hspan ≫
            pullback.snd (terminal.from S) (terminal.from (AlgebraicGeometry.Proj 𝒜))) ⁻¹ᵁ
            AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0) = ⊤
        rw [hpεπ, AlgebraicGeometry.Proj.fromOfGlobalSections_preimage_basicOpen
          𝒜 fε hfε Nat.zero_lt_one (MvPolynomial.isHomogeneous_X _ 0), hfε0,
          Scheme.basicOpen_one]
      show (⊤ : (Spec (CommRingCat.of (DualNumber ℂ))).Opens) ≤
        (pε ≫ π₂) ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (MvPolynomial.X 0)
      rw [h1]
    have step := happLE_congr' hpεπ basic ⊤ hleptop
      ((AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)).hom frac)
    erw [show (pε ≫ π₂).appLE basic ⊤ hleptop
        ((AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)).hom frac) =
        (AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 fε hfε).appLE basic ⊤
          (hpεπ ▸ hleptop)
          ((AlgebraicGeometry.Proj.awayToSection 𝒜 (MvPolynomial.X 0)).hom frac) from step]
    rw [Stacks.AlgebraicGeometry.ProjTwistPinnedChart.appLE_awayToSection_fromOfGlobalSections
      𝒜 fε hfε Nat.zero_lt_one (MvPolynomial.isHomogeneous_X _ 0) rfl _ hfε0top frac,
      hfracdef,
      Stacks.AlgebraicGeometry.ProjTwistPinnedChart.projAwayHom_mk_of_app_eq_one
        𝒜 fε (MvPolynomial.isHomogeneous_X _ 0) hfε0 1 (MvPolynomial.X (1 - (0 : Fin 2)))
        (by simpa using MvPolynomial.isHomogeneous_X ℤᵘ (1 - (0 : Fin 2)))]
    simp only [hfε0, hfε1, Scheme.basicOpen_one,
      Stacks.ProjGlobalSectionsAppTop.resTop]
    have hcomp2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Stacks.ProjGlobalSectionsAppTop.resTop_comp hfε0top))
      ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv.hom DualNumber.eps)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hcomp2
    rw [hcomp2]
    simp
  have htmem : iW.app V e ∈ (E[X,I]).sections V := by
    show ((eqToHom hobj ≫ (E[X,I]).sheafι).app V) e ∈ (E[X,I]).sections V
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact Scheme.IdealSheafData.sheafι_app_mem (E[X,I]) V _
  have hxleft : x.left = (z ≫ σ).left ≫ (C[X,I]).exceptionalDivisor.subschemeι := by
    have hx_eq : x = z ≫ σ ≫ jOver := by
      show (Point.continuousMap jOver) ((Point.continuousMap σ) z) = z ≫ σ ≫ jOver
      simp [Point.continuousMap, Point.map, Category.assoc]
    rw [hx_eq]
    simp only [Over.comp_left]
    rw [show jOver.left = (C[X,I]).exceptionalDivisor.subschemeι from Over.homMk_left _ _,
      ← Category.assoc]
  have htop : (⊤ : (S).Opens) ≤ (z ≫ σ).left ⁻¹ᵁ
      ((C[X,I]).exceptionalDivisor.subschemeι ⁻¹ᵁ V) := by
    intro pt _
    have e1 : (C[X,I]).exceptionalDivisor.subschemeι ((z ≫ σ).left pt) = x.underlying := by
      rw [hSpt4 pt]
      calc (C[X,I]).exceptionalDivisor.subschemeι ((z ≫ σ).left (IsLocalRing.closedPoint ℂ))
          = ((z ≫ σ).left ≫ (C[X,I]).exceptionalDivisor.subschemeι)
              (IsLocalRing.closedPoint ℂ) :=
            (Scheme.Hom.comp_apply (z ≫ σ).left
              (C[X,I]).exceptionalDivisor.subschemeι (IsLocalRing.closedPoint ℂ)).symm
        _ = x.left (IsLocalRing.closedPoint ℂ) := by rw [← hxleft]
        _ = x.underlying :=
            (AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst (Wbl[X,I]).left
              (CommRingCat.of ℂ) x.left).symm
    show (C[X,I]).exceptionalDivisor.subschemeι ((z ≫ σ).left pt) ∈ V
    rw [e1]
    exact hxV
  have he_fst : ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom.hom
      ((φ.appLE V ⊤ hUφ).hom (iW.app V e))).fst = 0 := by
    have h1 : ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom.hom
        ((φ.appLE V ⊤ hUφ).hom (iW.app V e))).fst =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
          ((Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)).appTop.hom
            ((φ.appLE V ⊤ hUφ).hom (iW.app V e))) := by
      have hnat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)))
        ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom.hom
          ((φ.appLE V ⊤ hUφ).hom (iW.app V e)))
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hnat
      have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom hnat
      simp only [Iso.inv_hom_id_apply, Iso.hom_inv_id_apply, AlgHom.coe_toRingHom,
        TrivSqZeroExt.fstHom_apply] at h2
      exact h2
    rw [h1]
    have h2 : (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)).appTop.hom
        ((φ.appLE V ⊤ hUφ).hom (iW.app V e)) =
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ φ).appLE V ⊤
          (le_top.trans ((TopologicalSpace.Opens.map
            (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)).base).map
            (homOfLE hUφ)).le) (iW.app V e) := by
      rw [← happTop _ le_rfl ((φ.appLE V ⊤ hUφ).hom (iW.app V e)),
        hcomp (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom))
          φ V ⊤ ⊤ hUφ le_rfl (iW.app V e)]
    rw [h2]
    erw [happLE_congr' hred, happLE_congr' hxleft]
    rw [← hcomp (z ≫ σ).left (C[X,I]).exceptionalDivisor.subschemeι V
        ((C[X,I]).exceptionalDivisor.subschemeι ⁻¹ᵁ V) ⊤ le_rfl htop (iW.app V e)]
    have h0 : (C[X,I]).exceptionalDivisor.subschemeι.appLE V
        ((C[X,I]).exceptionalDivisor.subschemeι ⁻¹ᵁ V) le_rfl (iW.app V e) = 0 := by
      rw [Scheme.Hom.appLE_eq_app]
      exact (E[X,I]).mem_sections_iff.mp htmem
    rw [h0]
    simp
  refine ⟨V, sV, hVle, hxV, ?_, ?_⟩
  · have hnv0 := invertibleIdealLocalFrame_nonvanishing L iW φ hUφ u e he_nv hprod he_fst
    rw [hu, hred, ← hxpt] at hnv0
    exact hnv0
  · rw [heq, hPB F U0 V hVle r]

end HodgeAtoms

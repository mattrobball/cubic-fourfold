module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction

import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap.chart_data.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Limits
open MonoidalCategory MvPolynomial
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "𝒰₀" => (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
  (X : Fin 2 → MvPolynomial (Fin 2) (ULift.{0} ℤ)) (fun i => isHomogeneous_X _ i) (fun _ => Nat.zero_lt_one)
  (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) (ULift.{0} ℤ))).openCover
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "q" => (pullback.snd (T).hom (P).hom ≫ π₂)
set_option hygiene false in
local notation "𝒱" => (𝒰₀).pullback₁ q
local notation "hT" => TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
  (TauCeti.SplitTorus.characterGroup (Fin 1))

/-- A morphism to the projective line over `ℂ`, fixed by the standard scaling
action, agrees on underlying schemes with a constant endpoint section on each
member of some open cover. The cover may be taken as the pullback of the
standard Proj cover, and the statement includes nonreduced test schemes. -/
@[blueprint "fixed_projective_line_locally_endpoint"]
theorem fixedProjectiveLine_locally_endpoint
    (Q : Over S) (ψ : Q ⟶ P)
    (hψ : MonoidalCategory.whiskerLeft T ψ ≫
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul =
      CartesianMonoidalCategory.snd T Q ≫ ψ) :
    ∃ 𝒰 : Scheme.OpenCover.{0} Q.left, ∀ j : 𝒰.I₀, ∃ i : Fin 2,
      𝒰.f j ≫ ψ.left =
        (𝒰.f j ≫ Q.hom) ≫ (scalingActionEndpoint (B := S) i).left := by
  classical
  have hact :
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul =
        projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) :=
    projectiveLineChartAction_smul
  let ρ : Q.left ⟶ Proj 𝒜 := ψ.left ≫ π₂
  refine ⟨(𝒰₀).pullback₁ ρ, ?_⟩
  intro j
  refine ⟨j, ?_⟩
  -- `b` is the `j`-th member of the pulled-back cover, `a` its lift to chart `j`.
  set b : ((𝒰₀).pullback₁ ρ).X j ⟶ Q.left := ((𝒰₀).pullback₁ ρ).f j with hbdef
  let a : ((𝒰₀).pullback₁ ρ).X j ⟶ (𝒰₀).X j := (𝒰₀).pullbackHom ρ j
  have ha_map : a ≫ (𝒰₀).f j = b ≫ ρ :=
    Scheme.Cover.pullbackHom_map (𝒰₀) ρ j
  -- The torus point `-1` over `ℂ`, base-changed to the `j`-th member.
  let pt := (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
    (sigma := Fin 1)).symm (fun _ => (-1 : ℂˣ))
  let τ0 : ((𝒰₀).pullback₁ ρ).X j ⟶ (T).left := (b ≫ Q.hom) ≫ pt.left
  have hτ0_hom : τ0 ≫ (T).hom = b ≫ Q.hom := by
    have hw := Over.w pt
    calc τ0 ≫ (T).hom = (b ≫ Q.hom) ≫ (pt.left ≫ (T).hom) := Category.assoc _ _ _
      _ = (b ≫ Q.hom) ≫ ((Spec (CommRingCat.of ℂ)).asOver S).hom :=
          congrArg ((b ≫ Q.hom) ≫ ·) hw
      _ = (b ≫ Q.hom) ≫ 𝟙 S := by
          have hself : (S ↘ S) = 𝟙 S := by
            rw [AlgebraicGeometry.specOverSpec_over]
            simp
          exact congrArg ((b ≫ Q.hom) ≫ ·) hself
      _ = b ≫ Q.hom := Category.comp_id _
  let τ : ((𝒰₀).pullback₁ ρ).X j ⟶ (T ⊗ Q).left :=
    pullback.lift τ0 b hτ0_hom
  have hτP_proof : τ0 ≫ (T).hom = (b ≫ ψ.left) ≫ (P).hom := by
    rw [hτ0_hom, Category.assoc, Over.w ψ]
  let τP : ((𝒰₀).pullback₁ ρ).X j ⟶ (T ⊗ P).left :=
    pullback.lift τ0 (b ≫ ψ.left) hτP_proof
  have hτ_fst : τ ≫ pullback.fst (T).hom (Q).hom = τ0 :=
    pullback.lift_fst _ _ _
  have hτ_snd : τ ≫ pullback.snd (T).hom (Q).hom = b :=
    pullback.lift_snd _ _ _
  have hτP_fst : τP ≫ pullback.fst (T).hom (P).hom = τ0 :=
    pullback.lift_fst _ _ _
  have hτP_snd : τP ≫ pullback.snd (T).hom (P).hom = b ≫ ψ.left :=
    pullback.lift_snd _ _ _
  have hτ_whisk : τ ≫ (T ◁ ψ).left = τP := by
    apply pullback.hom_ext
    · calc (τ ≫ (T ◁ ψ).left) ≫ pullback.fst (T).hom (P).hom
          = τ ≫ pullback.fst (T).hom (Q).hom := by
            rw [Category.assoc, Over.whiskerLeft_left_fst]
        _ = τ0 := hτ_fst
        _ = τP ≫ pullback.fst (T).hom (P).hom := hτP_fst.symm
    · calc (τ ≫ (T ◁ ψ).left) ≫ pullback.snd (T).hom (P).hom
          = (τ ≫ pullback.snd (T).hom (Q).hom) ≫ ψ.left := by
            rw [Category.assoc τ (T ◁ ψ).left (pullback.snd (T).hom (P).hom),
              Over.whiskerLeft_left_snd,
              ← Category.assoc τ (pullback.snd (T).hom (Q).hom) ψ.left]
        _ = b ≫ ψ.left := by rw [hτ_snd]
        _ = τP ≫ pullback.snd (T).hom (P).hom := hτP_snd.symm
  -- Project fixedness to `Proj 𝒜`.
  have hψ' : MonoidalCategory.whiskerLeft T ψ ≫
        projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) =
      CartesianMonoidalCategory.snd T Q ≫ ψ := by
    rw [← hact]; exact hψ
  have hfix : (T ◁ ψ).left ≫
        (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂ =
      (CartesianMonoidalCategory.snd T Q).left ≫ ψ.left ≫ π₂ := by
    have h2 := congrArg Over.Hom.left hψ'
    simp only [Over.comp_left] at h2
    calc (T ◁ ψ).left ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂
        = ((T ◁ ψ).left ≫
            (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left) ≫ π₂ :=
          (Category.assoc _ _ _).symm
      _ = ((CartesianMonoidalCategory.snd T Q).left ≫ ψ.left) ≫ π₂ := by rw [h2]
      _ = (CartesianMonoidalCategory.snd T Q).left ≫ ψ.left ≫ π₂ :=
          Category.assoc _ _ _
  -- Lift `(τP, a)` to the pulled-back chart cover for the scaling morphism.
  have hτPq : τP ≫ q = a ≫ (𝒰₀).f j := by
    calc τP ≫ q = (b ≫ ψ.left) ≫ π₂ := by
          show τP ≫ (pullback.snd (T).hom (P).hom ≫ π₂) = _
          rw [← Category.assoc τP (pullback.snd (T).hom (P).hom) π₂, hτP_snd]
      _ = b ≫ ρ := by
          show (b ≫ ψ.left) ≫ π₂ = b ≫ (ψ.left ≫ π₂)
          exact Category.assoc _ _ _
      _ = a ≫ (𝒰₀).f j := ha_map.symm
  let l : ((𝒰₀).pullback₁ ρ).X j ⟶ (𝒱).X j :=
    pullback.lift τP a hτPq
  have hl_fst : l ≫ (𝒱).f j = τP := pullback.lift_fst _ _ _
  have hl_snd : l ≫ (𝒰₀).pullbackHom q j = a := pullback.lift_snd _ _ _
  have hchart_eq : l ≫ scalingActionChartMap (k := ℂ) (index := Fin 1) j =
      a ≫ (𝒰₀).f j := by
    have hglue := Scheme.Cover.ι_glueMorphisms (𝒱)
      (scalingActionChartMap (k := ℂ) (index := Fin 1))
      (scalingActionChartMap_overlap (k := ℂ) (index := Fin 1)) j
    have hscal := projectiveLineScalingMorphism_left_snd (k := ℂ) (index := Fin 1)
    calc l ≫ scalingActionChartMap (k := ℂ) (index := Fin 1) j
        = (l ≫ (𝒱).f j) ≫ Scheme.Cover.glueMorphisms (𝒱)
            (scalingActionChartMap (k := ℂ) (index := Fin 1))
            (scalingActionChartMap_overlap (k := ℂ) (index := Fin 1)) := by
          rw [← hglue, ← Category.assoc]
      _ = τP ≫ Scheme.Cover.glueMorphisms (𝒱)
            (scalingActionChartMap (k := ℂ) (index := Fin 1))
            (scalingActionChartMap_overlap (k := ℂ) (index := Fin 1)) := by
          rw [hl_fst]
      _ = τP ≫ (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂ := by
          rw [← hscal]
      _ = (τ ≫ (T ◁ ψ).left) ≫
            (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂ := by
          rw [hτ_whisk]
      _ = τ ≫ (T ◁ ψ).left ≫
            (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).left ≫ π₂ :=
          Category.assoc _ _ _
      _ = τ ≫ (CartesianMonoidalCategory.snd T Q).left ≫ ψ.left ≫ π₂ := by
          rw [hfix]
      _ = (τ ≫ pullback.snd (T).hom (Q).hom) ≫ ψ.left ≫ π₂ := by
          rw [Over.snd_left,
            ← Category.assoc τ (pullback.snd (T).hom (Q).hom) (ψ.left ≫ π₂)]
      _ = b ≫ ψ.left ≫ π₂ := by rw [hτ_snd]
      _ = b ≫ ρ := rfl
      _ = a ≫ (𝒰₀).f j := ha_map.symm
  -- The chart index `i : Fin 2` (the cover index `j` read in `Fin 2`), and its endpoint factor.
  let i : Fin 2 := by
    set_option backward.isDefEq.respectTransparency false in exact j
  set fε : MvPolynomial (Fin 2) (ULift.{0} ℤ) →+* Γ(S, ⊤) :=
    eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
      (fun t => if t = i then 1 else 0)
    with hfεdef
  have hfεX : fε (X i) = 1 := by simp [hfεdef]
  have hfε : Ideal.map fε (HomogeneousIdeal.irrelevant 𝒜).toIdeal = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hfεX]
    exact Ideal.mem_map_of_mem fε
      (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (isHomogeneous_X _ i))
  have hε : scalingActionEndpoint (B := S) i =
      Over.homMk (pullback.lift (𝟙 S) (Proj.fromOfGlobalSections 𝒜 fε hfε) (terminal.hom_ext _ _))
        (by exact pullback.lift_fst _ _ _) := by
    rw [scalingActionEndpoint]
  have hεsec : (scalingActionEndpoint (B := S) i).left ≫ π₂ =
      Proj.fromOfGlobalSections 𝒜 fε hfε := by
    rw [hε]
    change (pullback.lift (𝟙 S) (Proj.fromOfGlobalSections 𝒜 fε hfε) (terminal.hom_ext _ _)) ≫ π₂ = _
    exact pullback.lift_snd _ _ _
  have hpre0 : Proj.fromOfGlobalSections 𝒜 fε hfε ⁻¹ᵁ Proj.basicOpen 𝒜 (X i) =
      (S).basicOpen (fε (X i)) :=
    Proj.fromOfGlobalSections_preimage_basicOpen (X := S) 𝒜 fε hfε Nat.zero_lt_one
      (isHomogeneous_X _ i)
  have hpre1 : (S).basicOpen (fε (X i)) = ⊤ := by
    rw [hfεX]
    exact Scheme.basicOpen_one S
  have hstep : ((S).basicOpen (fε (X i))).ι ≫ Proj.fromOfGlobalSections 𝒜 fε hfε =
      Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
        (Proj.basicOpen 𝒜 (X i)).ι := by
    apply (cancel_epi (Scheme.isoOfEq S hpre0).hom).mp
    simp only [← Category.assoc, Scheme.isoOfEq_hom_ι,
      ← Proj.fromOfGlobalSections_morphismRestrict (X := S) 𝒜 fε hfε Nat.zero_lt_one
        (isHomogeneous_X _ i), morphismRestrict_ι]
  have hkey : (Scheme.topIso S).hom ≫ Proj.fromOfGlobalSections 𝒜 fε hfε =
      (Scheme.isoOfEq S hpre1).inv ≫
        Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
          (Proj.basicOpen 𝒜 (X i)).ι := by
    have hι : ((S).basicOpen (fε (X i))).ι =
        (Scheme.isoOfEq S hpre1).hom ≫ (Scheme.topIso S).hom :=
      (Scheme.isoOfEq_hom_ι S hpre1).symm
    rw [← hstep, hι]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hw : (scalingActionEndpoint (B := S) i).left ≫ π₂ =
      ((Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
        Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
        (Proj.basicOpenIsoSpec 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one).hom) ≫
        Proj.awayι 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one := by
    have haw : Proj.awayι 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one =
        (Proj.basicOpenIsoSpec 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one).inv ≫
          (Proj.basicOpen 𝒜 (X i)).ι := rfl
    rw [hεsec, haw]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← hkey]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let fac : S ⟶ (𝒰₀).X i := (Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
    Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
    (Proj.basicOpenIsoSpec 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one).hom
  have hfac : (scalingActionEndpoint (B := S) i).left ≫ π₂ = fac ≫ (𝒰₀).f i := hw
  -- Cancel the chart inclusion in the chart equation.
  haveI : IsOpenImmersion ((𝒰₀).f i) :=
    IsOpenImmersion.comp
      (Proj.basicOpenIsoSpec 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one).inv
      (Proj.basicOpen 𝒜 (X i)).ι
  have hchartData := scalingActionChartData (k := ℂ) (index := Fin 1) i
  have haX : a = l ≫ ((𝒱).X i).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i)) := by
    apply (cancel_mono ((𝒰₀).f i)).mp
    calc a ≫ (𝒰₀).f i = l ≫ scalingActionChartMap (k := ℂ) (index := Fin 1) i :=
          hchart_eq.symm
      _ = (l ≫ ((𝒱).X i).toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i))) ≫
            (𝒰₀).f i := by
          rw [hchartData.1]
          exact (congrArg (l ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  -- The chart ratio on the `j`-th member, and its two evaluations.
  let tA : HomogeneousLocalization.Away 𝒜 (X i) :=
    HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
      (by simpa using isHomogeneous_X (ULift.{0} ℤ) (1 - i))
  let φa : HomogeneousLocalization.Away 𝒜 (X i) →+*
      Γ(((𝒰₀).pullback₁ ρ).X j, ⊤) :=
    a.appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom
  have hnat : (Spec.map (CommRingCat.ofHom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i))).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) =
      (Scheme.ΓSpecIso (CommRingCat.of Γ((𝒱).X i, ⊤))).inv.hom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i tA) := by
    have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i))).symm) tA
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using h2
  have hto : ((𝒱).X i).toSpecΓ.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of Γ((𝒱).X i, ⊤))).inv.hom
        (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i tA)) =
      scalingActionChartRingMap (k := ℂ) (index := Fin 1) i tA := by
    have e := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Iso.inv_hom_id (Scheme.ΓSpecIso Γ((𝒱).X i, ⊤))))
      (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i tA)
    simpa only [Scheme.toSpecΓ_appTop, CommRingCat.of_carrier, CommRingCat.hom_comp,
      CommRingCat.hom_id, RingHom.comp_apply, RingHom.id_apply] using e
  have h1 : φa tA =
      l.appTop.hom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i tA) := by
    calc φa tA = a.appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) :=
        rfl
      _ = (l ≫ ((𝒱).X i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i))).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) :=
        congrArg (fun f => f.appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA)) haX
      _ = l.appTop.hom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i tA) := by
        have hcomp : ((𝒱).X i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i)) =
            ((𝒱).X i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i)) := rfl
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
        rw [hnat, hto]
  -- The two factors in the chart-data formula.
  let aV : Γ((𝒱).X i, ⊤) :=
    ((𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1))
  let tV : Γ((𝒱).X i, ⊤) :=
    ((𝒰₀).pullbackHom q i).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA)
  have h2 : scalingActionChartRingMap (k := ℂ) (index := Fin 1) i tA = aV * tV := by
    have hdata := hchartData.2 1 (X (1 - i))
      (by simpa using isHomogeneous_X (ULift.{0} ℤ) (1 - i))
    have hne : ∀ a : Fin 2, (1 - a) ≠ a := by decide
    calc scalingActionChartRingMap (k := ℂ) (index := Fin 1) i tA
        = eval₂Hom ((Int.castRingHom Γ((𝒱).X i, ⊤)).comp ULift.ringEquiv.toRingHom)
            (fun t => if t = i then 1 else aV * tV) (X (1 - i)) := hdata
      _ = aV * tV := by simp [hne i]
  have htV : l.appTop.hom tV = φa tA := by
    have hl_snd_i : l ≫ (𝒰₀).pullbackHom q i = a := hl_snd
    show l.appTop.hom (((𝒰₀).pullbackHom q i).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA)) =
      φa tA
    have hcomp : (l ≫ (𝒰₀).pullbackHom q i).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) =
        l.appTop.hom (((𝒰₀).pullbackHom q i).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA)) := by
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
      exact rfl
    rw [← hcomp, hl_snd_i]
    rfl
  have haV : l.appTop.hom aV = -1 := by
    let cpt : Fin 1 → ℂˣ := fun _ => -1
    let φpt : MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ)) →ₐ[ℂ] ℂ :=
      ((TauCeti.SplitTorus.pointsMulEquiv (R := ℂ) (A := ℂ) (σ := Fin 1)).symm cpt).ofConv
    have hφpt_pos : φpt (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (default : Fin 1) 1)) 1) = -1 := by
      have h := TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single
        (R := ℂ) (A := ℂ) cpt (default : Fin 1)
      simpa [φpt, cpt] using h
    have hφpt : φpt (MonoidAlgebra.single (Multiplicative.ofAdd
        (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1) = -1 := by
      by_cases hi : i = 0
      · rw [if_pos hi]; exact hφpt_pos
      · rw [if_neg hi]
        have hmul : φpt (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) (-1))) 1) *
            φpt (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) 1)) 1) = 1 := by
          rw [← map_mul]
          have h1m : MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) (-1))) (1 : ℂ) *
              MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) 1)) (1 : ℂ) =
              (1 : MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))) := by
            simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
          rw [h1m, map_one]
        rw [hφpt_pos] at hmul
        calc φpt (MonoidAlgebra.single (Multiplicative.ofAdd
              (Finsupp.single (default : Fin 1) (-1))) 1)
            = -(φpt (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) (-1))) 1) * -1) := by ring
          _ = -1 := by rw [hmul]
    have hpt_eq : pt.left ≫ eqToHom hT =
        Spec.map (CommRingCat.ofHom φpt.toRingHom) := by
      have hptleft : pt.left =
          Spec.map (CommRingCat.ofHom φpt.toRingHom) ≫ eqToHom (hT).symm := by
        have h1 : pt = (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv
            (R := ℂ) (A := ℂ) (TauCeti.SplitTorus.characterGroup (Fin 1))).symm
            ((TauCeti.SplitTorus.pointsMulEquiv (R := ℂ) (A := ℂ) (σ := Fin 1)).symm cpt) :=
          TauCeti.SplitTorus.schemePointsMulEquiv_symm_apply cpt
        rw [h1]
        exact TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_symm_apply_left _ _
      rw [hptleft]
      have hid : eqToHom (hT).symm ≫ eqToHom hT =
          𝟙 (Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))) := by
        rw [eqToHom_trans]
        exact eqToHom_refl _ ((hT).symm.trans hT)
      exact ((Category.assoc
        (Spec.map (CommRingCat.ofHom φpt.toRingHom) :
          S ⟶ Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ)))))
        (eqToHom (hT).symm) (eqToHom hT)).trans
        (congrArg
          ((Spec.map (CommRingCat.ofHom φpt.toRingHom) :
            S ⟶ Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))) ≫ ·)
          hid)).trans (Category.comp_id _)
    have hl_fst_i : l ≫ (𝒱).f i = τP := hl_fst
    have hcomp_map : (l ≫ (𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT) =
        (b ≫ Q.hom) ≫ Spec.map (CommRingCat.ofHom φpt.toRingHom) := by
      calc (l ≫ (𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT)
          = ((l ≫ (𝒱).f i) ≫ pullback.fst (T).hom (P).hom) ≫ eqToHom hT := by
            simp only [Category.assoc]
        _ = τ0 ≫ eqToHom hT := by rw [hl_fst_i, hτP_fst]
        _ = ((b ≫ Q.hom) ≫ pt.left) ≫ eqToHom hT := rfl
        _ = (b ≫ Q.hom) ≫ (pt.left ≫ eqToHom hT) := Category.assoc _ _ _
        _ = (b ≫ Q.hom) ≫ Spec.map (CommRingCat.ofHom φpt.toRingHom) :=
          congrArg ((b ≫ Q.hom) ≫ ·) hpt_eq
    calc l.appTop.hom aV
        = ((b ≫ Q.hom) ≫ Spec.map (CommRingCat.ofHom φpt.toRingHom)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1)) := by
          show l.appTop.hom (((𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1))) = _
          have hc : ((l ≫ (𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1))) =
              l.appTop.hom (((𝒱).f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
                ((Scheme.ΓSpecIso (CommRingCat.of
                  (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                  (MonoidAlgebra.single (Multiplicative.ofAdd
                    (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1))) := by
            simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
            exact rfl
          rw [← hc, hcomp_map]
      _ = (b ≫ Q.hom).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (-1)) := by
          have hnatpt : (Spec.map (CommRingCat.ofHom φpt.toRingHom)).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1)) =
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
                (φpt.toRingHom (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1)) := by
            have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
              (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φpt.toRingHom)).symm)
              (MonoidAlgebra.single (Multiplicative.ofAdd
                (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1)
            simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
              AlgHom.toRingHom_eq_coe] using h2
          have hspec : (Spec.map (CommRingCat.ofHom φpt.toRingHom)).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1)) =
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (-1) := by
            rw [hnatpt]
            congr 1
          calc ((b ≫ Q.hom) ≫ Spec.map (CommRingCat.ofHom φpt.toRingHom)).appTop.hom
                ((Scheme.ΓSpecIso (CommRingCat.of
                  (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                  (MonoidAlgebra.single (Multiplicative.ofAdd
                    (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1))
              = (b ≫ Q.hom).appTop.hom ((Spec.map (CommRingCat.ofHom φpt.toRingHom)).appTop.hom
                  ((Scheme.ΓSpecIso (CommRingCat.of
                    (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                    (MonoidAlgebra.single (Multiplicative.ofAdd
                      (Finsupp.single (default : Fin 1) (if i = 0 then 1 else -1))) 1))) := by
                simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
                exact rfl
            _ = (b ≫ Q.hom).appTop.hom
                  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (-1)) :=
                congrArg _ hspec
      _ = -1 := by simp
  have ht_eq : φa tA = -φa tA := by
    calc φa tA = l.appTop.hom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i tA) := h1
      _ = l.appTop.hom (aV * tV) := by rw [h2]
      _ = -1 * φa tA := by rw [map_mul, haV, htV]
      _ = -φa tA := by simp
  -- Hence the ratio vanishes: `2` is a unit on a complex scheme.
  have ht0 : φa tA = 0 := by
    have hsum : φa tA + φa tA = 0 := by
      nth_rewrite 2 [ht_eq]
      simp
    have hunit : IsUnit (2 : Γ(((𝒰₀).pullback₁ ρ).X j, ⊤)) := by
      have h2ℂ : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
      have hmap : ((b ≫ Q.hom).appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) (2 : ℂ) =
          (2 : Γ(((𝒰₀).pullback₁ ρ).X j, ⊤)) := by
        simp only [RingHom.comp_apply, map_ofNat]
      rw [← hmap]
      exact h2ℂ.map _
    apply hunit.mul_right_eq_zero.mp
    calc (2 : Γ(((𝒰₀).pullback₁ ρ).X j, ⊤)) * φa tA = φa tA + φa tA := by ring
      _ = 0 := hsum
  -- A ring hom out of the chart ring is determined by the ratio.
  have hscale : ∀ {R : Type} [CommRing R] (c : ULift.{0} ℤ →+* R) (v w : Fin 2 → R)
      (s : R), (∀ j, w j = s * v j) → ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{0} ℤ)),
      p.IsHomogeneous n → eval₂Hom c w p = s ^ n * eval₂Hom c v p := by
    intro R _ c v w s hw n p hp
    rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg := hp.degree_eq_sum_deg_support hd
    simp only [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ j, d j = n := by
      rw [hdeg]
      exact (Finset.sum_subset (Finset.subset_univ _) (by simp)).symm
    rw [hsum]
    ring
  have hC : ∀ {R : Type} [CommRing R] (f g : ULift.{0} ℤ →+* R), f = g := by
    intro R _ f g
    ext ⟨m⟩
    have e : (⟨m⟩ : ULift.{0} ℤ) = ((m : ℤ) : ULift.{0} ℤ) := by
      ext
      simp
    rw [e, map_intCast, map_intCast]
  have hother : ∀ a b : Fin 2, b ≠ a → b = 1 - a := by decide
  let L := Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{0} ℤ))
  let cA : ULift.{0} ℤ →+* HomogeneousLocalization.Away 𝒜 (X i) :=
    (Int.castRingHom (HomogeneousLocalization.Away 𝒜 (X i))).comp
      (ULift.ringEquiv.{0, 0} (R := ℤ)).toRingHom
  have hgen : ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{0} ℤ))
      (hp : p ∈ 𝒜 (n • (1 : ℕ))),
      HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp =
        eval₂Hom cA (fun j => if j = i then 1 else tA) p := by
    intro n p hp
    apply HomogeneousLocalization.val_injective
    let v : HomogeneousLocalization.Away 𝒜 (X i) →+* L := algebraMap _ _
    rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply,
      ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    change Localization.mk p (⟨X i ^ n, n, rfl⟩ :
      Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{0} ℤ))) = _
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    have hp' : p.IsHomogeneous n := by simpa using hp
    let e : MvPolynomial (Fin 2) (ULift.{0} ℤ) →+* L := algebraMap _ _
    have he : e = eval₂Hom (v.comp cA) (fun j => e (X j)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [coe_eval₂Hom, eval₂_C]
        exact RingHom.congr_fun (hC (e.comp C) (v.comp cA)) a
      · intro j
        simp
    have hw : ∀ j, e (X j) = e (X i) * v (if j = i then 1 else tA) := by
      intro j
      by_cases hj : j = i
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        rw [hother i j hj]
        change _ = e (X i) * Localization.mk (X (1 - i))
          (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{0} ℤ)))
        rw [Localization.mk_eq_mk', mul_comm]
        simp only [pow_one]
        exact (IsLocalization.mk'_spec L (X (1 - i))
          (⟨X i, 1, by simp⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{0} ℤ)))).symm
    have key := hscale (v.comp cA) (fun j => v (if j = i then 1 else tA))
      (fun j => e (X j)) (e (X i)) hw n p hp'
    change e p = _
    rw [he, key, mul_comm, map_pow]
  have hφ : ∀ {R : Type} [CommRing R] (φ : HomogeneousLocalization.Away 𝒜 (X i) →+* R)
      (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{0} ℤ)) (hp : p ∈ 𝒜 (n • (1 : ℕ))),
      φ (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) =
        eval₂Hom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
          (fun j => if j = i then 1 else φ tA) p := by
    intro R _ φ n p hp
    rw [hgen n p hp, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom,
      hC (φ.comp cA) ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)]
    congr 2
    funext j
    split_ifs <;> simp
  -- The endpoint factor also sends the ratio to `0`.
  have hf0 : fε (X (1 - i)) = 0 := by
    have hne : ∀ a : Fin 2, (1 - a) ≠ a := by decide
    simp [hfεdef, hne i]
  have huψ : IsUnit ((((S).presheaf.map
      (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε) (X i)) :=
    (S).toRingedSpace.isUnit_res_basicOpen (fε (X i))
  have hφ0 : (HomogeneousLocalization.Away.lift 𝒜
        (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
        huψ) tA = 0 := by
    show (HomogeneousLocalization.Away.lift 𝒜
          (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
          huψ)
        (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
          (by simpa using isHomogeneous_X (ULift.{0} ℤ) (1 - i))) = 0
    erw [HomogeneousLocalization.Away.lift_mk]
    simp [hf0]
  have hfac0 : fac.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) = 0 := by
    have hnat : (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift 𝒜
          (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
          huψ))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) =
        (Scheme.ΓSpecIso (CommRingCat.of Γ(S, (S).basicOpen (fε (X i))))).inv.hom
          ((HomogeneousLocalization.Away.lift 𝒜
            (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
            huψ) tA) := by
      have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (HomogeneousLocalization.Away.lift 𝒜
            (((S).presheaf.map (homOfLE (show (S).basicOpen (fε (X i)) ≤ ⊤ from le_top)).op).hom.comp fε)
            huψ))).symm) tA
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using h2
    show ((Scheme.topIso S).inv ≫ (Scheme.isoOfEq S hpre1).inv ≫
        Proj.toBasicOpenOfGlobalSections 𝒜 fε rfl Nat.zero_lt_one (isHomogeneous_X _ i) ≫
        (Proj.basicOpenIsoSpec 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one).hom).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) = 0
    erw [TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq 𝒜 fε Nat.zero_lt_one
      (isHomogeneous_X _ i)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Scheme.Hom.comp_appTop,
      CommRingCat.hom_comp, RingHom.comp_apply]
    simp [hnat, hφ0]
  let φb : HomogeneousLocalization.Away 𝒜 (X i) →+*
      Γ(((𝒰₀).pullback₁ ρ).X j, ⊤) :=
    ((b ≫ Q.hom) ≫ fac).appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom
  have hφb0 : φb tA = 0 := by
    have hc : ((b ≫ Q.hom) ≫ fac).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) =
        (b ≫ Q.hom).appTop.hom (fac.appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA)) := by
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
      exact rfl
    calc φb tA = ((b ≫ Q.hom) ≫ fac).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA) :=
        rfl
      _ = (b ≫ Q.hom).appTop.hom (fac.appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom tA)) :=
        hc
      _ = 0 := by rw [hfac0, map_zero]
  -- Compare the two maps into the chart on all fractions.
  have ha_fac : a = (b ≫ Q.hom) ≫ fac := by
    apply AlgebraicGeometry.ext_to_Spec
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective 𝒜 (isHomogeneous_X _ i) r
    show φa (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) =
      φb (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp)
    rw [hφ φa n p hp, hφ φb n p hp, ht0, hφb0]
  -- Conclude by the two pullback projections to `S` and to `Proj 𝒜`.
  apply pullback.hom_ext
  · show (b ≫ ψ.left) ≫ (P).hom =
      ((b ≫ Q.hom) ≫ (scalingActionEndpoint (B := S) i).left) ≫ (P).hom
    rw [Category.assoc, Over.w ψ, Category.assoc, Over.w (scalingActionEndpoint (B := S) i)]
    simp
  · calc (b ≫ ψ.left) ≫ π₂ = a ≫ (𝒰₀).f i := by
          calc (b ≫ ψ.left) ≫ π₂ = b ≫ ρ := by
                show (b ≫ ψ.left) ≫ π₂ = b ≫ (ψ.left ≫ π₂)
                exact Category.assoc _ _ _
            _ = a ≫ (𝒰₀).f i := ha_map.symm
      _ = ((b ≫ Q.hom) ≫ fac) ≫ (𝒰₀).f i := by rw [ha_fac]
      _ = (b ≫ Q.hom) ≫ (fac ≫ (𝒰₀).f i) := Category.assoc _ _ _
      _ = (b ≫ Q.hom) ≫ ((scalingActionEndpoint (B := S) i).left ≫ π₂) :=
          congrArg _ hfac.symm
      _ = ((b ≫ Q.hom) ≫ (scalingActionEndpoint (B := S) i).left) ≫ π₂ :=
          (Category.assoc _ _ _).symm

end HodgeAtoms

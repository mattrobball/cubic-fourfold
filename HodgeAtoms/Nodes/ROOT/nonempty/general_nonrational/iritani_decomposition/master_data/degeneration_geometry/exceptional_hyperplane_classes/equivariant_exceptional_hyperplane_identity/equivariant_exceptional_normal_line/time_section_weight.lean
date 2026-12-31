module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.chart_character_scaling
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_product_conormal_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.time_class_equivariance

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "P1" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
local notation "U₀" => Proj.basicOpen 𝒜 (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
local notation "t₀" => Proj.awayToSection 𝒜 (MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2))
  (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)) 1
    (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)) (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)))

private theorem appLE_congr_hom {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (x : Γ(Y, U)) :
    (f.appLE U V hf).hom x = (g.appLE U V hg).hom x := by
  subst h
  rfl

private theorem appLE_appLE_apply {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (W : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (k : X ⟶ Z)
    (hk : f ≫ g = k) (hW : W ≤ k ⁻¹ᵁ U) (x : Γ(Z, U)) :
    (f.appLE V W e₂).hom ((g.appLE U V e₁).hom x) = (k.appLE U W hW).hom x := by
  subst hk
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

/-- The time section of the zero chart of the projective line has torus weight one, pulled back
along any equivariant map to the projective line. -/
theorem timeSection_weight {W : Over S} [ModObj T W] (ψ : W ⟶ P1)
    (hψ : (ModObj.smul (M := T) (X := W)).left ≫ ψ.left =
      (T ◁ ψ).left ≫ (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left) :
    let χ : Γ((T).left, ⊤) :=
      (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) 1)) 1))
    let aW := (ModObj.smul (M := T) (X := W)).left
    let qW := (snd T W).left
    ∃ hle : (qW ≫ ψ.left) ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀) ≤ (aW ≫ ψ.left) ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀),
      ((aW ≫ ψ.left).appLE (π₂ ⁻¹ᵁ U₀) ((qW ≫ ψ.left) ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀)) hle).hom
          ((Scheme.Hom.app π₂ U₀).hom t₀) =
        (T ⊗ W).left.presheaf.map ((qW ≫ ψ.left) ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀)).leTop.op
            ((fst T W).left.appTop.hom χ) *
          ((qW ≫ ψ.left).appLE (π₂ ⁻¹ᵁ U₀) ((qW ≫ ψ.left) ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀)) le_rfl).hom
            ((Scheme.Hom.app π₂ U₀).hom t₀) := by
  intro χ aW qW
  obtain ⟨hw0, heq, -⟩ := projectiveTimeCharacter_explicit
  have hm2 : (T ◁ ψ).left ≫ (snd T P1).left = qW ≫ ψ.left :=
    congrArg CommaMorphism.left (whiskerLeft_snd T ψ)
  have hm1 : (T ◁ ψ).left ≫ (fst T P1).left = (fst T W).left :=
    congrArg CommaMorphism.left (whiskerLeft_fst T ψ)
  have hle0 : (qW ≫ ψ.left) ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀) ≤
      (T ◁ ψ).left ⁻¹ᵁ ((snd T P1).left ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀)) := by
    rw [← hm2]
    exact le_rfl
  have hle : (qW ≫ ψ.left) ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀) ≤ (aW ≫ ψ.left) ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀) := by
    rw [show aW ≫ ψ.left = (T ◁ ψ).left ≫
      (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul.left from hψ]
    exact hle0.trans ((T ◁ ψ).left.preimage_mono hw0)
  have hr : (Scheme.Modules.pullbackObjUnitIso π₂).hom.app (π₂ ⁻¹ᵁ U₀)
      (Scheme.Hom.pullbackSectionsLE π₂ (𝟙_ (Proj 𝒜).Modules) U₀ (π₂ ⁻¹ᵁ U₀) le_rfl t₀) =
      (Scheme.Hom.app π₂ U₀).hom t₀ := by
    exact (pullbackObjUnitIso_pullbackSectionsLE π₂ U₀ (π₂ ⁻¹ᵁ U₀) le_rfl t₀).trans
      (congrArg (fun φ => φ.hom t₀) (Scheme.Hom.appLE_eq_app π₂))
  have key := congrArg ((T ◁ ψ).left.appLE _ ((qW ≫ ψ.left) ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀)) hle0).hom heq
  rw [map_mul] at key
  refine ⟨hle, ?_⟩
  rw [← hr]
  refine (appLE_appLE_apply _ _ _ _ _ hw0 hle0 (aW ≫ ψ.left) hψ.symm hle _).symm.trans
    (key.trans ?_)
  congr 1
  · exact appLE_appLE_apply _ _ _ _ _ _ hle0 (fst T W).left hm1 le_top χ
  · exact appLE_appLE_apply _ _ _ _ _ _ hle0 (qW ≫ ψ.left) hm2 le_rfl _

/-- From the description of the time class in the zero chart, the time class on the fibre over
`t = 0` is the class of the time section. -/
theorem timeClass_data
    (Q : ∀ [IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left],
      (𝟙_ (Scheme.Modules S) ⟶
        (Scheme.Hom.conormal (scalingActionEndpoint (B := S) (0 : Fin 2)).left).obj) → Prop)
    (htime : (let x0 := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)
      let x1 := MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)
      let h0 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)
      let h1 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)
      let R0 := CommRingCat.of (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0)
      let ι0 := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0 h0
        Nat.zero_lt_one
      let P0 := pullback (terminal.from S) (terminal.from (Spec R0))
      let b0 : P0 ⟶ Spec R0 := pullback.snd _ _
      let a0 : P0 ⟶ (P1).left :=
        pullback.lift (pullback.fst _ _) (b0 ≫ ι0) (terminal.hom_ext _ _)
      let t := b0.appTop ((Scheme.ΓSpecIso R0).inv
        (HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) h0 1 x1 h1))
      ∃ (z0 : S ⟶ P0) (hz0cl : IsClosedImmersion z0)
        (hz0 : z0 ≫ a0 = (scalingActionEndpoint (B := S) (0 : Fin 2)).left)
        (hm : t ∈ z0.ker.sections ⊤),
        letI := hz0cl
        ∃ (u0 : 𝟙_ (Scheme.Modules S) ⟶ z0.conormal.obj),
        u0.app ⊤ (1 : Γ(S, ⊤)) =
          Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
            (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)) ∧
        ∃ (hzcl : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left),
          letI := hzcl
          ∃ (u : 𝟙_ (Scheme.Modules S) ⟶
              (Scheme.Hom.conormal (scalingActionEndpoint (B := S) (0 : Fin 2)).left).obj),
          (u ≫ (Scheme.Modules.pullbackId S).inv.app _ ≫ Stack.conormalSquareMap
              (i := (scalingActionEndpoint (B := S) (0 : Fin 2)).left) (i' := z0) (q := a0)
              (h := 𝟙 S) (hz0.trans (Category.id_comp _).symm) = u0) ∧
          Q u)) :
    ∃ (hzcl : IsClosedImmersion (scalingActionEndpoint (B := S) (0 : Fin 2)).left),
      letI := hzcl
      ∃ (u : 𝟙_ (Scheme.Modules S) ⟶
          (Scheme.Hom.conormal (scalingActionEndpoint (B := S) (0 : Fin 2)).left).obj)
        (g : Γ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sheaf, π₂ ⁻¹ᵁ U₀))
        (hz : ⊤ ≤ (scalingActionEndpoint (B := S) (0 : Fin 2)).left ⁻¹ᵁ (π₂ ⁻¹ᵁ U₀)),
        Q u ∧
        ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sheafι.val.app
            (Opposite.op (π₂ ⁻¹ᵁ U₀))).hom g = (Scheme.Hom.app π₂ U₀).hom t₀ ∧
        Scheme.Modules.Hom.app u ⊤ (1 : Γ(S, ⊤)) =
          Scheme.Modules.Hom.app
            (scalingActionEndpoint (B := S) (0 : Fin 2)).left.conormalObjIsoPullbackKer.inv ⊤
            ((scalingActionEndpoint (B := S) (0 : Fin 2)).left.pullbackSectionsLE
              (scalingActionEndpoint (B := S) (0 : Fin 2)).left.ker.sheaf (π₂ ⁻¹ᵁ U₀) ⊤ hz g) := by
  obtain ⟨z0, hz0cl, hz0, hm, u0, hu0, hzcl, u, hu, hQ⟩ := htime
  letI := hz0cl
  letI := hzcl
  obtain ⟨hpre, ha0, hr⟩ := projectiveZeroChartFacts
  haveI := ha0
  obtain ⟨g, hz, hg, hv⟩ := timeClass_of_chart hz0 _ hm u0 hu0 u hu (π₂ ⁻¹ᵁ U₀) _ hpre.ge hr
  exact ⟨hzcl, u, g, hz, hQ, hg, hv⟩

end HodgeAtoms

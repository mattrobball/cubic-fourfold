module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_time_chart_unit
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProjModel
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Polynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ℤᵘ" => ULift.{0} ℤ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 2) ℤᵘ
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
local notation "U₀" => Proj.basicOpen 𝒜 (MvPolynomial.X 0)
local notation "t₀" => Proj.awayToSection 𝒜 (MvPolynomial.X 0)
  (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
    (MvPolynomial.X (R := ℤᵘ) (1 : Fin 2)) (MvPolynomial.isHomogeneous_X ℤᵘ (1 : Fin 2)))

set_option backward.isDefEq.respectTransparency false in
/-- Identify the standard zero chart over the integers and evaluate its
coordinate at the complex endpoint. -/
@[blueprint "projective_time_chart"]
theorem projectiveTimeChart :
    let z := (scalingActionEndpoint (B := S) (0 : Fin 2)).left ≫ π₂
    ∃ (k : Spec (CommRingCat.of ℤ[X]) ⟶ Proj 𝒜) (_ : IsOpenImmersion k)
      (hk : ⊤ ≤ k ⁻¹ᵁ U₀) (hz : ⊤ ≤ z ⁻¹ᵁ U₀),
      k.opensRange = U₀ ∧
      k.appLE U₀ ⊤ hk t₀ = (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv Polynomial.X ∧
      z.appLE U₀ ⊤ hz t₀ = 0 := by
  intro z
  let R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0))
  let ι : Spec R ⟶ Proj 𝒜 :=
    Proj.awayι 𝒜 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ 0) Nat.zero_lt_one
  have : IsOpenImmersion ι :=
    IsOpenImmersion.comp (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 0)
      (MvPolynomial.isHomogeneous_X _ 0) Nat.zero_lt_one).inv (U₀).ι
  let frac : R := HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
    (MvPolynomial.X (R := ℤᵘ) (1 : Fin 2)) (MvPolynomial.isHomogeneous_X ℤᵘ (1 : Fin 2))
  have hι : ⊤ ≤ ι ⁻¹ᵁ U₀ := Proj.top_le_awayι_preimage_basicOpen _ _
  have haw : ι.appLE U₀ ⊤ hι t₀ = (Scheme.ΓSpecIso R).inv frac := by
    exact ConcreteCategory.congr_hom
      (Proj.awayToSection_comp_awayι_appLE (MvPolynomial.isHomogeneous_X ℤᵘ (0 : Fin 2))
        Nat.zero_lt_one) frac
  have hcomp {B : Scheme.{0}} (w : B ⟶ Spec R) :
      ∃ h : ⊤ ≤ (w ≫ ι) ⁻¹ᵁ U₀,
        (w ≫ ι).appLE U₀ ⊤ h t₀ = w.appTop ((Scheme.ΓSpecIso R).inv frac) := by
    have h : ⊤ ≤ (w ≫ ι) ⁻¹ᵁ U₀ :=
      (show ⊤ ≤ w ⁻¹ᵁ ⊤ from le_top).trans ((TopologicalSpace.Opens.map w.base).map (homOfLE hι)).le
    refine ⟨h, ?_⟩
    erw [← haw, ← Stacks.Smooth.appLE_top_top, ← ConcreteCategory.comp_apply (ι.appLE U₀ ⊤ hι),
      Scheme.Hom.appLE_comp_appLE]
  let E : ℤ[X] ≃+* R := (Polynomial.mapEquiv (ULift.ringEquiv : ℤᵘ ≃+* ℤ).symm).trans
    (Stacks.AlgebraicGeometry.projectiveLineProjChartRingEquiv ℤᵘ 0)
  have hE : E Polynomial.X = frac := by
    dsimp only [E]
    rw [RingEquiv.trans_apply, Polynomial.mapEquiv_apply, Polynomial.map_X,
      Stacks.AlgebraicGeometry.projectiveLineProjChartRingEquiv_X]
    rfl
  let e : CommRingCat.of ℤ[X] ≅ R := E.toCommRingCatIso
  let φ := e.inv
  obtain ⟨hk, hk'⟩ := hcomp (Spec.map φ)
  obtain ⟨z0, _, hz0, hm, _⟩ := exceptional_time_chart_unit
  let b := pullback.snd (terminal.from S) (terminal.from (Spec R))
  have he : z0 ≫ b ≫ ι = z := by
    dsimp only [z]
    rw [← hz0, Category.assoc, pullback.lift_snd]
  obtain ⟨hz, hz'⟩ := hcomp (z0 ≫ b)
  revert hz' hz
  rw [Category.assoc, he]
  intro hz hz'
  refine ⟨Spec.map φ ≫ ι, inferInstance, hk, hz, ?_, ?_, ?_⟩
  · rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact Proj.opensRange_awayι 𝒜 _ _ _
  · refine hk'.trans ((ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality φ).symm frac).trans ?_)
    change (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv (E.symm frac) = _
    rw [← hE, E.symm_apply_apply]
  · refine hz'.trans ?_
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    exact (Scheme.Hom.mem_ker_sections_iff z0).mp hm

end HodgeAtoms

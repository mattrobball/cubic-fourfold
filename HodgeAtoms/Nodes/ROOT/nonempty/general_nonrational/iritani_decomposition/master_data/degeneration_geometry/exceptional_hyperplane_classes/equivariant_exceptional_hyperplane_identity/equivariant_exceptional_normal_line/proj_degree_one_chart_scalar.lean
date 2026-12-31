module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- On `Proj` of a graded algebra, a map `α : 𝒪(1) → 𝒪` that sends the chart
frame of `y` to the coefficient section `a` sends `x/1` to the coefficient
section `m`, whenever `a • x = m • y` in degree one. -/
@[blueprint "proj_degree_one_chart_scalar"]
theorem proj_degree_one_chart_scalar
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (α : Proj.twistingSheaf 𝒜 1 ⟶ 𝟙_ (Proj 𝒜).Modules)
    (x y : 𝒜 1) (a m : R)
    (hxy : a • x = m • y)
    (V : (Proj 𝒜).Opens)
    (hV : V ≤ Proj.basicOpen 𝒜 (y : A))
    (hframe : α.app V (Proj.twistingSheaf.chartGenerator 1 (y : A) y.property V hV) =
      (Proj.toSpecCoeff 𝒜).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of R)).inv a)) :
    α.app V (Proj.toTwistingSheaf 𝒜 (j := 1) rfl V x) =
      (Proj.toSpecCoeff 𝒜).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of R)).inv m) := by
  set aGlob : Γ(Proj 𝒜, ⊤) :=
    (Proj.toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv a) with haGlob
  set mGlob : Γ(Proj 𝒜, ⊤) :=
    (Proj.toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv m) with hmGlob
  set xTop : Γ(Proj.twistingSheaf 𝒜 1, ⊤) :=
    Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ x with hxTop
  set yTop : Γ(Proj.twistingSheaf 𝒜 1, ⊤) :=
    Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ y with hyTop
  have hcross : aGlob • xTop = mGlob • yTop := by
    rw [haGlob, hmGlob, hxTop, hyTop, Proj.toSpecCoeff_appTop_smul_toTwistingSheaf,
      Proj.toSpecCoeff_appTop_smul_toTwistingSheaf, hxy]
  let iV : V ⟶ (⊤ : (Proj 𝒜).Opens) := homOfLE le_top
  have hcrossV :
      (Proj 𝒜).presheaf.map iV.op aGlob • Proj.toTwistingSheaf 𝒜 (j := 1) rfl V x =
        (Proj 𝒜).presheaf.map iV.op mGlob • Proj.toTwistingSheaf 𝒜 (j := 1) rfl V y := by
    have hmap := congrArg ((Proj.twistingSheaf 𝒜 1).presheaf.map iV.op) hcross
    simpa only [Scheme.Modules.map_smul, Proj.res_toTwistingSheaf, hxTop, hyTop] using hmap
  set aV : Γ(Proj 𝒜, V) :=
    (Proj.toSpecCoeff 𝒜).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of R)).inv a) with haV
  set mV : Γ(Proj 𝒜, V) :=
    (Proj.toSpecCoeff 𝒜).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of R)).inv m) with hmV
  have hcoeff (c : R) :
      (Proj 𝒜).presheaf.map iV.op
        ((Proj.toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv c)) =
      (Proj.toSpecCoeff 𝒜).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of R)).inv c) := by
    have eTop : (⊤ : (Proj 𝒜).Opens) ≤ (Proj.toSpecCoeff 𝒜) ⁻¹ᵁ ⊤ := by
      rw [Scheme.Hom.preimage_top]
    have happ : (Proj.toSpecCoeff 𝒜).appTop =
        (Proj.toSpecCoeff 𝒜).appLE ⊤ ⊤ eTop := by
      simpa [Scheme.Hom.preimage_top] using
        (Scheme.Hom.app_eq_appLE (Proj.toSpecCoeff 𝒜) (U := ⊤))
    have hmor := Scheme.Hom.appLE_map (Proj.toSpecCoeff 𝒜) eTop iV.op
    have hp : iV.le.trans eTop = (le_top : V ≤ ⊤) := proof_irrel _ _
    let c0 : Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv c
    have hmorApp := congrArg
      (fun φ : Γ(Spec (.of R), ⊤) ⟶ Γ(Proj 𝒜, V) => ConcreteCategory.hom φ c0) hmor
    rw [hp] at hmorApp
    rw [ConcreteCategory.comp_apply] at hmorApp
    rw [← happ] at hmorApp
    exact hmorApp
  have haRes : (Proj 𝒜).presheaf.map iV.op aGlob = aV := by
    rw [haGlob, haV]
    exact hcoeff a
  have hmRes : (Proj 𝒜).presheaf.map iV.op mGlob = mV := by
    rw [hmGlob, hmV]
    exact hcoeff m
  set frame : Γ(Proj.twistingSheaf 𝒜 1, V) :=
    Proj.twistingSheaf.chartGenerator 1 (y : A) y.property V hV with hframeDef
  have hyFrame : Proj.toTwistingSheaf 𝒜 (j := 1) rfl V y = frame := by
    rw [hframeDef]
    exact Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one (y : A) y.property V hV
  obtain ⟨r, hr⟩ := (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (y : A) y.property V hV).surjective
    (Proj.toTwistingSheaf 𝒜 (j := 1) rfl V x)
  have hcrossFrame : aV • (r • frame) = mV • frame := by
    rw [haRes, hmRes, hyFrame, ← hr, Proj.twistingSheaf.chartSectionsLinearEquiv_apply] at hcrossV
    exact hcrossV
  have hr_eq : r * aV = mV := by
    apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (y : A) y.property V hV).injective
    rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
      Proj.twistingSheaf.chartSectionsLinearEquiv_apply, mul_smul, ← smul_comm]
    exact hcrossFrame
  have hchartV : (α.app V frame : Γ(Proj 𝒜, V)) = aV := by
    rw [hframeDef]
    exact hframe
  rw [← hr, Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
  exact (Scheme.Modules.Hom.app_smul α r frame).trans
    ((congrArg (fun z : Γ(Proj 𝒜, V) => r * z) hchartV).trans hr_eq)

end HodgeAtoms

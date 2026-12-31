module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import TauCeti.AlgebraicTopology.Cohomology.Point

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

section

variable {ι W : Type} [Finite ι] [TopologicalSpace W] [MulAction (ι → ℂˣ) W]
  [ContinuousSMul (ι → ℂˣ) W]

/-- Compatibility of identity roof source pullbacks with stage inclusions. -/
@[blueprint "torus_borel_roof_source_pullback_inclusion"]
theorem torusBorelRoofSource_pullback_inclusion_apply (z : torusBorelCohomology ι W)
    {m m' : ℕ} (h : m ≤ m') :
    ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) W m).hom (z.val m) =
      ordinaryCohomologyPullback ℂ
        (torusBorelRoofInclusion (MonoidHom.id (ι → ℂˣ)) W h).hom
        (ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) W m').hom (z.val m')) := by
  rw [← torusBorelCohomology_pullback_inclusion z h,
    ← ordinaryCohomologyPullback_comp_stage, ← torusBorelRoofInclusion_source_sq,
    ordinaryCohomologyPullback_comp_stage]

/-- Two torus Borel classes whose identity roof source pullbacks agree at every stage are
equal. -/
@[blueprint "torus_borel_cohomology_eq_of_roof_source_id"]
theorem torusBorelCohomology_eq_of_roofSource_id (x y : torusBorelCohomology ι W)
    (h : ∀ m : ℕ, ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) W m).hom (x.val m) =
      ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) W m).hom (y.val m)) : x = y := by
  have hinj_of : ∀ (m d : ℕ), d ≤ 2 * m ->
      Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) W m) d).hom := by
    intro m d hm
    haveI : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) W m) d) :=
      (torusBorelRoofSource_isNConnected (MonoidHom.id (ι → ℂˣ)) continuous_id m).isIso_singularCohomologyMap
        ℂ ℂ (ModuleCat.of ℂ ℂ) (m := d) (by omega)
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  have hdeg : ∀ (m d : ℕ), (ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) W m).hom (x.val m)) d =
      (ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) W m).hom (y.val m)) d :=
    fun m d => congrArg (fun z => z d) (h m)
  apply Subtype.ext
  funext m
  ext d
  by_cases hd : d ≤ 2 * m
  · apply hinj_of m d hd
    rw [← Stack.ordinaryCohomologyPullback_apply, ← Stack.ordinaryCohomologyPullback_apply]
    exact hdeg m d
  · have hm' : d ≤ 2 * max m d := by omega
    have hmax : (x.val (max m d)) d = (y.val (max m d)) d := by
      apply hinj_of (max m d) d hm'
      rw [← Stack.ordinaryCohomologyPullback_apply,
        ← Stack.ordinaryCohomologyPullback_apply]
      exact hdeg (max m d) d
    have hcomp : ∀ z : torusBorelCohomology ι W, (z.val m) d =
        (ordinaryCohomologyPullback ℂ
          (torusBorelInclusion ι W (le_max_left m d)).hom
          (z.val (max m d))) d := by
      intro z
      rw [torusBorelCohomology_pullback_inclusion z (le_max_left m d)]
    rw [hcomp x, hcomp y, Stack.ordinaryCohomologyPullback_apply,
      Stack.ordinaryCohomologyPullback_apply, hmax]

end

section

variable {ι κ μ Y Z W : Type} [Finite ι] [Finite κ] [Finite μ]
  [TopologicalSpace Y] [aY : MulAction (ι → ℂˣ) Y] [cY : ContinuousSMul (ι → ℂˣ) Y]
  [TopologicalSpace Z] [aZ : MulAction (κ → ℂˣ) Z] [cZ : ContinuousSMul (κ → ℂˣ) Z]
  [TopologicalSpace W] [aW : MulAction (μ → ℂˣ) W] [cW : ContinuousSMul (μ → ℂˣ) W]

/-- Two successive pullbacks are the pullback along any pair equal to the composite pair. -/
@[blueprint "torus_borel_pullback_pullback"]
theorem torusBorelPullback_pullback (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ₁ : Continuous φ₁)
    (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ)) (hφ₂ : Continuous φ₂)
    (f₁ : C(Y, Z)) (hf₁ : ∀ (t : ι → ℂˣ) (y : Y), f₁ (t • y) = φ₁ t • f₁ y)
    (f₂ : C(Z, W)) (hf₂ : ∀ (t : κ → ℂˣ) (z : Z), f₂ (t • z) = φ₂ t • f₂ z)
    (θ : (ι → ℂˣ) →* (μ → ℂˣ)) (hθ : Continuous θ)
    (h : C(Y, W)) (hh : ∀ (t : ι → ℂˣ) (y : Y), h (t • y) = θ t • h y)
    (e₁ : ∀ t, φ₂ (φ₁ t) = θ t) (e₂ : ∀ y, f₂ (f₁ y) = h y) (z : torusBorelCohomology μ W) :
    torusBorelPullback φ₁ hφ₁ f₁ hf₁ (torusBorelPullback φ₂ hφ₂ f₂ hf₂ z) =
      torusBorelPullback θ hθ h hh z := by
  obtain rfl : φ₂.comp φ₁ = θ := MonoidHom.ext e₁
  obtain rfl : f₂.comp f₁ = h := ContinuousMap.ext e₂
  exact (DFunLike.congr_fun
    (torusBorelPullback_comp φ₁ hφ₁ φ₂ hφ₂ f₁ hf₁ f₂ hf₂ hh) z).symm

/-- On the iterated cover for the identity followed by `φ`, the stage value of a pullback along
`φ` is computed by the right map of iterated covers. -/
@[blueprint "torus_borel_roof_comp_mid_pullback_right"]
theorem torusBorelRoofCompMid_pullback_right (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ)
    (f : C(Y, Z)) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) (n : ℕ)
    (b : torusBorelCohomology κ Z) :
    letI := torusRoofAction (Y := Y) (φ.comp (MonoidHom.id (ι → ℂˣ))) n
    ordinaryCohomologyPullback ℂ (torusBorelRoofCompMid (Y := Y) (MonoidHom.id (ι → ℂˣ)) φ n).hom
        (ordinaryCohomologyPullback ℂ (torusBorelRoofSource (MonoidHom.id (ι → ℂˣ)) Y n).hom
          ((torusBorelPullback φ hφ f hf b).val n)) =
      ordinaryCohomologyPullback ℂ
        (torusBorelRoofCompRight (MonoidHom.id (ι → ℂˣ)) φ (ContinuousMap.id Y)
          (fun _ _ => rfl) n ≫ torusBorelRoofTarget φ f hf n).hom (b.val n) := by
  letI := torusRoofAction (Y := Y) (φ.comp (MonoidHom.id (ι → ℂˣ))) n
  have hs := torusBorelPullback_spec (φ.comp (MonoidHom.id (ι → ℂˣ)))
    (hφ.comp continuous_id) (f.comp (ContinuousMap.id Y)) hf b n
  rw [← ordinaryCohomologyPullback_comp_stage, ← torusBorelRoofComp_sq₁,
    ordinaryCohomologyPullback_comp_stage,
    ← torusBorelRoofComp_sq₃ (MonoidHom.id (ι → ℂˣ)) φ (ContinuousMap.id Y) (fun _ _ => rfl)
      f hf hf n, ordinaryCohomologyPullback_comp_stage]
  exact congrArg _ hs

/-- On an iterated cover, the stage value of a pullback along the first pair is computed by the
target map of the first cover. -/
@[blueprint "torus_borel_roof_comp_mid_pullback_mid"]
theorem torusBorelRoofCompMid_pullback_mid (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ)
    (ψ : (κ → ℂˣ) →* (μ → ℂˣ))
    (f : C(Y, Z)) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y) (n : ℕ)
    (b : torusBorelCohomology κ Z) :
    letI := torusRoofAction (Y := Y) (ψ.comp φ) n
    ordinaryCohomologyPullback ℂ (torusBorelRoofCompMid (Y := Y) φ ψ n).hom
        (ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ Y n).hom
          ((torusBorelPullback φ hφ f hf b).val n)) =
      ordinaryCohomologyPullback ℂ
        (torusBorelRoofCompMid (Y := Y) φ ψ n ≫ torusBorelRoofTarget φ f hf n).hom (b.val n) := by
  letI := torusRoofAction (Y := Y) (ψ.comp φ) n
  rw [torusBorelPullback_spec, ordinaryCohomologyPullback_comp_stage]

end

end HodgeAtoms

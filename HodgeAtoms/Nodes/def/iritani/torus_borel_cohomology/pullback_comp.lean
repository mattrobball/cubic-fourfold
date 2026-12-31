module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import Mathlib.Topology.UnitInterval

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

variable {ι κ μ Y Z W : Type} [Finite ι] [Finite κ] [Finite μ]
  [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
  [TopologicalSpace Z] [MulAction (κ → ℂˣ) Z] [ContinuousSMul (κ → ℂˣ) Z]
  [TopologicalSpace W] [MulAction (μ → ℂˣ) W] [ContinuousSMul (μ → ℂˣ) W]

/-- Pullback along the identity is the identity. -/
@[blueprint "torus_borel_pullback_id"]
theorem torusBorelPullback_id :
    torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id (ContinuousMap.id Y)
        (fun _ _ => rfl) = AlgHom.id ℂ (torusBorelCohomology ι Y) := by
  symm
  apply torusBorelPullback_eq_of_spec
  intro x n
  exact torusBorelRoof_id_pullback_eq x n

/-- Pullbacks compose. -/
@[blueprint "torus_borel_pullback_comp"]
theorem torusBorelPullback_comp (φ₁ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ₁ : Continuous φ₁)
    (φ₂ : (κ → ℂˣ) →* (μ → ℂˣ)) (hφ₂ : Continuous φ₂)
    (f₁ : C(Y, Z)) (hf₁ : ∀ (t : ι → ℂˣ) (y : Y), f₁ (t • y) = φ₁ t • f₁ y)
    (f₂ : C(Z, W)) (hf₂ : ∀ (t : κ → ℂˣ) (z : Z), f₂ (t • z) = φ₂ t • f₂ z)
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f₂ (f₁ (t • y)) = (φ₂.comp φ₁) t • f₂ (f₁ y)) :
    torusBorelPullback (φ₂.comp φ₁) (hφ₂.comp hφ₁) (f₂.comp f₁) hf =
      (torusBorelPullback φ₁ hφ₁ f₁ hf₁).comp (torusBorelPullback φ₂ hφ₂ f₂ hf₂) := by
  symm
  apply torusBorelPullback_eq_of_spec
  intro x n
  simp only [AlgHom.comp_apply]
  obtain ⟨hFx, NF, hNF⟩ := (mem_torusBorelCohomology_iff _).1
    (torusBorelPullback φ₁ hφ₁ f₁ hf₁ (torusBorelPullback φ₂ hφ₂ f₂ hf₂ x)).2
  obtain ⟨hx, N, hN⟩ := (mem_torusBorelCohomology_iff _).1 x.2
  have key : ∀ m : ℕ, max NF N ≤ 2 * m →
      ordinaryCohomologyPullback ℂ (torusBorelRoofSource (φ₂.comp φ₁) Y m).hom
          ((torusBorelPullback φ₁ hφ₁ f₁ hf₁ (torusBorelPullback φ₂ hφ₂ f₂ hf₂ x)).val m) =
        ordinaryCohomologyPullback ℂ (torusBorelRoofTarget (φ₂.comp φ₁) (f₂.comp f₁) hf m).hom
          (x.val m) := by
    intro m hm
    letI := torusRoofAction (Y := Y) (φ₂.comp φ₁) m
    apply ordinaryCohomologyPullback_inj_of_isNConnected
      (g := (torusBorelRoofCompLeft (Y := Y) φ₁ φ₂ m).hom) m
      (torusBorelRoofCompLeft_isNConnected φ₁ hφ₁ φ₂ hφ₂ m)
    · intro k hk
      exact ordinaryCohomologyPullback_bound_stage _ _ NF (hNF m) k (by omega)
    · intro k hk
      exact ordinaryCohomologyPullback_bound_stage _ _ N (hN m) k (by omega)
    calc ordinaryCohomologyPullback ℂ (torusBorelRoofCompLeft (Y := Y) φ₁ φ₂ m).hom
            (ordinaryCohomologyPullback ℂ (torusBorelRoofSource (φ₂.comp φ₁) Y m).hom
              ((torusBorelPullback φ₁ hφ₁ f₁ hf₁ (torusBorelPullback φ₂ hφ₂ f₂ hf₂ x)).val m))
        = ordinaryCohomologyPullback ℂ (torusBorelRoofCompMid (Y := Y) φ₁ φ₂ m).hom
            (ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ₁ Y m).hom
              ((torusBorelPullback φ₁ hφ₁ f₁ hf₁ (torusBorelPullback φ₂ hφ₂ f₂ hf₂ x)).val m)) := by
          rw [← ordinaryCohomologyPullback_comp_stage, torusBorelRoofComp_sq₁ φ₁ φ₂ m,
            ordinaryCohomologyPullback_comp_stage]
      _ = ordinaryCohomologyPullback ℂ (torusBorelRoofCompMid (Y := Y) φ₁ φ₂ m).hom
            (ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ₁ f₁ hf₁ m).hom
              ((torusBorelPullback φ₂ hφ₂ f₂ hf₂ x).val m)) := by
          rw [torusBorelPullback_spec]
      _ = ordinaryCohomologyPullback ℂ (torusBorelRoofCompRight (Y := Y) φ₁ φ₂ f₁ hf₁ m).hom
            (ordinaryCohomologyPullback ℂ (torusBorelRoofSource φ₂ Z m).hom
              ((torusBorelPullback φ₂ hφ₂ f₂ hf₂ x).val m)) := by
          rw [← ordinaryCohomologyPullback_comp_stage,
            torusBorelRoofComp_sq₂ φ₁ φ₂ f₁ hf₁ m, ordinaryCohomologyPullback_comp_stage]
      _ = ordinaryCohomologyPullback ℂ (torusBorelRoofCompRight (Y := Y) φ₁ φ₂ f₁ hf₁ m).hom
            (ordinaryCohomologyPullback ℂ (torusBorelRoofTarget φ₂ f₂ hf₂ m).hom (x.val m)) := by
          rw [torusBorelPullback_spec]
      _ = ordinaryCohomologyPullback ℂ (torusBorelRoofCompLeft (Y := Y) φ₁ φ₂ m).hom
            (ordinaryCohomologyPullback ℂ
              (torusBorelRoofTarget (φ₂.comp φ₁) (f₂.comp f₁) hf m).hom (x.val m)) := by
          rw [← ordinaryCohomologyPullback_comp_stage,
            ← torusBorelRoofComp_sq₃ φ₁ φ₂ f₁ hf₁ f₂ hf₂ hf m,
            ordinaryCohomologyPullback_comp_stage]
  obtain ⟨m, hm1, hm2⟩ : ∃ m, n ≤ m ∧ max NF N ≤ 2 * m :=
    ⟨max n (max NF N), le_max_left _ _,
      by have h1 : max NF N ≤ max n (max NF N) := le_max_right _ _; omega⟩
  have hkm := key m hm2
  have e1 : ordinaryCohomologyPullback ℂ (torusBorelRoofSource (φ₂.comp φ₁) Y n).hom
        ((torusBorelPullback φ₁ hφ₁ f₁ hf₁ (torusBorelPullback φ₂ hφ₂ f₂ hf₂ x)).val n) =
      ordinaryCohomologyPullback ℂ
        (torusBorelRoofInclusion (φ₂.comp φ₁) Y hm1).hom
        (ordinaryCohomologyPullback ℂ (torusBorelRoofSource (φ₂.comp φ₁) Y m).hom
          ((torusBorelPullback φ₁ hφ₁ f₁ hf₁ (torusBorelPullback φ₂ hφ₂ f₂ hf₂ x)).val m)) := by
    rw [← hFx n m hm1, ← ordinaryCohomologyPullback_comp_stage,
      ← torusBorelRoofInclusion_source_sq (φ₂.comp φ₁) Y hm1,
      ordinaryCohomologyPullback_comp_stage]
  have e2 : ordinaryCohomologyPullback ℂ (torusBorelRoofTarget (φ₂.comp φ₁) (f₂.comp f₁) hf n).hom
        (x.val n) =
      ordinaryCohomologyPullback ℂ
        (torusBorelRoofInclusion (φ₂.comp φ₁) Y hm1).hom
        (ordinaryCohomologyPullback ℂ (torusBorelRoofTarget (φ₂.comp φ₁) (f₂.comp f₁) hf m).hom
          (x.val m)) := by
    rw [← hx n m hm1, ← ordinaryCohomologyPullback_comp_stage,
      ← torusBorelRoofInclusion_target_sq (φ₂.comp φ₁) Y (f₂.comp f₁) hf hm1,
      ordinaryCohomologyPullback_comp_stage]
  rw [e1, e2, hkm]

/-- Equivariantly homotopic maps induce equal pullbacks. -/
@[blueprint "torus_borel_pullback_homotopy"]
theorem torusBorelPullback_homotopy (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ)
    (f g : C(Y, Z))
    (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y)
    (hg : ∀ (t : ι → ℂˣ) (y : Y), g (t • y) = φ t • g y)
    (H : C(unitInterval × Y, Z))
    (hH : ∀ (s : unitInterval) (t : ι → ℂˣ) (y : Y), H (s, t • y) = φ t • H (s, y))
    (h0 : ∀ y, H (⟨0, by simp [unitInterval]⟩, y) = f y)
    (h1 : ∀ y, H (⟨1, by simp [unitInterval]⟩, y) = g y) :
    torusBorelPullback φ hφ f hf = torusBorelPullback φ hφ g hg := by
  symm
  apply torusBorelPullback_eq_of_spec
  intro x n
  rw [torusBorelPullback_spec]
  ext k
  rw [Stack.ordinaryCohomologyPullback_apply, Stack.ordinaryCohomologyPullback_apply]
  exact congrArg (fun F => F.hom (x.val n k))
    (TopCat.Homotopy.congr_singularCohomologyMap
      (torusBorelRoofTarget_homotopy φ f g hf hg H hH h0 h1 n)
      (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) k).symm

/-- Pullback of a character class is the character class of the composed character. -/
@[blueprint "torus_borel_pullback_character_class"]
theorem torusBorelPullback_characterClass (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ)
    (f : C(Y, Z)) (hf : ∀ (t : ι → ℂˣ) (y : Y), f (t • y) = φ t • f y)
    (χ : (κ → ℂˣ) →* ℂˣ) (hχ : Continuous χ) :
    torusBorelPullback φ hφ f hf (torusBorelCharacterClass κ Z χ hχ) =
      torusBorelCharacterClass ι Y (χ.comp φ) (hχ.comp hφ) := by
  rw [torusBorelCharacterClass_eq, torusBorelCharacterClass_eq]
  erw [borelToTorusPullback_eq, borelToTorusPullback_eq]
  simp only [AlgHom.comp_apply]
  have hpi : (MonoidHom.pi fun _ : Unit => χ).comp φ = MonoidHom.pi fun _ : Unit => χ.comp φ := by
    ext t i
    rfl
  have hconst : (ContinuousMap.const Z (PUnit.unit : PUnit.{1})).comp f =
      ContinuousMap.const Y (PUnit.unit : PUnit.{1}) :=
    ContinuousMap.ext fun _ => rfl
  letI := unitTorusAction PUnit.{1}
  letI : ContinuousSMul (Unit → ℂˣ) PUnit.{1} :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  have hcomp := torusBorelPullback_comp φ hφ (MonoidHom.pi fun _ : Unit => χ)
    (continuous_pi fun _ => hχ) f hf (ContinuousMap.const Z PUnit.unit) (fun _ _ => rfl)
    (fun t y => rfl)
  have hpoint : ∀ y : torusBorelCohomology Unit PUnit.{1},
      torusBorelPullback φ hφ f hf
          (torusBorelPullback (MonoidHom.pi fun _ : Unit => χ) (continuous_pi fun _ => hχ)
            (ContinuousMap.const Z PUnit.unit) (fun _ _ => rfl) y) =
        torusBorelPullback ((MonoidHom.pi fun _ : Unit => χ).comp φ)
          ((continuous_pi fun _ => hχ).comp hφ)
          ((ContinuousMap.const Z PUnit.unit).comp f) (fun t y => rfl) y := by
    intro y
    rw [← AlgHom.comp_apply, ← hcomp]
  erw [hpoint]
  congr 1

end HodgeAtoms

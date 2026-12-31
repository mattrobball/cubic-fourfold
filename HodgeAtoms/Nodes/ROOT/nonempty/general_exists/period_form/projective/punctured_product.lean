module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.opens_section

public section

open TauCeti TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A map into an open subset of a normed space is of class `C^n` if it is so as a map to the normed
space. -/
theorem contMDiff_opens_of_val {V EN HN N : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : WithTop ℕ∞}
    {U : Opens V} {g : N → U} (hg : ContMDiff J 𝓘(ℝ, V) n (fun q => (g q : V))) :
    ContMDiff J 𝓘(ℝ, V) n g :=
  (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, V) : U → Type _)).comp
    (contMDiff_tangentBundle_opens_mk hg (contMDiff_const (c := (0 : V))))

/-- **Forms on the product with a punctured space.** A family of alternating forms on `A × E` that
is smooth at every point `(a, x)` with `x ≠ 0` is a smooth differential form on the manifold
`A × (E \ 0)`. -/
@[blueprint "nl_form_on_punctured_product"]
theorem exists_smoothForm_prod_punctured {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (θ : A × E → (A × E) [⋀^Fin k]→L[ℝ] ℂ)
    (hθ : ∀ q : A × E, q.2 ≠ 0 → ContDiffAt ℝ ∞ θ q) :
    ∃ Θ : SmoothForm (𝓘(ℝ, A).prod 𝓘(ℝ, E)) (A × puncturedSpace E) ℂ k,
      ∀ (a : A) (x : puncturedSpace E) (w : Fin k → A × E),
        Θ.val (a, x) w = θ (a, (x : E)) w := by
  let S : Opens (A × E) := ⟨{q | q.2 ≠ 0}, isOpen_ne.preimage continuous_snd⟩
  let η : SmoothForm 𝓘(ℝ, A × E) S ℂ k := ⟨fun q => θ q, IsSmoothForm.mem_smoothBundleForms
    ((isSmoothForm_opens_iff (U := S) (ω₀ := θ) fun _ => rfl).mpr
      fun q hq => (hθ q hq).contDiffWithinAt)⟩
  let τ : A × puncturedSpace E → S := fun q => ⟨(q.1, (q.2 : E)), mem_puncturedSpace.1 q.2.2⟩
  have hval (q : A × puncturedSpace E) :
      HasMFDerivAt (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
        (fun q : A × puncturedSpace E => (q.2 : E)) q
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : puncturedSpace E → E) q.2).comp
          (ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, A) q.1) (TangentSpace 𝓘(ℝ, E) q.2))) :=
    HasMFDerivAt.comp q (mdifferentiableAt_subtypeVal (x := q.2)).hasMFDerivAt
      (hasMFDerivAt_snd q)
  have hτ : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, A × E) ∞ τ :=
    contMDiff_opens_of_val (contMDiff_fst.prodMk_space (contMDiff_subtypeVal.comp contMDiff_snd))
  refine ⟨SmoothForm.mpullback τ hτ η, fun a x w => ?_⟩
  have hd (e : A × E) :
      mfderiv (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, A × E) τ (a, x) e = e := by
    refine (TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, A × E))
      (J := 𝓘(ℝ, A).prod 𝓘(ℝ, E)) (f := τ) (x := (a, x)) e).symm.trans ?_
    have hd' : MDifferentiableAt (𝓘(ℝ, A).prod 𝓘(ℝ, E)) 𝓘(ℝ, A × E)
        ((Subtype.val : S → A × E) ∘ τ) (a, x) :=
      ((contMDiff_subtypeVal.comp hτ) (a, x)).mdifferentiableAt (by simp)
    have h1 := hasMFDerivAt_unique (f := (Prod.fst : A × puncturedSpace E → A))
      ((ContinuousLinearMap.fst ℝ A E).hasMFDerivAt.comp (a, x) hd'.hasMFDerivAt)
      (hasMFDerivAt_fst (I := 𝓘(ℝ, A)) (I' := 𝓘(ℝ, E)) (a, x))
    have h2 := hasMFDerivAt_unique (f := fun q : A × puncturedSpace E => (q.2 : E))
      ((ContinuousLinearMap.snd ℝ A E).hasMFDerivAt.comp (a, x) hd'.hasMFDerivAt) (hval (a, x))
    refine Prod.ext (congrArg (fun L : (A × E) →L[ℝ] A => L e) h1) ?_
    exact (congrArg (fun L : (A × E) →L[ℝ] E => L e) h2).trans
      (TauCeti.Manifold.mfderiv_subtype_val_apply _ _)
  rw [SmoothForm.coe_mpullback]
  exact (mpullback_apply τ η.val (a, x) w).trans
    (congrArg (θ (a, (x : E))) (funext fun j => hd (w j)))

end HodgeAtoms

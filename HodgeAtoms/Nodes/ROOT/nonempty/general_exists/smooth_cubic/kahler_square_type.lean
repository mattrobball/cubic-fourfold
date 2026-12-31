module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition

public section

open AlgebraicGeometry CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A real two-form on a complex vector space that is unchanged when both arguments are multiplied
by `i` has type `(1,1)` when taken with complex values. -/
theorem isOfType_one_one_ofReal_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : ∀ v w : E, β ![Complex.I • v, Complex.I • w] = β ![v, w]) :
    (Complex.ofRealCLM.compContinuousAlternatingMap β).IsOfType
      (Complex.I • ContinuousLinearMap.id ℝ E) 1 1 := by
  have hneg (a b : E) : β ![-a, b] = -β ![a, b] := by
    have h := β.toAlternatingMap.map_update_neg ![a, b] 0 a
    have e1 : Function.update ![a, b] 0 (-a) = ![-a, b] := by
      ext i; fin_cases i <;> rfl
    have e2 : Function.update ![a, b] 0 a = ![a, b] := by
      ext i; fin_cases i <;> rfl
    rw [e1, e2] at h
    exact h
  have hsum (a b : E) : β ![Complex.I • a, b] + β ![a, Complex.I • b] = 0 := by
    have h := hβ (Complex.I • a) b
    have hII : Complex.I • Complex.I • a = -a := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hII, hneg] at h
    rw [← h, neg_add_cancel]
  refine ContinuousAlternatingMap.isOfType_iff.2 ⟨rfl, ?_⟩
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i; fin_cases i <;> rfl
  rw [hv, ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_two]
  have hz : (((1 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) * Complex.I = 0 := by simp
  rw [hz]
  refine Eq.trans ?_ (zero_smul ℂ
    ((Complex.ofRealCLM.compContinuousAlternatingMap β) ![v 0, v 1])).symm
  show ((β ![Complex.I • v 0, v 1] : ℝ) : ℂ) + ((β ![v 0, Complex.I • v 1] : ℝ) : ℂ) = 0
  rw [← Complex.ofReal_add, hsum, Complex.ofReal_zero]

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The restricted Fubini-Study form, taken with complex values, has type `(1,1)`. -/
theorem isOfType_ofReal_closedKahlerForm :
    (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) F.closedKahlerForm :
      SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 2).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) 1 1 := by
  refine SmoothForm.isOfType_iff_forall.2 ⟨rfl, fun x => ?_⟩
  rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold,
    TauCeti.closedForms.coe_ofReal, F.coe_closedKahlerForm]
  have hval : (SmoothForm.mapCoeff Complex.ofRealCLM F.kahlerForm).val x =
      Complex.ofRealCLM.compContinuousAlternatingMap (F.kahlerForm.val x) := by
    ext v
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    rfl
  rw [hval]
  refine isOfType_one_one_ofReal_of_invariant (E := Fin 4 → ℂ) (F.kahlerForm.val x) fun v w => ?_
  have h := F.isKahler_kahlerForm.compatible.invariant.apply x v w
  rw [SmoothBundleForm.eval₂_apply] at h
  have hJ (a : Fin 4 → ℂ) :
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) x a =
        Complex.I • a :=
    congrArg (fun T : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) => T a)
      (SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold
        (E := Fin 4 → ℂ) (M := F.Points) x)
  exact (congrArg₂ (fun a b : Fin 4 → ℂ => F.kahlerForm.val x ![a, b]) (hJ v) (hJ w)).symm.trans
    (h.trans (SmoothBundleForm.eval₂_apply F.kahlerForm x v w))

/-- The class of the square of the restricted Fubini-Study form has type `(2,2)`. -/
@[blueprint "nl_kahler_square_type"]
theorem complexClass_kahlerSquare_mem :
    F.complexClass F.kahlerSquare ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 2 2 := by
  have htype : (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) F.kahlerSquare :
      SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) 2 2 := by
    have h := SmoothForm.IsOfType.wedgeWith (μ := ContinuousLinearMap.mul ℝ ℂ)
      (fun c a b => by simp [mul_assoc]) (fun c a b => by simp [mul_left_comm])
      F.isOfType_ofReal_closedKahlerForm F.isOfType_ofReal_closedKahlerForm
    have he : (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) F.kahlerSquare :
        SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4) =
        SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) F.closedKahlerForm :
            SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 2)
          (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) F.closedKahlerForm :
            SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 2) := by
      rw [TauCeti.closedForms.coe_ofReal, TauCeti.closedForms.coe_ofReal, F.kahlerSquare_def,
        F.coe_closedWedge, SmoothForm.wedge_def]
      exact SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℂ) Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
        (fun x y => Complex.ofReal_mul x y)
        (F.closedKahlerForm : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℝ 2)
        (F.closedKahlerForm : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℝ 2)
    rw [he]
    exact h
  have hc : F.complexClass F.kahlerSquare = complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) F.Points 4
      (complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) 4
        (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) F.kahlerSquare)) := by
    rw [F.complexClass_def, deRhamClass_fst_eq_deRhamClassMap, deRhamClassMap_eq]
    rfl
  rw [hc, deRhamClass_snd_eq_map_hodgePiece]
  exact Submodule.mem_map_of_mem
    ((complexDeRhamCohomology.mem_hodgePiece_iff _ (by norm_num) _).2 ⟨_, htype, rfl⟩)

end SmoothCubicEquation

end HodgeAtoms

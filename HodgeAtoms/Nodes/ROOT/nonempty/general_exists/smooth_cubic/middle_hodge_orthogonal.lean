module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.type_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_square_type
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition

public section

open AlgebraicGeometry CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- A real form obtained by a real linear map from a closed complex four-form of type `(3,1)` has
zero integral against the square of the restricted Fubini-Study form. -/
theorem pairing_kahlerSquare_eq_zero_of_isOfType
    (W : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4) (hWc : mextDeriv W.val = 0)
    (hW : W.IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) 3 1)
    (L : ℂ →L[ℝ] ℝ) (w : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4)
    (hw : w.1 = SmoothForm.mapCoeff L W) : F.pairing w F.kahlerSquare = 0 := by
  refine F.pairing_eq_zero_of_type W hWc (fun x => ?_) L w F.kahlerSquare hw
    F.complexClass_kahlerSquare_mem
  intro φ
  have hx := hW.apply x
  rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hx
  have hD : (Complex.I • ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).alternatingDerivation φ =
      (2 * Complex.I) • φ := by
    refine (ContinuousAlternatingMap.isOfType_iff.1 hx).2.trans ?_
    congr 1
    norm_num
  rw [hD, map_smul, hD, smul_smul, smul_smul]
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-8 * φ v) * Complex.I_sq

/-- For every bilinear form on middle cohomology whose values on the classes of closed real forms
are the integrals of their wedge products, the classes of Hodge types `(3,1)` and `(1,3)` are
orthogonal to the class of the square of the restricted Fubini-Study form. -/
@[blueprint "nl_middle_hodge_orthogonal"]
theorem apply_complexClass_kahlerSquare_eq_zero
    (q : LinearMap.BilinForm ℂ
      ((TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4))
    (hq : ∀ b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4,
      q (F.complexClass b) (F.complexClass b') = (F.pairing b b' : ℂ))
    (k : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4)
    (hk : k ∈ ((deRhamClass (E := Fin 4 → ℂ) F.Points).2 3 1 ⊔
      (deRhamClass (E := Fin 4 → ℂ) F.Points).2 1 3 :
        Submodule ℂ ((TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) 4))) :
    q k (F.complexClass F.kahlerSquare) = 0 := by
  have hc (β : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
      F.complexClass β = complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) F.Points 4
        (complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) 4
          (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) β)) := by
    rw [F.complexClass_def, deRhamClass_fst_eq_deRhamClassMap, deRhamClassMap_eq]
    rfl
  have key (φ : complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4)
      (h1 : F.pairing (complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) φ) F.kahlerSquare = 0)
      (h2 : F.pairing (complexClosedForms.im 𝓘(ℝ, Fin 4 → ℂ) φ) F.kahlerSquare = 0) :
      q (complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) F.Points 4
        (complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) 4 φ))
        (F.complexClass F.kahlerSquare) = 0 := by
    have hφ : complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) F.Points 4
          (complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) 4 φ) =
        F.complexClass (complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) φ) +
          Complex.I • F.complexClass (complexClosedForms.im 𝓘(ℝ, Fin 4 → ℂ) φ) := by
      rw [hc, hc, ← map_smul, ← map_smul, ← map_add, ← map_add,
        complexClosedForms.ofReal_re_add_I_smul_ofReal_im]
    rw [hφ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hq, hq, h1, h2]
    simp
  have hclosed (φ : complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
      mextDeriv (φ : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4).val = 0 := by
    have h := φ.2
    rw [mem_complexClosedForms] at h
    simpa using congrArg Subtype.val h
  have h31 : (deRhamClass (E := Fin 4 → ℂ) F.Points).2 3 1 ≤
      LinearMap.ker (q.flip (F.complexClass F.kahlerSquare)) := by
    rw [deRhamClass_snd_eq_map_hodgePiece]
    rintro _ ⟨c, hcm, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ :=
      (complexDeRhamCohomology.mem_hodgePiece_iff _ (by norm_num) c).1 hcm
    refine key φ ?_ ?_
    · exact F.pairing_kahlerSquare_eq_zero_of_isOfType _ (hclosed φ) hφ Complex.reCLM _
        (complexClosedForms.coe_re _ φ)
    · exact F.pairing_kahlerSquare_eq_zero_of_isOfType _ (hclosed φ) hφ Complex.imCLM _
        (complexClosedForms.coe_im _ φ)
  have h13 : (deRhamClass (E := Fin 4 → ℂ) F.Points).2 1 3 ≤
      LinearMap.ker (q.flip (F.complexClass F.kahlerSquare)) := by
    rw [deRhamClass_snd_eq_map_hodgePiece]
    rintro _ ⟨c, hcm, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ :=
      (complexDeRhamCohomology.mem_hodgePiece_iff _ (by norm_num) c).1 hcm
    let W : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4 :=
      SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ.1
    have hW : W.IsOfType
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) 3 1 :=
      SmoothForm.IsOfType.mapCoeff_of_map_smul_conj (fun c v => by simp) hφ
    have hWc : mextDeriv W.val = 0 := by
      have hs : IsSmoothForm 𝓘(ℝ, Fin 4 → ℂ) 1
          (φ : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4).val :=
        (SmoothForm.isSmoothForm _).of_le (by simp)
      rw [SmoothForm.coe_mapCoeff, mextDeriv_mapCoeff _ hs, hclosed φ, RoughForm.mapCoeff_zero]
    refine key φ ?_ ?_
    · refine F.pairing_kahlerSquare_eq_zero_of_isOfType W hWc hW Complex.reCLM _ ?_
      rw [complexClosedForms.coe_re]
      refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
      simp [W, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    · refine F.pairing_kahlerSquare_eq_zero_of_isOfType W hWc hW (-Complex.imCLM) _ ?_
      rw [complexClosedForms.coe_im]
      refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
      simp [W, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  exact LinearMap.mem_ker.1 (sup_le h31 h13 hk)

end HodgeAtoms.SmoothCubicEquation

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.middle_nondegenerate
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective
import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

public section

open AlgebraicGeometry CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- Every class in the middle cohomology of a smooth cubic fourfold with complex coefficients is the
class of a closed real form plus `i` times the class of another one. -/
theorem exists_complexClass_add
    (z : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4) :
    ∃ b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4,
      z = F.complexClass b + Complex.I • F.complexClass b' := by
  obtain ⟨φ, hφ⟩ := (integrationComparison_bijective (E := Fin 4 → ℂ) F.Points).2.2 4 z
  have hc (β : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
      F.complexClass β = complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) F.Points 4
        (complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) 4
          (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) β)) := by
    rw [F.complexClass_def, deRhamClass_fst_eq_deRhamClassMap, deRhamClassMap_eq]
    rfl
  refine ⟨complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) φ, complexClosedForms.im 𝓘(ℝ, Fin 4 → ℂ) φ, ?_⟩
  rw [hc, hc, ← map_smul, ← map_smul, ← map_add, ← map_add,
    complexClosedForms.ofReal_re_add_I_smul_ofReal_im]
  exact hφ.symm

/-- The pairing of closed real four-forms is symmetric. -/
theorem pairing_comm (b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    F.pairing b b' = F.pairing b' b := by
  rw [F.pairing_def, F.pairing_def, TauCeti.SmoothForm.wedge_comm_of_even (by decide : Even 4)]

/-- The middle cohomology of a smooth cubic fourfold with complex coefficients carries a
nondegenerate symmetric bilinear form whose values on the classes of closed real forms are the
integrals of their wedge products. -/
@[blueprint "nl_complex_pairing"]
theorem exists_complexPairing :
    ∃ q : LinearMap.BilinForm ℂ
        ((TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4),
      q.Nondegenerate ∧ q.IsSymm ∧
        ∀ b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4,
          q (F.complexClass b) (F.complexClass b') = (F.pairing b b' : ℂ) := by
  let fc := integralToComplexHomology F.Points 8 (Classical.choose (ExistsUnique.exists
    (integral_complex_fundamental_class 4 F.hypersurface)))
  let ev : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 8
      →ₗ[ℂ] ℂ :=
    { toFun := fun w => ((TopCat.of F.Points).singularKronecker ℂ 8 w).hom fc
      map_add' := fun x y => by
        rw [map_add]
        rfl
      map_smul' := fun c x => by
        rw [map_smul]
        rfl }
  let q := ((TopCat.of F.Points).singularCup ℂ
    (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
    (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl).compr₂ ev
  have hval (b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
      q (F.complexClass b) (F.complexClass b') = (F.pairing b b' : ℂ) := by
    have hspec := Classical.choose_spec (ExistsUnique.exists
      (intersectionPairingExists F.form F.ne_zero F.mem_homogeneous F.smooth))
    have h1 := (hspec.2 (F.realClass 4 b) (F.realClass 4 b')).trans (hspec.1 _ _)
    rw [F.intersectionPairing_realClass] at h1
    have hc (β : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :=
      ((coefficientMap_apply (algebraMap ℝ ℂ) (TopCat.of F.Points) 4 (F.realClass 4 β)).symm.trans
        (F.coefficientMap_realClass 4 β)).trans (F.complexClass_def β).symm
    exact (congrArg₂ (fun x y => q x y) (hc b) (hc b')).symm.trans h1.symm
  have hsymm (x y) : q x y = q y x := by
    obtain ⟨a, a', rfl⟩ := F.exists_complexClass_add x
    obtain ⟨b, b', rfl⟩ := F.exists_complexClass_add y
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hval, smul_eq_mul]
    rw [F.pairing_comm a b, F.pairing_comm a b', F.pairing_comm a' b, F.pairing_comm a' b']
    ring
  have hleft : ∀ x, (∀ y, q x y = 0) → x = 0 := fun x hx => F.eq_zero_of_cup_fundamentalClass x hx
  exact ⟨q, ⟨hleft, fun y hy => hleft y fun x => (hsymm y x).trans (hy x)⟩, ⟨hsymm⟩, hval⟩

end HodgeAtoms.SmoothCubicEquation

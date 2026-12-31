module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.polarized_degree
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Characterization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».concept.polarized_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- The numerical degree of a Cartier polarization on a surface is the curve degree of its
restriction to an integral member of the polarization. -/
@[blueprint "polarized_surface_degree_from_cartier_section"]
theorem polarizedSurfaceDegreeFromCartierSection
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsProjective (X ↘ Spec (.of ℂ))]
    [IsGrothendieckProjective (X ↘ Spec (.of ℂ))] (hd : topologicalKrullDim X = 2)
    (L : InvertibleSheaf X) (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)
    [AlgebraicGeometry.IsIntegral I.subscheme] (hC : topologicalKrullDim I.subscheme = 1)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) :
    IsPolarizedDegree ℂ X L 2
      (LineBundleClass.eulerDegree ℂ (LineBundleClass.pullback I.subschemeι (LineBundleClass.mk L))) := by
  letI : AlgebraicGeometry.IsNoetherian X :=
    @AlgebraicGeometry.isNoetherian_of_isProjective (Over.mk (X ↘ Spec (.of ℂ)))
      (inferInstanceAs (IsProjective (X ↘ Spec (.of ℂ))))
  letI : IsProper (I.subscheme ↘ Spec (.of ℂ)) := by
    rw [I.over_eq_subschemeι_comp]
    infer_instance
  letI : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of ℂ)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hC.le)
  have hcoh (M : InvertibleSheaf X) : SheafOfModules.IsCoherent M.obj :=
    qc_finite_type_is_coherent_module M.obj
  have hfin (M : InvertibleSheaf X) (j : ℕ) : FiniteDimensional ℂ (Cohomology M.obj j) :=
    Scheme.Modules.finite_cohomology_of_isProper ℂ M.obj j
  have hvan (M : InvertibleSheaf X) (j : ℕ) (hj : 3 ≤ j) : Subsingleton (Cohomology M.obj j) :=
    projective_scheme_coherent_cohomology_vanishes_above_dimension (X ↘ Spec (.of ℂ)) 2
      le_rfl hd M.obj (hcoh M) j (by omega)
  let a := LineBundleClass.mk L
  let c := LineBundleClass.pullback I.subschemeι a
  let b := LineBundleClass.eulerCharBelow ℂ (1 : LineBundleClass I.subscheme) 2
  apply isPolarizedDegree_of_affine_euler_difference ℂ X L 3 b
    (LineBundleClass.eulerDegree ℂ c) (hcoh (InvertibleSheaf.trivial X))
    (fun m j => hfin (TauCeti.tensorPow L m) j) (fun m j hj => hvan (TauCeti.tensorPow L m) j hj)
  intro m
  let M := TauCeti.tensorPow L (m + 1)
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  let e := InvertibleSheaf.tensorProductObjIso M hI.toInvertibleSheaf ≪≫
    whiskerLeftIso M.obj (eqToIso hI.toInvertibleSheaf_obj)
  have hzero := Scheme.Modules.subsingleton_cohomology_trivial_of_topologicalKrullDim_le_one
    ℂ hC.le 2 le_rfl
  have hzeroM := InvertibleSheaf.subsingleton_cohomology_of_isIntegral ℂ
    ((InvertibleSheaf.pullback I.subschemeι).obj M) le_rfl hzero
  have h := I.eulerCharBelow_sub_tensor_sheaf ℂ E 2
    (fun j _ _ => (Scheme.Modules.finiteDimensional_cohomology_congr ℂ e j).mp
      (hfin (M.tensorProduct hI.toInvertibleSheaf) j))
    (fun j _ => hfin M j)
    (by simpa only [E, InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] using hzeroM)
  have hclass : LineBundleClass.mk (M.tensorProduct hI.toInvertibleSheaf) =
      LineBundleClass.mk (TauCeti.tensorPow L m) := by
    rw [LineBundleClass.mk_tensorProduct, hL]
    refine (congrArg (· * (LineBundleClass.mk L)⁻¹)
      (LineBundleClass.mk_tensorPow L (m + 1))).trans ?_
    rw [pow_succ, mul_inv_cancel_right, LineBundleClass.mk_tensorPow]
  have hleft : Scheme.Modules.eulerCharBelow ℂ X (E.obj ⊗ I.sheaf) 3 =
      Scheme.Modules.eulerCharBelow ℂ X (TauCeti.tensorPow L m).obj 3 :=
    (Scheme.Modules.eulerCharBelow_congr ℂ e 3).symm.trans
      (InvertibleSheaf.eulerCharBelow_eq_of_mk_eq ℂ hclass 3)
  rw [hleft, InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] at h
  have hrest : LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj M) =
      c ^ (m + 1) := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow]
  refine h.trans ?_
  calc
    Scheme.Modules.eulerCharBelow ℂ I.subscheme ((InvertibleSheaf.pullback I.subschemeι).obj M).obj 2
        = LineBundleClass.eulerCharBelow ℂ (c ^ (m+1)) 2 := by
            rw [← hrest, LineBundleClass.eulerCharBelow_mk]
    _ = b + LineBundleClass.eulerDegree ℂ (c ^ (m+1)) := by
          rw [LineBundleClass.eulerDegree_eq_eulerCharBelow_sub]
          dsimp only [b]
          omega
    _ = b + (m + 1 : ℤ) * LineBundleClass.eulerDegree ℂ c := by
          rw [LineBundleClass.eulerDegree_pow_of_isIntegral]
          simp only [Nat.cast_add, Nat.cast_one]

end HodgeAtoms

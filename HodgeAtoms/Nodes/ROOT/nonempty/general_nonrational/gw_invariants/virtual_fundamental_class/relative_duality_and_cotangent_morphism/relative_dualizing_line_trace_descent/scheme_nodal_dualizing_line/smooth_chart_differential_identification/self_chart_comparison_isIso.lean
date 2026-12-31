module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Double
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Homology.QuasiIso
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_source

public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- Since identity presentations have zero conormal module, any quasi-isomorphism
between their scalar-extended and ordinary two-term complexes is an isomorphism. -/
theorem self_chart_comparison_isIso {R K L : Type u} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] [Algebra K L] :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let d := ModuleCat.ofHom ((Algebra.Extension.self R K).cotangentComplex.baseChange L)
    let e := ModuleCat.ofHom (Algebra.Extension.self R L).cotangentComplex
    ∀ (g : HomologicalComplex.double d h ⟶ HomologicalComplex.double e h) [QuasiIso g],
      IsIso g := by
  intro h d e g _
  have hz {X Y : ModuleCat.{u} L} (t : X ⟶ Y) (ht : t = 0) :
      ∀ i j, (HomologicalComplex.double t h).d i j = 0 := by
    intro i j
    by_cases hi : i = -1
    · by_cases hj : j = 0
      · subst i j
        rw [HomologicalComplex.double_d t h (by decide), ht]
        simp
      · exact HomologicalComplex.double_d_eq_zero₁ t h i j hj
    · exact HomologicalComplex.double_d_eq_zero₀ t h i j hi
  apply HomologicalComplex.isIso_of_quasiIso_of_d_eq_zero g
  · apply hz d
    have := self_cotangent_subsingleton (R := R) (B := K)
    have hd : (Algebra.Extension.self R K).cotangentComplex = 0 := by
      apply LinearMap.ext
      intro x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    simp [d, hd]
  · apply hz e
    have := self_cotangent_subsingleton (R := R) (B := L)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero, map_zero]

end HodgeAtoms

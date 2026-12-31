module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.etale_principal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart.etale_node_chart_over_closed_field
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.Node.Basic

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Every non-smooth point of a prestable curve over an algebraically closed field is the image
of a point of a split node chart at which both node coordinates vanish. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart.exists_at_node"]
theorem exists_splitNodeChart {K : Type u} [Field K] [IsAlgClosed K] {D : Scheme.{u}}
    (ρ : D ⟶ Spec (CommRingCat.of K)) [PrestableFamily ρ] {q : D} (hq : q ∉ ρ.smoothLocus) :
    ∃ (A : SplitNodeChart ρ) (w : Spec (CommRingCat.of A.chartRing)), A.toCurve w = q ∧
      ∀ j : Fin 2, A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing
        (MvPolynomial.X j)) ∈ w.asIdeal := by
  let _ : D.Over (Spec (CommRingCat.of K)) := ⟨ρ⟩
  obtain ⟨T, _, g, ψ, y, hg, hψ, hgy, hbase, h0, h1⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.exists_etale_node_chart_over_closed_field
      K ρ (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := ρ)) hq
  let N := TauCeti.NodeAlgebra K 0
  let P := MvPolynomial (Fin 2) K
  let φ : CommRingCat.of N ⟶ CommRingCat.of T := Spec.preimage ψ
  have hφ : Spec.map φ = ψ := Spec.map_preimage ψ
  have hφe : φ.hom.Etale := by
    have : Etale (Spec.map φ) := hφ ▸ hψ
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  let _ : Algebra N T := φ.hom.toAlgebra
  have : Algebra.Etale N T := hφe
  let _ : Algebra P N := (TauCeti.NodeAlgebra.mk (0 : K)).toRingHom.toAlgebra
  have hsurj : Function.Surjective (algebraMap P N) := TauCeti.NodeAlgebra.mk_surjective (0 : K)
  have hne : (MvPolynomial.X 0 * MvPolynomial.X 1 : P) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  have hker : RingHom.ker (algebraMap P N) =
      Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : P)} := by
    have h := TauCeti.NodeAlgebra.ker_mk (0 : K)
    rw [map_zero, sub_zero] at h
    exact h
  obtain ⟨E, _, _, π, hE, hπ, hπA, hkerπ, -⟩ :=
    exists_etale_principal_lift (A := P) (N := N) (T := T) hsurj _
      (fun a b hab => mul_left_cancel₀ hne hab) hker
  have hr1 : Spec.map (CommRingCat.ofHom π) ≫ Spec.map (CommRingCat.ofHom (algebraMap P E)) =
      ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap P N)) := by
    rw [← hφ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext hπA)
  have hr2 : Spec.map (CommRingCat.ofHom (algebraMap P N)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K P)) = Spec.algebraMap K N := by
    rw [← Spec.map_comp]
    change _ = Spec.map (CommRingCat.ofHom (algebraMap K N))
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r => (TauCeti.NodeAlgebra.mk (0 : K)).commutes r)
  let A : SplitNodeChart ρ :=
    { ambientRing := E
      ambientEtale := hE
      chartRing := T
      restrict := π
      restrict_surjective := hπ
      ker_restrict := hkerπ
      toCurve := g
      etale_toCurve := hg
      toCurve_comp := by rw [hbase, ← hr2, ← Category.assoc, ← hr1, Category.assoc] }
  have hcoord : ∀ j : Fin 2, TauCeti.NodeAlgebra.coord (0 : K) j ∈ (ψ y).asIdeal := by
    intro j
    fin_cases j
    · exact h0
    · exact h1
  refine ⟨A, y, hgy, fun j => ?_⟩
  change π (algebraMap P E (MvPolynomial.X j)) ∈ y.asIdeal
  rw [hπA]
  have hj := hcoord j
  rw [← hφ, ← TauCeti.NodeAlgebra.mk_X] at hj
  exact hj

end HodgeAtoms

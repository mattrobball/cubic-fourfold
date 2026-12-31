module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Curves.Node.LocalNormalForm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart.etale_node_chart_base_change

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

universe u

noncomputable section

/-- A nodal curve over an algebraically closed field admits an étale node chart over that field
at every point outside the smooth locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart.etale_node_chart_over_closed_field"]
theorem exists_etale_node_chart_over_closed_field {X : Scheme.{u}} (K : Type u) [Field K]
    [IsAlgClosed K] (ρ : X ⟶ Spec (CommRingCat.of K)) [X.Over (Spec (CommRingCat.of K))]
    (hnodal : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne ρ)
    {q : X} (hqsm : letI := hnodal.syntomic; q ∉ ρ.smoothLocus) :
    ∃ (T₀ : Type u) (_ : CommRing T₀) (g : Spec (CommRingCat.of T₀) ⟶ X)
      (ψ : Spec (CommRingCat.of T₀) ⟶ Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0)))
      (y : Spec (CommRingCat.of T₀)),
      Etale g ∧ Etale ψ ∧ g y = q ∧
        g ≫ ρ = ψ ≫ Spec.algebraMap K (TauCeti.NodeAlgebra K 0) ∧
        TauCeti.NodeAlgebra.coord (0 : K) 0 ∈ (ψ y).asIdeal ∧
        TauCeti.NodeAlgebra.coord (0 : K) 1 ∈ (ψ y).asIdeal := by
  letI : X.Over (Spec (CommRingCat.of K)) := ⟨ρ⟩
  have hnodal' : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (CommRingCat.of K)) := hnodal
  have hqsm' : letI := hnodal'.syntomic; q ∉ (X ↘ Spec (CommRingCat.of K)).smoothLocus := hqsm
  obtain ⟨R', hCR', hAlg', hEtale', T, hCT, h, g, ψ, y, hg, hψ, hgy, hbase, hcoord0, hcoord1⟩ :=
    AlgebraicGeometry.Scheme.exists_etale_nodeAlgebra_of_notMem_smoothLocus X hnodal' hqsm'
  letI : CommRing R' := hCR'
  letI : Algebra K R' := hAlg'
  letI : Algebra.Etale K R' := hEtale'
  letI : CommRing T := hCT
  obtain ⟨T₀, hCT₀, g₀, ψ₀, y₀, _e, _hEtale_e, _he_y₀, hg₀, hψ₀, hg₀y₀, hbase₀, hcoord0', hcoord1'⟩ :=
    etale_node_chart_base_change K ρ R' T h g ψ y hg hψ hgy hbase hcoord0 hcoord1
  exact ⟨T₀, hCT₀, g₀, ψ₀, y₀, hg₀, hψ₀, hg₀y₀, hbase₀, hcoord0', hcoord1'⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

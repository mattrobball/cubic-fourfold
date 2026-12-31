module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.component_normalization_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- If `H¹(D, 𝒪_D)` vanishes for a prestable curve `D` over `Spec K`, then `H¹` vanishes on
every irreducible component open of the normalization of `D` at its generic points: the
component correspondence (`normalization_component_bijection`) matches `Z` with a component
`v` of `D`, `component_normalization_iso` identifies the component open with the
normalization of `v`, and `subsingleton_cohomology_one_normalization_of_irreducibleComponent`
gives the vanishing there. -/
theorem coproduct_normalization_component_h1_zero
    (K : Type) [Field K] [IsAlgClosed K] (D : Scheme.{0}) (ρ : D ⟶ Spec (.of K))
    [PrestableFamily ρ]
    [QuasiCompact (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint))]
    [QuasiSeparated (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint))]
    [IsNoetherian (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).normalization]
    (hH1 : Subsingleton (Scheme.Modules.Cohomology (X := D) (SheafOfModules.unit _) 1))
    (Z : Set (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).normalization)
    (hZ : Z ∈ irreducibleComponents (Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).normalization) :
    Subsingleton (Scheme.Modules.Cohomology
      (X := ((Sigma.desc (fun W : irreducibleComponents D =>
        D.fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z).toScheme)
      (SheafOfModules.unit _) 1) := by
  classical
  have : IsReduced D :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := ρ)).isReduced
  have hv : closure ((Sigma.desc (fun W : irreducibleComponents D =>
        D.fromSpecResidueField W.property.1.genericPoint)).fromNormalization '' Z) ∈
      irreducibleComponents D :=
    (normalization_component_bijection K D ρ).mapsTo hZ
  obtain ⟨ψ, -⟩ := component_normalization_iso K D ρ
    (closure ((Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).fromNormalization '' Z))
    hv Z hZ rfl
  have hsingle := HodgeAtoms.subsingleton_cohomology_one_normalization_of_irreducibleComponent
    K ρ hH1 hv
  have e1 := (Scheme.Modules.cohomologyFunctor
    ((Sigma.desc (fun W : irreducibleComponents D =>
      D.fromSpecResidueField W.property.1.genericPoint)).normalization.irreducibleComponentOpen Z).toScheme 1).mapIso
    (pushforwardUnitIsoOfIso ψ)
  have e2 := Scheme.Hom.cohomologyPushforwardIsoOfIsAffineHom ψ.hom
    (SheafOfModules.unit (D.fromSpecResidueField hv.1.genericPoint).normalization.ringCatSheaf) 1
  exact (e2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.symm.trans
    e1.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr).mp hsingle

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_surjective.normalization_generic_points_dense_image

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_surjective"]
theorem normalization_surjective
    (k : Type u) [Field k] (D : Scheme.{u}) (rho : D ⟶ Spec (.of k))
    (hD : IsReduced D) (hρ : LocallyOfFiniteType rho) (hρqc : QuasiCompact rho) :
    letI : IsReduced D := hD
    letI : LocallyOfFiniteType rho := hρ
    letI : QuasiCompact rho := hρqc
    letI : CompactSpace D := (quasiCompact_iff_compactSpace rho).mp hρqc
    letI : IsNoetherian D := { __ := LocallyOfFiniteType.isLocallyNoetherian rho }
    let components := {Z // Z ∈ irreducibleComponents D}
    letI : Finite components :=
      (finite_irreducibleComponents_of_isNoetherian (X := D)).to_subtype
    letI : Fintype components := Fintype.ofFinite components
    let g : (∐ fun Z : components => Spec (D.residueField (Z.2.1.genericPoint))) ⟶ D :=
      Limits.Sigma.desc fun Z => D.fromSpecResidueField (Z.2.1.genericPoint)
    letI : QuasiCompact g := by infer_instance
    letI : QuasiSeparated g := by infer_instance
    Function.Surjective (fun x : g.normalization => g.fromNormalization x) := by
  dsimp
  have : IsReduced D := hD
  have : LocallyOfFiniteType rho := hρ
  have : QuasiCompact rho := hρqc
  have : CompactSpace D := (quasiCompact_iff_compactSpace rho).mp hρqc
  have : IsNoetherian D := { __ := LocallyOfFiniteType.isLocallyNoetherian rho }
  let components := {Z // Z ∈ irreducibleComponents D}
  have : Finite components :=
    (finite_irreducibleComponents_of_isNoetherian (X := D)).to_subtype
  have : Fintype components := Fintype.ofFinite components
  let g : (∐ fun Z : components => Spec (D.residueField (Z.2.1.genericPoint))) ⟶ D :=
    Limits.Sigma.desc fun Z => D.fromSpecResidueField (Z.2.1.genericPoint)
  have : QuasiCompact g := by infer_instance
  have : QuasiSeparated g := by infer_instance
  have hcomp : IsDominant (g.toNormalization ≫ g.fromNormalization) := by
    rw [g.toNormalization_fromNormalization]
    exact normalization_generic_points_dense_image k D rho hD hρ hρqc
  have : IsDominant (g.toNormalization ≫ g.fromNormalization) := hcomp
  have : IsDominant g.fromNormalization :=
    IsDominant.of_comp (f := g.toNormalization) (g := g.fromNormalization)
  have : Surjective g.fromNormalization :=
    surjective_of_isDominant_of_isClosed_range g.fromNormalization
      g.fromNormalization.isClosedMap.isClosed_range
  exact g.fromNormalization.surjective

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry

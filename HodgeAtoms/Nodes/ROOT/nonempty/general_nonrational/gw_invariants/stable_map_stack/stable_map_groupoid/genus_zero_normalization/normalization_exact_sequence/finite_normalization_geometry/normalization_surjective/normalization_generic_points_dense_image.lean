module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_surjective.normalization_generic_points_dense_image"]
theorem normalization_generic_points_dense_image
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
    IsDominant g := by
  dsimp
  let components := {Z // Z ∈ irreducibleComponents D}
  let g : (∐ fun Z : components => Spec (D.residueField (Z.2.1.genericPoint))) ⟶ D :=
    Limits.Sigma.desc fun Z => D.fromSpecResidueField (Z.2.1.genericPoint)
  rw [isDominant_iff, denseRange_iff_closure_range]
  let gp : Set D := genericPoints D
  have hgp_dense : closure gp = Set.univ := genericPoints.closure
  have hgp_range : gp ⊆ Set.range g := by
    intro x hx
    let p : genericPoints D := ⟨x, hx⟩
    let Z : components := genericPoints.component p
    have hη : Z.2.1.genericPoint = x :=
      congrArg Subtype.val (genericPoints.ofComponent_component p)
    let s : Spec (D.residueField Z.2.1.genericPoint) := IsLocalRing.closedPoint _
    let z := Sigma.ι (fun Z : components =>
      Spec (D.residueField (Z.2.1.genericPoint))) Z s
    refine ⟨z, ?_⟩
    simp only [g, z, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    simpa only [Scheme.fromSpecResidueField_apply] using hη
  apply Set.eq_univ_iff_forall.mpr
  intro x
  have hx : x ∈ closure gp := by rw [hgp_dense]; simp
  exact (closure_mono hgp_range) hx

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry

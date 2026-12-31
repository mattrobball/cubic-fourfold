module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

@[expose] public section

open AlgebraicGeometry CategoryTheory

/-- A clopen open subscheme of a quasi compact complex scheme has a quasi compact
structure morphism to the affine point over `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.child2.child2"]
theorem openScheme_quasiCompact_of_clopen
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.QuasiCompact Y.hom]
    (U : Y.left.Opens) (hU : IsClopen U.carrier) :
    AlgebraicGeometry.QuasiCompact (ComplexPoint.openScheme Y U).hom := by
  refine ⟨fun V hV_open hV_compact => ?_⟩
  have hK : IsCompact (Y.hom ⁻¹' V) :=
    AlgebraicGeometry.QuasiCompact.isCompact_preimage V hV_open hV_compact
  have hUK : IsCompact (Y.hom ⁻¹' V ∩ U.carrier) := hK.inter_right hU.isClosed
  have hpre : (ComplexPoint.openScheme Y U).hom ⁻¹' V = U.ι ⁻¹' (Y.hom ⁻¹' V) := by
    rfl
  rw [hpre]
  have hemb : Topology.IsInducing U.ι := U.ι.isOpenEmbedding.isInducing
  rw [hemb.isCompact_iff]
  have himg : U.ι '' (U.ι ⁻¹' (Y.hom ⁻¹' V)) = Y.hom ⁻¹' V ∩ U.carrier := by
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    rfl
  rw [himg]
  exact hUK

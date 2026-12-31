module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.normalization_chart
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Normalization

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A finite-type scheme over a field has a normal scheme finite-surjective over it
(pure scheme step of the stack refinement). -/
@[blueprint "finite_type_scheme_integral_normalization"]
theorem finiteTypeScheme_exists_integralNormalFiniteSurjective
    {K : Type u} [Field K]
    (D : Over (Spec (CommRingCat.of K)))
    (hSep : IsSeparated D.hom)
    (hLFT : LocallyOfFiniteType D.hom)
    (hQC : QuasiCompact D.hom) :
    ∃ (N : Over (Spec (CommRingCat.of K)))
      (ν : N.left ⟶ D.left),
      IsNormalScheme N.left ∧
      IsSeparated N.hom ∧ LocallyOfFiniteType N.hom ∧ QuasiCompact N.hom ∧
      IsFinite ν ∧ Function.Surjective (fun x : N.left => ν x) ∧
      N.hom = ν ≫ D.hom := by
  classical
  letI := hSep
  letI := hLFT
  letI := hQC
  -- Reduce to the reduced case: the normalization of `D_red` maps finitely and surjectively
  -- onto `D` through the closed immersion `ι : D_red ⟶ D`.
  let D' := reducedClosedSubscheme (⊤ : TopologicalSpace.Closeds D.left)
  let ι : D' ⟶ D.left := reducedClosedSubschemeι (⊤ : TopologicalSpace.Closeds D.left)
  haveI hιci : IsClosedImmersion ι := inferInstance
  haveI hιfin : IsFinite ι := inferInstance
  haveI hD'reduced : IsReduced D' := inferInstance
  let ρ' : D' ⟶ Spec (CommRingCat.of K) := ι ≫ D.hom
  haveI hLFT' : LocallyOfFiniteType ρ' := inferInstance
  haveI hQC' : QuasiCompact ρ' := inferInstance
  haveI hNoeth : IsNoetherian D' :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian ρ'
      __ := (quasiCompact_iff_compactSpace ρ').mp hQC' }
  -- The map `g` from the coproduct of the spectra of the residue fields at the generic points
  -- of `D_red` and its relative normalization.
  let g : (∐ fun Z : irreducibleComponents D' =>
      Spec (D'.residueField Z.property.1.genericPoint)) ⟶ D' :=
    Limits.Sigma.desc fun Z => D'.fromSpecResidueField Z.property.1.genericPoint
  haveI hgqc : QuasiCompact g := generic_residue_field_coproduct_quasi_compact K D' ρ'
  haveI hgqs : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated K D' ρ'
  haveI hgfin : IsFinite g.fromNormalization :=
    normalization_finite_at_generic_residue_field_coproduct K D' ρ'
  haveI hgnorm : IsNormalScheme g.normalization :=
    HodgeAtoms.generic_coproduct_normalization_isNormal D'
  -- The generic points have dense union, so `g` is dominant.
  have hdom : IsDominant g := by
    rw [isDominant_iff, denseRange_iff_closure_range]
    let gp : Set D' := genericPoints D'
    have hgp_dense : closure gp = Set.univ := genericPoints.closure
    have hgp_range : gp ⊆ Set.range g := by
      intro x hx
      let p : genericPoints D' := ⟨x, hx⟩
      let Z : irreducibleComponents D' := genericPoints.component p
      have hη : Z.property.1.genericPoint = x :=
        congrArg Subtype.val (genericPoints.ofComponent_component p)
      let s : Spec (D'.residueField Z.property.1.genericPoint) := IsLocalRing.closedPoint _
      let z := Limits.Sigma.ι (fun Z : irreducibleComponents D' =>
        Spec (D'.residueField Z.property.1.genericPoint)) Z s
      refine ⟨z, ?_⟩
      simp only [g, z, ← Scheme.Hom.comp_apply, Limits.Sigma.ι_comp_desc]
      simpa only [Scheme.fromSpecResidueField_apply] using hη
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx' : x ∈ closure gp := by
      rw [hgp_dense]
      simp
    exact (closure_mono hgp_range) hx'
  -- A dominant morphism has dominant composition with the normalization map, and the
  -- normalization map is closed (it is finite), so it is surjective.
  have hdom' : IsDominant (g.toNormalization ≫ g.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact hdom
  have hdomν : IsDominant g.fromNormalization := IsDominant.of_comp g.toNormalization g.fromNormalization
  have hsurjν : Surjective g.fromNormalization :=
    surjective_of_isDominant_of_isClosed_range _ g.fromNormalization.isClosedMap.isClosed_range
  -- The closed immersion `ι : D_red ⟶ D` is surjective on points, since its underlying space is
  -- the support of the nilradical, which is everything.
  have hι_surj : Function.Surjective ι := by
    have hrange : Set.range ι = Set.univ := by
      show Set.range (Scheme.IdealSheafData.subschemeι _) = Set.univ
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.vanishingIdeal_top, Scheme.support_nilradical,
        TopologicalSpace.Closeds.coe_top]
    exact Set.range_eq_univ.mp hrange
  let ν : g.normalization ⟶ D.left := g.fromNormalization ≫ ι
  haveI hνfin : IsFinite ν := inferInstance
  have hνsurj : Function.Surjective (fun x : g.normalization => ν x) := by
    intro y
    obtain ⟨y', rfl⟩ := hι_surj y
    obtain ⟨x, rfl⟩ := hsurjν.surj y'
    exact ⟨x, Scheme.Hom.comp_apply _ _ _⟩
  let N : Over (Spec (CommRingCat.of K)) := Over.mk (ν ≫ D.hom)
  refine ⟨N, ν, hgnorm, ?_, ?_, ?_, hνfin, hνsurj, rfl⟩
  · show IsSeparated (ν ≫ D.hom)
    infer_instance
  · show LocallyOfFiniteType (ν ≫ D.hom)
    infer_instance
  · show QuasiCompact (ν ≫ D.hom)
    infer_instance

end HodgeAtoms.Stack

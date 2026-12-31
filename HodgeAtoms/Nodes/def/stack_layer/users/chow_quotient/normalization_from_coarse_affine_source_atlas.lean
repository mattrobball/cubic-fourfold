module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.normalization_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_atlas.dense_open
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Subobject.MonoOver
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The scheme-level half of the normalization of an integral closed substack `W` over `Spec K`:
an étale surjective atlas `p : h_U ⟶ W` with the scheme normalization of `U` (finite, with normal
source), which is an isomorphism over a dense open subscheme `U₀` of `U` whose inverse image is
dense in `U'`. No stacks are constructed here. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_atlas"]
theorem normalization_from_coarse_affine_source_atlas (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X) :
    ∃ (U : Scheme.{u})
      (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      ∃ (U' : Scheme.{u}) (q : U' ⟶ U),
        IsFinite q ∧ IsNormalScheme U' ∧
        ∃ (U₀ : Scheme.{u}) (ι : U₀ ⟶ U),
          IsOpenImmersion ι ∧ DenseRange ι ∧
          IsIso (Limits.pullback.fst (f := ι) (g := q)) ∧
          DenseRange (Limits.pullback.snd (f := ι) (g := q)) := by
  have hDM := HodgeAtoms.Stack.closedSubstack_is_delignemumford X W
  have hFT := HodgeAtoms.Stack.closedSubstack_is_finite_type X W
  obtain ⟨Uover, pOver, hUaff, hρlft, hpEt, hpSurj⟩ :=
    HodgeAtoms.Stack.exists_affine_etale_atlas (W.W.toStackOver X) hDM hFT
  let U := Uover.left
  let p := pOver.left
  have hRed : IsReduced U := W.etaleAtlases_reduced U p hpEt hpSurj
  let ρ := Uover.hom
  letI : IsReduced U := hRed
  letI : LocallyOfFiniteType ρ := hρlft
  have hρqc : QuasiCompact ρ := inferInstance
  letI : QuasiCompact ρ := hρqc
  have hNoeth : IsNoetherian U := by
    have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian ρ
    have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace ρ
    exact {}
  letI : IsNoetherian U := hNoeth
  let g : (∐ fun Z : irreducibleComponents U =>
      Spec (U.residueField Z.property.1.genericPoint)) ⟶ U :=
    Limits.Sigma.desc fun Z : irreducibleComponents U =>
      U.fromSpecResidueField Z.property.1.genericPoint
  have hgqc : QuasiCompact g :=
    generic_residue_field_coproduct_quasi_compact K U ρ
  have hgqs : QuasiSeparated g :=
    generic_residue_field_coproduct_quasi_separated K U ρ
  letI : QuasiCompact g := hgqc
  letI : QuasiSeparated g := hgqs
  have hFin : IsFinite g.fromNormalization :=
    normalization_finite_at_generic_residue_field_coproduct K U ρ
  have hNormal : IsNormalScheme g.normalization :=
    HodgeAtoms.generic_coproduct_normalization_isNormal U
  let e : (∐ fun Z : irreducibleComponents U =>
      Spec (U.residueField Z.property.1.genericPoint)) ≅ U.genericPointScheme :=
    Limits.Sigma.reindex (genericPoints.equiv (α := U)).symm
      (fun x : genericPoints U => Spec (U.residueField x))
  have he : e.hom ≫ U.fromGenericPointScheme = g := by
    apply Limits.Sigma.hom_ext
    intro Z
    refine (Limits.Sigma.ι_reindex_hom_assoc (genericPoints.equiv (α := U)).symm
      (fun x : genericPoints U => Spec (U.residueField x)) Z U.fromGenericPointScheme).trans ?_
    rw [Scheme.ι_fromGenericPointScheme, Limits.Sigma.ι_comp_desc]
    rfl
  have he' : e.inv ≫ g = U.fromGenericPointScheme := by
    rw [Iso.inv_comp_eq, he]
  have : QuasiCompact U.fromGenericPointScheme := by
    rw [← he']
    infer_instance
  have : QuasiSeparated U.fromGenericPointScheme := by
    rw [← he']
    infer_instance
  let eNormHom : g.normalization ⟶ U.fromGenericPointScheme.normalization :=
    g.normalizationDesc (e.hom ≫ U.fromGenericPointScheme.toNormalization)
      U.fromGenericPointScheme.fromNormalization (by simp [he])
  let eNormInv : U.fromGenericPointScheme.normalization ⟶ g.normalization :=
    U.fromGenericPointScheme.normalizationDesc (e.inv ≫ g.toNormalization)
      g.fromNormalization (by simp [he'])
  have heNormHom : eNormHom ≫ U.fromGenericPointScheme.fromNormalization = g.fromNormalization :=
    g.normalizationDesc_comp _ _ _
  have heNormInv : eNormInv ≫ g.fromNormalization = U.fromGenericPointScheme.fromNormalization :=
    U.fromGenericPointScheme.normalizationDesc_comp _ _ _
  have heNorm_hom_inv : eNormHom ≫ eNormInv = 𝟙 g.normalization := by
    apply Scheme.Hom.normalization.hom_ext (f := g) (g := g.fromNormalization)
    · simp [eNormHom, eNormInv]
    · rw [Category.assoc, heNormInv, heNormHom]
    · simp
  have heNorm_inv_hom : eNormInv ≫ eNormHom = 𝟙 U.fromGenericPointScheme.normalization := by
    apply Scheme.Hom.normalization.hom_ext (f := U.fromGenericPointScheme)
      (g := U.fromGenericPointScheme.fromNormalization)
    · simp [eNormHom, eNormInv]
    · rw [Category.assoc, heNormHom, heNormInv]
    · simp
  let eNorm : g.normalization ≅ U.fromGenericPointScheme.normalization :=
    ⟨eNormHom, eNormInv, heNorm_hom_inv, heNorm_inv_hom⟩
  have : IsFinite U.fromGenericPointScheme.fromNormalization := by
    rw [← heNormInv]
    have : IsIso eNormInv := ⟨eNormHom, heNorm_inv_hom, heNorm_hom_inv⟩
    have : IsFinite g.fromNormalization := hFin
    infer_instance
  obtain ⟨U₀, ι, hιOpen, hιDense, hqIso⟩ :=
    HodgeAtoms.Stack.IntegralSubstack.genericNormalization_denseOpenIso U
  have hqIsoG : IsIso (Limits.pullback.fst (f := ι) (g := g.fromNormalization)) := by
    let φ : Limits.pullback ι g.fromNormalization ⟶
        Limits.pullback ι U.fromGenericPointScheme.fromNormalization :=
      Limits.pullback.lift (Limits.pullback.fst _ _)
        (Limits.pullback.snd _ _ ≫ eNorm.hom)
        (by rw [Category.assoc, heNormHom, Limits.pullback.condition])
    let ψ : Limits.pullback ι U.fromGenericPointScheme.fromNormalization ⟶
        Limits.pullback ι g.fromNormalization :=
      Limits.pullback.lift (Limits.pullback.fst _ _)
        (Limits.pullback.snd _ _ ≫ eNorm.inv)
        (by rw [Category.assoc, heNormInv, Limits.pullback.condition])
    have : IsIso φ := ⟨ψ, by ext <;> simp [φ, ψ], by ext <;> simp [φ, ψ]⟩
    have hcomp : φ ≫ Limits.pullback.fst (f := ι) (g := U.fromGenericPointScheme.fromNormalization) =
        Limits.pullback.fst (f := ι) (g := g.fromNormalization) := by
      simp [φ]
    rw [← hcomp]
    infer_instance
  let : IsOpenImmersion ι := hιOpen
  have hDense : DenseRange (Limits.pullback.snd (f := ι) (g := g.fromNormalization)) := by
    rw [DenseRange, IsOpenImmersion.range_pullbackSnd]
    -- The inverse image contains the dense image of the generic-point coproduct.
    apply g.toNormalization.denseRange.mono
    rintro _ ⟨x, rfl⟩
    change g.fromNormalization (g.toNormalization x) ∈ Set.range ι
    rw [← Scheme.Hom.comp_apply, g.toNormalization_fromNormalization]
    let F : irreducibleComponents U → Scheme.{u} := fun Z =>
      Spec (U.residueField Z.property.1.genericPoint)
    obtain ⟨⟨Z, z⟩, rfl⟩ := (sigmaMk F).surjective x
    rw [sigmaMk_mk, ← Scheme.Hom.comp_apply]
    have hgZ : Limits.Sigma.ι F Z ≫ g = U.fromSpecResidueField Z.property.1.genericPoint :=
      Limits.Sigma.ι_comp_desc _ _
    rw [hgZ, Scheme.fromSpecResidueField_apply]
    -- The open complement of the other components is dense in this component.
    let others := irreducibleComponents U \ {Z.val}
    let V : Set U := (⋃₀ others)ᶜ
    have hfinite : (irreducibleComponents U).Finite :=
      finite_irreducibleComponents_of_isNoetherian
    have hclosure : closure V = Z.val :=
      closure_sUnion_irreducibleComponents_sdiff_singleton hfinite Z.val Z.property
    have hOthersFinite : others.Finite := hfinite.sdiff
    have hVOpen : IsOpen V :=
      (hOthersFinite.isClosed_sUnion fun C hC =>
        isClosed_of_mem_irreducibleComponents C hC.1).isOpen_compl
    have hVNonempty : V.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hclosure
      exact Z.property.1.nonempty.ne_empty hclosure.symm
    obtain ⟨y, hyV, hyι⟩ := hιDense.inter_open_nonempty V hVOpen hVNonempty
    have hyZ : y ∈ Z.val := hclosure ▸ subset_closure hyV
    have hgen := Z.property.1.isGenericPoint_genericPoint
      (isClosed_of_mem_irreducibleComponents _ Z.property)
    exact (hgen.specializes hyZ).mem_open ι.isOpenEmbedding.isOpen_range hyι
  exact ⟨U, p, hpEt, hpSurj, g.normalization, g.fromNormalization, hFin, hNormal,
    U₀, ι, hιOpen, hιDense, hqIsoG, hDense⟩

end HodgeAtoms.Stack.IntegralSubstack

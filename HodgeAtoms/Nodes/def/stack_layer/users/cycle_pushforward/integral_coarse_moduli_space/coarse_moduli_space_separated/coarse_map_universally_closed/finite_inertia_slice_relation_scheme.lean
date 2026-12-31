module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.atlas_dim_le
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_relation_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.separated_lqf_algebraic_space_scheme
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality

/-!
# The relation of a locally quasi-finite atlas is a scheme

Step of `finite_inertia_slice_atlas` (Stacks Project, Morphisms of Stacks, Lemma 101.32.3
(Tag 0DU3), proof): separated inertia makes the diagonal separated (Stacks 0CL0), so the self
2-fibre product of an affine locally quasi-finite atlas `a : h_U ⟶ X` is represented by a
scheme `R` (Stacks 03XX, since the diagonal is separated), and its two projections inherit
flatness, local finite presentation, separatedness and local quasi-finiteness from `a`.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- For an affine scheme `U` and a morphism `a : h_U ⟶ X` to an algebraic stack `X` with
separated inertia that is representable by algebraic spaces that are flat, locally of finite
presentation and locally quasi-finite on some étale presentation, the self 2-fibre product
`h_U ×_{a,X,a} h_U` is represented by a scheme `R`, whose two projections `s, t : R ⟶ U` are
flat, locally of finite presentation, separated and locally quasi-finite (Stacks Project,
Tags 0DU3, 0CL0 and 03XX). -/
@[blueprint "finite_inertia_slice_relation_scheme"]
theorem finiteInertia_sliceRelationScheme (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsSeparated R.isomToBase)
    (U : Scheme.{u}) (hU : IsAffine U)
    (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a) :
    ∃ (Rrep : SpaceRep a a) (R : Scheme.{u}) (ε : yoneda.obj R ≅ Rrep.space)
      (s t : R ⟶ U),
      ε.hom ≫ Rrep.toSource = yoneda.map s ∧
        ε.hom ≫ Rrep.toBase = yoneda.map t ∧
        Flat s ∧ Flat t ∧
        LocallyOfFinitePresentation s ∧ LocallyOfFinitePresentation t ∧
        IsSeparated s ∧ IsSeparated t ∧
        LocallyQuasiFinite s ∧ LocallyQuasiFinite t := by
  classical
  obtain ⟨Rrep, hbase⟩ := ha.2.2 U a
  have hsource : HoldsViaSome
      (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite) Rrep.toSource := by
    obtain ⟨e, he, -⟩ := spaceRepSwapIso ha.2.1 Rrep Rrep
    obtain ⟨π, hπ⟩ := hbase
    let π' : EtalePresentation Rrep.space :=
      ⟨π.U, π.a ≫ e.inv, π.isEtaleAtlas.comp_iso e.symm⟩
    refine ⟨π', ?_⟩
    have hπ' : π'.a ≫ Rrep.toSource = π.a ≫ Rrep.toBase := by
      dsimp [π']
      rw [← he]
      simp [Category.assoc]
    rw [hπ']
    exact hπ
  have hsepBase : IsSeparatedHom Rrep.toBase :=
    finiteInertia_sliceRelationSeparated X hX hI U hU a Rrep
  have hsepSource : IsSeparatedHom Rrep.toSource := by
    obtain ⟨e, he, -⟩ := spaceRepSwapIso ha.2.1 Rrep Rrep
    let P := MorphismProperty.presheaf @IsClosedImmersion.{u}
    have : P.RespectsIso :=
      MorphismProperty.relative_respectsIso (P := @IsClosedImmersion.{u}) (F := yoneda)
    apply (isSeparatedHom_iff _).2
    change P.diagonal Rrep.toSource
    rw [← he, P.diagonal.cancel_left_of_respectsIso]
    exact (isSeparatedHom_iff _).1 hsepBase
  have hscheme : ∃ (R : Scheme.{u}), Nonempty (yoneda.obj R ≅ Rrep.space) := by
    obtain ⟨π, hπ⟩ := hbase
    letI : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ Rrep.toBase)) := hπ.1.2
    exact separatedLqf_algebraicSpaceScheme U Rrep.space Rrep.isAlgebraicSpace
      Rrep.toBase hsepBase π inferInstance hπ.2
  obtain ⟨R, ⟨ε⟩⟩ := hscheme
  let s : R ⟶ U := yoneda.preimage (ε.hom ≫ Rrep.toSource)
  let t : R ⟶ U := yoneda.preimage (ε.hom ≫ Rrep.toBase)
  have hs : ε.hom ≫ Rrep.toSource = yoneda.map s := by
    exact (yoneda.map_preimage _).symm
  have ht : ε.hom ≫ Rrep.toBase = yoneda.map t := by
    exact (yoneda.map_preimage _).symm
  have hproperties : ∀ (q : Rrep.space ⟶ yoneda.obj U) (f : R ⟶ U),
      ε.hom ≫ q = yoneda.map f →
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite) q →
      Flat f ∧ LocallyOfFinitePresentation f ∧ LocallyQuasiFinite f := by
    intro q f hq hchart
    obtain ⟨π, hπ⟩ := hchart
    let φ : π.U ⟶ R := yoneda.preimage (π.a ≫ ε.inv)
    have hsq : IsPullback (𝟙 (yoneda.obj π.U)) (yoneda.map φ) π.a ε.hom := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      simp [φ]
    have hφEt : Etale φ := π.isEtaleAtlas.etale.property ε.hom _ φ hsq
    have hφSurj : Surjective φ := π.isEtaleAtlas.surjective.property ε.hom _ φ hsq
    have hcomp : φ ≫ f = yoneda.preimage (π.a ≫ q) := by
      apply yoneda.map_injective
      simp [φ, ← hq]
    have hflat : Flat f := by
      letI : Etale φ := hφEt
      letI : Surjective φ := hφSurj
      letI : Flat (φ ≫ f) := by rw [hcomp]; exact hπ.1.1
      exact Flat.of_comp_surjective φ f
    have hlfp : LocallyOfFinitePresentation f := by
      apply locallyOfFinitePresentation_of_etale_surjective_comp π.U R U φ f hφEt hφSurj
      rw [hcomp]
      exact hπ.1.2
    have hlqf : LocallyQuasiFinite f := by
      apply (Stacks.AlgebraicGeometry.locallyQuasiFinite_of_comp_surjective_etale φ f hφSurj hφEt ?_).2
      rw [hcomp]
      letI : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ q)) := hπ.1.2
      exact ⟨inferInstance, hπ.2⟩
    exact ⟨hflat, hlfp, hlqf⟩
  have hseppres : IsSeparatedHom Rrep.toSource ∧ IsSeparatedHom Rrep.toBase :=
    ⟨hsepSource, hsepBase⟩
  have sep_of_rep : ∀ (q : Rrep.space ⟶ yoneda.obj U) (f : R ⟶ U),
      ε.hom ≫ q = yoneda.map f → IsSeparatedHom q → IsSeparated f := by
    intro q f hq hsep
    let P := MorphismProperty.presheaf @IsClosedImmersion.{u}
    have : P.RespectsIso :=
      MorphismProperty.relative_respectsIso (P := @IsClosedImmersion.{u}) (F := yoneda)
    have hdiag : P.diagonal (yoneda.map f) := by
      rw [← hq, P.diagonal.cancel_left_of_respectsIso]
      exact (isSeparatedHom_iff q).1 hsep
    have hd : yoneda.map (pullback.diagonal f) ≫ pullbackComparison yoneda f f =
        pullback.diagonal (yoneda.map f) := by
      apply pullback.hom_ext <;> simp [← Functor.map_comp]
    rw [MorphismProperty.diagonal_iff, ← hd, P.cancel_right_of_respectsIso] at hdiag
    exact (AlgebraicGeometry.isSeparated_iff f).2
      ((MorphismProperty.relative_map_iff (P := @IsClosedImmersion.{u}) (F := yoneda)).1 hdiag)
  have hsep : IsSeparated s ∧ IsSeparated t :=
    ⟨sep_of_rep Rrep.toSource s hs hseppres.1,
      sep_of_rep Rrep.toBase t ht hseppres.2⟩
  obtain ⟨hsflat, hslfp, hslqf⟩ := hproperties Rrep.toSource s hs hsource
  obtain ⟨htflat, htlfp, htlqf⟩ := hproperties Rrep.toBase t ht hbase
  exact ⟨Rrep, R, ε, s, t, hs, ht, hsflat, htflat, hslfp, htlfp,
    hsep.1, hsep.2, hslqf, htlqf⟩

end HodgeAtoms.Stack

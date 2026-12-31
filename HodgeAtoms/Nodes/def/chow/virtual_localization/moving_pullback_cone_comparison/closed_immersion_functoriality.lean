module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.arrow_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_pullback_dual_to_etale_iso

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Sheaf.modulePullback
  stackFiniteLocallyFree_pullback Sheaf.ringedToposPullbackCochainComparison
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- **Functoriality of virtual classes for a closed immersion.** Let `w : W ⟶ M` be a closed
immersion of stacks over a smooth algebraic stack `B`, with a surjection from the dual of a bundle `N` to
its conormal sheaf, and let `G` be the induced embedding of the normal cone in `N`. Let `E` and
`E'` be obstruction theories of `M` and `W` over `B`, and suppose `E'` is the cone of a map from
`N^∨` to the restriction of `E`, compatibly with the arrows to the cotangent complex of `W`. Then
the pullback along `G` of the virtual class of `M` is the virtual class of `W`. The surjection need
not be the one given by the cone, since the pullback does not depend on it. -/
theorem behrendFantechiVirtualClass_closedImmersion_functorial
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    (e : (w.left ≫ p.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      q.left ≫ 𝟙 B.X.toSchPseudofunctor)
    {r₁ r₀ t₁ t₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE' : BehrendFantechiConeWitness hW hB q E' t₁ t₀)
    -- the conormal surjection and the induced embedding of the normal cone
    {F₀ X₀ : StackInGroupoids.{0}} {f : StackInGroupoids.Hom F₀ X₀}
    {N : StackFiniteLocallyFreeModule F₀} (ν : StackConormalSurjection f N)
    (pW : StackInGroupoids.Hom W.X F₀) (pM : StackInGroupoids.Hom M.X X₀)
    (cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≫
        (show M.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pM))
    (cartesian : IsTwoCartesian pW w.left f pM)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) pM)
    (closed : HodgeAtoms.Stack.IsClosedImmersion f)
    (G : NormalConeEmbeddingInBundle w hW c (stackFiniteLocallyFree_pullback pW N))
    (hG : G.IsInducedBy pM cell ν)
    -- the triangle of the two theories
    (P : DifferentialStackModules W.X)
    («ε» : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback pW (stackFiniteLocallyFree_dual N))) ≅ P)
    (δ : dmDegreeZero P ⟶
      (dmStackDerivedPullback w.left hM.1 hW.1).obj (DerivedCategory.Q.obj E.resolution))
    (j : (dmStackDerivedPullback w.left hM.1 hW.1).obj (DerivedCategory.Q.obj E.resolution) ⟶
      DerivedCategory.Q.obj E'.resolution)
    (d : DerivedCategory.Q.obj E'.resolution ⟶ (dmDegreeZero P)⟦(1 : ℤ)⟧)
    (triangle : Triangle.mk δ j d ∈ distTriang _)
    (arrows : j ≫ E'.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
      (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫
        (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
          (𝟙 B.X.toSchPseudofunctor) e E.presentation E'.presentation).val ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
    (hd : b + (r₀ : ℤ) - r₁ - c = b + t₀ - t₁) :
    rationalChowReindex (X := W.X) hd (normalConeBundleVirtualPullback G hM _
        (behrendFantechiVirtualClass hM hB p E hE)) =
      behrendFantechiVirtualClass hW hB q E' hE' := by
  have hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback pW N).pullback x).rank t = c := fun x t =>
    G.bundle.rank_eq x t
  obtain ⟨εd⟩ := stackFiniteLocallyFree_pullback_dual_toEtale_iso pW N
  have ε' : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback pW N))) ≅ P :=
    ((SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).mapIso εd).symm ≪≫ «ε»
  -- the resolution of `E'` that extends the one of `E`
  obtain ⟨E'', hp, hE'', θ, i, g, zero, hθ, hj, iso₀, hex⟩ :=
    exists_obstructionTheory_extension hW hM hB w p q E hE E' (stackFiniteLocallyFree_pullback pW N)
      hN P ε' δ j d triangle
  -- its arrow, compared with the one of `E`
  have arr := comp_inv_comp_of_parameter_eq
    (fun R : RelativeDmCotangentPresentation q.left => R.cotangentObject hW.1 hB.1) _
    (fun _ => (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
    (fun R => (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫
      (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
        (𝟙 B.X.toSchPseudofunctor) e E.presentation R).val ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
    hp θ E'.morphism E''.morphism j hθ arrows
  rw [hj] at arr
  obtain ⟨ν', G', hG', key⟩ := exists_embedding_virtualPullback_eq_of_extension hW hM hB w p q
    G.deformation.centreClosed e E hE E'' hE''
    (stackFiniteLocallyFree_pullback pW N) hN P ε' i g zero iso₀ hex arr
  have indep := normalConeBundleVirtualPullback_eq_of_isInducedBy hW hM w ν pW pM cell cartesian smooth
    closed G hG ν' G' hG' (b + (r₀ : ℤ) - r₁)
  have hd' : b + (r₀ : ℤ) - ((r₁ + c : ℕ) : ℤ) = b + t₀ - t₁ := by push_cast; omega
  rw [← behrendFantechiVirtualClass_eq_of_arrows hW hB q E' E'' hE' hE'' θ hd', ← key, indep,
    rationalChowReindex_trans]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.biprod_triangle
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- **The cone identity on one space.** Let `w : W ⟶ M` be a closed immersion of stacks over a
smooth algebraic stack `B`, with a surjection from the dual of a bundle `N` to its conormal sheaf and the
induced embedding `G` of the normal cone in `N`. Suppose the restriction to `W` of the complex of
an obstruction theory of `M` is the sum of the complex of an obstruction theory of `W` and of a
complex `N₁^∨ ⟶ N^∨` in degrees `-1` and `0`, such that the arrow to the cotangent complex of `W`
is the arrow of `W` on the first summand and zero on the second. Then the pullback along `G` of the
virtual class of `M` is the cap of the virtual class of `W` with the top Chern class of `N₁`. -/
theorem virtualPullback_eq_chernCap_of_splitting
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
    -- the splitting of the restricted complex
    (P₀ : DifferentialStackModules W.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback pW (stackFiniteLocallyFree_dual N))) ≅ P₀)
    (N₁ : StackFiniteLocallyFreeModule W.X) (c₁ : ℕ)
    (hN₁ : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (N₁.pullback x).rank t = c₁)
    (P₁ : DifferentialStackModules W.X)
    (ε₁ : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N₁)) ≅ P₁)
    (K : DerivedCategory (DifferentialStackModules W.X))
    (u : dmDegreeZero P₀ ⟶ K) (v : K ⟶ (dmDegreeZero P₁)⟦(1 : ℤ)⟧)
    (d : (dmDegreeZero P₁)⟦(1 : ℤ)⟧ ⟶ (dmDegreeZero P₀)⟦(1 : ℤ)⟧)
    (triangle : Triangle.mk u v d ∈ distTriang _)
    (σ : (DerivedCategory.Q.obj E'.resolution : DerivedCategory (DifferentialStackModules W.X)) ⊞
        K ≅
      (dmStackDerivedPullback w.left hM.1 hW.1).obj (DerivedCategory.Q.obj E.resolution))
    (arrows : σ.hom ≫ (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫
        (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
          (𝟙 B.X.toSchPseudofunctor) e E.presentation E'.presentation).val ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
      biprod.desc (E'.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) 0)
    (hd : b + (r₀ : ℤ) - r₁ - c = b + t₀ - t₁ - c₁) :
    rationalChowReindex (X := W.X) hd (normalConeBundleVirtualPullback G hM _
        (behrendFantechiVirtualClass hM hB p E hE)) =
      chernOperationsDMStacks W hW N₁ c₁ hN₁ c₁ _ (behrendFantechiVirtualClass hW hB q E' hE') := by
  obtain ⟨E₂, hp, hE₂, α, hα, hclass⟩ :=
    exists_obstructionTheory_add_bundle hW hB q E' hE' N₁ c₁ hN₁ P₁ ε₁
  have hd₂ : b + (r₀ : ℤ) - r₁ - c = b + t₀ - ((t₁ + c₁ : ℕ) : ℤ) := by push_cast; omega
  -- the triangle of the sum
  obtain ⟨δ', hδ'⟩ := exists_distinguished_of_biprod_iso triangle σ α
  -- the arrow of the sum
  have arr := biprod_iso_map_comp_desc
    (fun R : RelativeDmCotangentPresentation q.left => R.cotangentObject hW.1 hB.1) _
    (fun _ => (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
    (fun R => (dmStackDerivedPullback w.left hM.1 hW.1).map E.morphism ≫
      (RelativeDmCotangentDescent hM.1 hW.1 hB.1 hB.1 p.left q.left w.left
        (𝟙 B.X.toSchPseudofunctor) e E.presentation R).val ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
    v σ α hp E'.morphism E₂.morphism hα arrows
  have key := behrendFantechiVirtualClass_closedImmersion_functorial hW hM hB w p q e E hE E₂ hE₂ ν
    pW pM cell cartesian smooth closed G hG P₀ ε (u ≫ biprod.inr ≫ σ.hom)
    (σ.inv ≫ biprod.map (𝟙 _) v ≫ α.inv) δ' hδ' arr hd₂
  rw [hclass] at key
  apply rationalChowReindex_injective (X := W.X)
    (show b + (t₀ : ℤ) - t₁ - c₁ = b + t₀ - ((t₁ + c₁ : ℕ) : ℤ) by push_cast; ring)
  rw [← key, rationalChowReindex_trans]

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.deformationPullback
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.segre_bundle_base_change_compare
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.first_chern
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.complement_product
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.open_flat_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- **Specialization commutes with flat pullback along a parameter-preserving map of
deformations.** Let `D` and `D₁` be deformation spaces of closed immersions `w` and `w₁` over
`Z` and `Z₁`, and let `p : Z₁ ⟶ Z` be flat of pure relative dimension `n`. Assume there is a
parameter-preserving flat map `m : D₁ ⟶ D` of pure relative dimension `n` whose restriction to
the zero fibres and whose restriction to the open complements give 2-Cartesian squares over `p`.
Then flat pullback along the map of zero fibres sends the specialization of a class to the
specialization of the flat pullback. -/
theorem stackDeformationSpecialization_flatPullback
    {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (p : StackOver.Hom Z₁ Z)
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hD : IsSeparatedDMFiniteType D.total) (hD₁ : IsSeparatedDMFiniteType D₁.total)
    (ht : IsFlatMorphismDMStacks D.parameter) (ht₁ : IsFlatMorphismDMStacks D₁.parameter)
    (hop : IsFlatMorphismDMStacks D.openProjection.left)
    (hopdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (hop₁ : IsFlatMorphismDMStacks D₁.openProjection.left)
    (hopdim₁ : IsPureRelativeDimensionDMStacks D₁.openProjection.left 1)
    (hp : IsFlatMorphismDMStacks p.left) (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (m : StackOver.Hom D₁.total D.total) (hpar : m.left.vcomp D.parameter = D₁.parameter)
    (c₀ : StackOver.Hom (D₁.zero.toStackOver D₁.total) (D.zero.toStackOver D.total))
    (hc₀ : IsTwoCartesian c₀.left (D₁.zero.inclusionOver D₁.total).left
      (D.zero.inclusionOver D.total).left m.left)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (hC₁ : IsSeparatedDMFiniteType (D₁.zero.toStackOver D₁.total))
    (hc₀flat : IsFlatMorphismDMStacks c₀.left) (hc₀n : IsPureRelativeDimensionDMStacks c₀.left n)
    (o : StackOver.Hom (D₁.zero.openComplement D₁.total).1 (D.zero.openComplement D.total).1)
    (ho : IsTwoCartesian o.left (D₁.zero.openComplement D₁.total).2.left
      (D.zero.openComplement D.total).2.left m.left)
    (hoP : IsTwoCartesian o.left D₁.openProjection.left D.openProjection.left p.left)
    (hm : IsFlatMorphismDMStacks m.left) (hmn : IsPureRelativeDimensionDMStacks m.left n)
    (k : ℤ) (x : rationalChowGroup Z.X k) :
    rationalChowFlatPullback hC₁ hC c₀ hc₀flat n hc₀n k
        (stackDeformationSpecialization D hZ hD ht hop hopdim k x) =
      stackDeformationSpecialization D₁ hZ₁ hD₁ ht₁ hop₁ hopdim₁ (k + (n : ℤ))
        (rationalChowFlatPullback hZ₁ hZ p hp n hn k x) := by
  have ReindexEq : ∀ {X : StackInGroupoids.{u}} {a b : ℤ} (e₁ e₂ : a = b)
      (z : rationalChowGroup X a),
      rationalChowReindex e₁ z = rationalChowReindex e₂ z :=
    fun e₁ e₂ z => by cases e₁; cases e₂; rfl
  obtain ⟨hC', hU, hi, hj, hjdim, hspecD⟩ :=
    stackDeformationSpecialization_spec D hZ hD ht hop hopdim k
  obtain ⟨hC₁', hU₁, hi₁, hj₁, hj₁dim, hspecD₁⟩ :=
    stackDeformationSpecialization_spec D₁ hZ₁ hD₁ ht₁ hop₁ hopdim₁ (k + (n : ℤ))
  obtain ⟨y, hy⟩ := rationalChow_openComplement_restriction_surjective
    D.total D.zero hD hU hj hjdim (k + 1)
    (rationalChowFlatPullback hU hZ D.openProjection hop 1 hopdim k x)
  have hof := twoFibreProductFst_flat_pureDimension_of_isTwoCartesian
    (Y := Z) (Y' := Z₁) (P := (D.zero.openComplement D.total).1) hZ hZ₁ hU p
    D.openProjection hp n hn
  have ho' : IsFlatMorphismDMStacks o.left ∧ IsPureRelativeDimensionDMStacks o.left n :=
    segreCartesianFlat hU₁ hU hZ₁ hZ D.openProjection p o D₁.openProjection hoP n hof.1 hof.2
  obtain ⟨hoflat, hon⟩ := ho'
  have hbase1 := openImmersionFlatPullback_baseChange Z Z₁ (D.zero.openComplement D.total).1
    (D₁.zero.openComplement D₁.total).1 hZ hZ₁ hU hU₁ p D.openProjection
    D₁.openProjection o n 1 hp hn hoflat hon hop hopdim hop₁ hopdim₁ hoP k x
  have hbase2 := openImmersionFlatPullback_baseChange D.total D₁.total
    (D.zero.openComplement D.total).1 (D₁.zero.openComplement D₁.total).1 hD hD₁ hU hU₁ m
    (D.zero.openComplement D.total).2 (D₁.zero.openComplement D₁.total).2 o n 0
    hm hmn hoflat hon hj hjdim hj₁ hj₁dim ho (k + 1) y
  let y1 : rationalChowGroup D₁.total.X (k + (n : ℤ) + 1) :=
    rationalChowReindex (show (k + 1) + (n : ℤ) = k + (n : ℤ) + 1 by ring)
      (rationalChowFlatPullback hD₁ hD m hm n hmn (k + 1) y)
  have hy1 : rationalChowReindex (Int.add_zero (k + (n : ℤ) + 1))
      (rationalChowFlatPullback hU₁ hD₁ (D₁.zero.openComplement D₁.total).2 hj₁ 0 hj₁dim
        (k + (n : ℤ) + 1) y1) =
      rationalChowFlatPullback hU₁ hZ₁ D₁.openProjection hop₁ 1 hopdim₁ (k + (n : ℤ))
        (rationalChowFlatPullback hZ₁ hZ p hp n hn k x) := by
    have Irrel : ∀ {X : StackInGroupoids.{u}} {a b : ℤ} (e₁ e₂ : a = b)
        (z : rationalChowGroup X a),
        rationalChowReindex e₁ z = rationalChowReindex e₂ z :=
      fun e₁ e₂ z => ReindexEq e₁ e₂ z
    have Trans : ∀ {X : StackInGroupoids.{u}} {a b c : ℤ} (e₁ : a = b) (e₂ : b = c)
        (z : rationalChowGroup X a),
        rationalChowReindex e₂ (rationalChowReindex e₁ z) =
          rationalChowReindex (e₁.trans e₂) z :=
      fun e₁ e₂ z => rationalChowReindex_trans e₁ e₂ z
    have CastR : ∀ {X : StackInGroupoids.{u}} {a b : ℤ} (h : a = b) (z : rationalChowGroup X a),
        cast (congrArg (rationalChowGroup X) h) z = rationalChowReindex h z :=
      fun h z => (rationalChowReindex_apply h z).symm
    -- (1) the restriction of `y1` is the reindexing of the restriction of `m^* y`.
    have h1 : rationalChowFlatPullback hU₁ hD₁ (D₁.zero.openComplement D₁.total).2 hj₁ 0 hj₁dim
          (k + (n : ℤ) + 1) y1 =
        rationalChowReindex
          (show ((k + 1) + (n : ℤ)) + ((0 : ℕ) : ℤ) =
            (k + (n : ℤ) + 1) + ((0 : ℕ) : ℤ) by omega)
          (rationalChowFlatPullback hU₁ hD₁ (D₁.zero.openComplement D₁.total).2 hj₁ 0 hj₁dim
            ((k + 1) + (n : ℤ))
            (rationalChowFlatPullback hD₁ hD m hm n hmn (k + 1) y)) :=
      rationalChowFlatPullback_degree_transport hU₁ hD₁ (D₁.zero.openComplement D₁.total).2
        hj₁ 0 hj₁dim
        (show (k + 1) + (n : ℤ) = k + (n : ℤ) + 1 by ring)
        (show ((k + 1) + (n : ℤ)) + ((0 : ℕ) : ℤ) =
          (k + (n : ℤ) + 1) + ((0 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback hD₁ hD m hm n hmn (k + 1) y)
    rw [h1, Trans]
    -- (2) undo the cast and use the base-change identity for `j₁, m, o, j`.
    rw [← hbase2, CastR, Trans]
    -- (3) replace `j^* y` by its inverse reindex and push the reindexing through `o^*`.
    have hy' : rationalChowFlatPullback hU hD (D.zero.openComplement D.total).2 hj 0 hjdim
          (k + 1) y =
        rationalChowReindex (Int.add_zero (k + 1)).symm
          (rationalChowFlatPullback hU hZ D.openProjection hop 1 hopdim k x) := by
      rw [← hy, rationalChowReindex_trans]
      exact ((ReindexEq _ rfl _).trans (rationalChowReindex_rfl _)).symm
    rw [hy']
    have htr : rationalChowFlatPullback hU₁ hU o hoflat n hon (k + 1 + ((0 : ℕ) : ℤ))
        (rationalChowReindex (Int.add_zero (k + 1)).symm
          (rationalChowFlatPullback hU hZ D.openProjection hop 1 hopdim k x)) =
        rationalChowReindex
          (show k + 1 + (n : ℤ) = (k + 1 + ((0 : ℕ) : ℤ)) + (n : ℤ) by omega)
          (rationalChowFlatPullback hU₁ hU o hoflat n hon (k + 1)
            (rationalChowFlatPullback hU hZ D.openProjection hop 1 hopdim k x)) :=
      rationalChowFlatPullback_degree_transport hU₁ hU o hoflat n hon
        (Int.add_zero (k + 1)).symm (by omega) _
    rw [htr]
    rw [Trans]
    -- (4) compare the two reindexings using the base-change identity for `o` and `openProjection`.
    rw [← hbase1, CastR]
    exact Irrel _ _ _
    all_goals omega
  -- The zero-fibre comparison.
  let δ :=
    (principalCartierChowIntersection_existsUnique hD D.zero hC hi D.parameter ht
      ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ k).exists.choose
  let δ₁ :=
    (principalCartierChowIntersection_existsUnique hD₁ D₁.zero hC₁ hi₁ D₁.parameter ht₁
      ⟨(D₁.zero.toStackOver D₁.total).toBase, D₁.zero_isFibre⟩ (k + (n : ℤ))).exists.choose
  have hδ := (principalCartierChowIntersection_existsUnique hD D.zero hC hi D.parameter ht
    ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ k).exists.choose_spec
  have hδ₁ := (principalCartierChowIntersection_existsUnique hD₁ D₁.zero hC₁ hi₁ D₁.parameter ht₁
    ⟨(D₁.zero.toStackOver D₁.total).toBase, D₁.zero_isFibre⟩ (k + (n : ℤ))).exists.choose_spec
  have hflatδ := principalCartierChowIntersection_delta_flat hD hD₁ D.zero hC hi D₁.zero hC₁ hi₁
    D.parameter ht ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩
    D₁.parameter ht₁ ⟨(D₁.zero.toStackOver D₁.total).toBase, D₁.zero_isFibre⟩
    m hm n hmn hpar.symm c₀ hc₀flat hc₀n hc₀ k δ hδ δ₁ hδ₁
  have h2 := LinearMap.ext_iff.mp hflatδ y
  have key : δ₁ y1 =
      rationalChowFlatPullback hC₁ hC c₀ hc₀flat n hc₀n k (δ y) := by
    have hy1' : y1 = rationalChowReindex
        (show k + 1 + (n : ℤ) = k + (n : ℤ) + 1 by ring)
        (rationalChowFlatPullback hD₁ hD m hm n hmn (k + 1) y) := by
      exact (ReindexEq _ _ _)
    rw [hy1']
    exact h2
  rw [hspecD x y hy, hspecD₁ (rationalChowFlatPullback hZ₁ hZ p hp n hn k x) y1 hy1]
  exact key.symm

end HodgeAtoms.Stack

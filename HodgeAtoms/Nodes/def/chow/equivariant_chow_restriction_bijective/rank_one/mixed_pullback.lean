module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.chowDimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.first_chern
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.equiv_pullback_bijective
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.open_restriction_over_field
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.equiv_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_open_bundle
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 S))

/-- The projection of the mixed space of a stable pair over a separated Deligne–Mumford stack `B`
of finite type is flat of relative dimension the dimension of the representation. Its flat pullback
is onto in every degree, and one-to-one in the degrees `n` with `dim B - n` below the codimension
of the pair. -/
theorem mixed_toQuotient_flatPullback {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
    (qB : StackOver.Hom B BT) {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    (hM : IsSeparatedDMFiniteType (a.mixed qB)) :
    ∃ (hf : IsFlatMorphismDMStacks (a.toQuotient qB).left)
      (hd : IsPureRelativeDimensionDMStacks (a.toQuotient qB).left a.pair.dimension),
      (∀ n : ℤ, Function.Surjective
        (rationalChowFlatPullback hM hB (a.toQuotient qB) hf a.pair.dimension hd n)) ∧
      ∀ n : ℤ, B.chowDimension - n < a.codim → Function.Injective
        (rationalChowFlatPullback hM hB (a.toQuotient qB) hf a.pair.dimension hd n) := by
  have main : ∀ m : ℤ, B.chowDimension - m < a.codim →
      ∃ (hf : IsFlatMorphismDMStacks (a.toQuotient qB).left)
        (hd : IsPureRelativeDimensionDMStacks (a.toQuotient qB).left a.pair.dimension),
        (∀ n : ℤ, Function.Surjective
          (rationalChowFlatPullback hM hB (a.toQuotient qB) hf a.pair.dimension hd n)) ∧
        Function.Injective
          (rationalChowFlatPullback hM hB (a.toQuotient qB) hf a.pair.dimension hd m) := by
    intro m hm
    obtain ⟨ℳ, bundle, Z₀, e, eInv, ⟨i1⟩, ⟨i2⟩, ⟨cell⟩, noCycles⟩ :=
      torsorOpenBundle_exists hB qB a m hm
    let V := bundleTotalSpace hB.1 bundle
    let U := (Z₀.openComplement V).1
    let j := (Z₀.openComplement V).2
    let πV := bundleProj hB.1 bundle
    have hV : IsSeparatedDMFiniteType V :=
      bundleTotalSpace_isSeparatedDMFiniteType_overBase B hB a.pair.dimension ℳ bundle
    obtain ⟨hπ, dπ⟩ :=
      bundleProjection_flatPureRelativeDimension_overBase B hB a.pair.dimension ℳ bundle
    have bπ := fun n => rationalChowVectorBundleHomotopy B hB a.pair.dimension ℳ bundle hV hπ dπ n
    obtain ⟨hU, hj, dj, bj⟩ :=
      stackChowOpenRestriction_bijective_overField V hV Z₀ (m + a.pair.dimension) noCycles
    obtain ⟨he, de, be⟩ := flatPullback_bijective_of_mutualTwoIso hM hU e eInv i1 i2
    let jπ : StackOver.Hom U B :=
      Over.homMk (j.left ≫ πV.left) (by rw [Category.assoc, Over.w πV, Over.w j])
    obtain ⟨hjπ, djπ, cjπ⟩ :=
      rationalChowFlatPullback_comp_zero hU hV hB j πV hj hπ a.pair.dimension dj dπ
    obtain ⟨hc, dc, cc⟩ :=
      rationalChowFlatPullback_comp_zero hM hU hB e jπ he hjπ a.pair.dimension de djπ
    have hf : IsFlatMorphismDMStacks (a.toQuotient qB).left := dmStacks_iso_transfer_flat cell hc
    have hd : IsPureRelativeDimensionDMStacks (a.toQuotient qB).left a.pair.dimension :=
      dmStacks_iso_transfer_pure cell dc
    have H : ∀ (n : ℤ) (z : rationalChowGroup B.X n),
        rationalChowFlatPullback hM hB (a.toQuotient qB) hf a.pair.dimension hd n z =
          rationalChowReindex (X := (a.mixed qB).X) (Int.add_zero (n + (a.pair.dimension : ℤ)))
            (rationalChowFlatPullback hM hU e he 0 de (n + a.pair.dimension)
              (rationalChowReindex (X := U.X) (Int.add_zero (n + (a.pair.dimension : ℤ)))
                (rationalChowFlatPullback hU hV j hj 0 dj (n + a.pair.dimension)
                  (rationalChowFlatPullback hV hB πV hπ a.pair.dimension dπ n z)))) := by
      intro n z
      rw [dmFlatPullbackIsoInvariance hM hB (a.toQuotient qB) _ cell.symm hf hc _ hd dc n]
      exact (cc n z).trans (congrArg (fun y => rationalChowReindex (X := (a.mixed qB).X)
        (Int.add_zero (n + (a.pair.dimension : ℤ)))
        (rationalChowFlatPullback hM hU e he 0 de (n + a.pair.dimension) y)) (cjπ n z))
    refine ⟨hf, hd, fun n w => ?_, fun x y hxy => ?_⟩
    · obtain ⟨w₁, h₁⟩ := (be (n + a.pair.dimension)).2
        (rationalChowReindex (X := (a.mixed qB).X)
          (Int.add_zero (n + (a.pair.dimension : ℤ))).symm w)
      obtain ⟨w₂, h₂⟩ := rationalChow_openComplement_restriction_surjective V Z₀ hV hU hj dj _ w₁
      obtain ⟨z, h₃⟩ := (bπ n).2 w₂
      refine ⟨z, (H n z).trans ?_⟩
      have h₃' : rationalChowFlatPullback hV hB πV hπ a.pair.dimension dπ n z = w₂ := h₃
      rw [h₃', h₂, h₁, rationalChowReindex_trans, rationalChowReindex_rfl]
    · rw [H m x, H m y] at hxy
      exact (bπ m).1 (bj.1 ((be _).1 (rationalChowReindex_injective _ hxy)))
  obtain ⟨hf, hd, hs, -⟩ := main (B.chowDimension + 1) (by omega)
  refine ⟨hf, hd, hs, fun n hn => ?_⟩
  obtain ⟨_, _, _, h⟩ := main n hn
  exact h

/-- The mixed space of a stable pair over a separated Deligne–Mumford stack of finite type is again
a separated Deligne–Mumford stack of finite type. -/
theorem mixed_isSeparatedDMFiniteType {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
    (qB : StackOver.Hom B BT) {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    IsSeparatedDMFiniteType (a.mixed qB) := by
  obtain ⟨ℳ, bundle, Z₀, e, eInv, ⟨i1⟩, ⟨i2⟩, -, noCycles⟩ :=
    torsorOpenBundle_exists hB qB a (B.chowDimension + 1) (by omega)
  have hV := bundleTotalSpace_isSeparatedDMFiniteType_overBase B hB a.pair.dimension ℳ bundle
  obtain ⟨hU, -⟩ := stackChowOpenRestriction_bijective_overField (bundleTotalSpace hB.1 bundle)
    hV Z₀ _ noCycles
  refine isSeparatedDMFiniteType_of_isFiberwiseEquiv eInv ?_ hU
  exact isFiberwiseEquiv_of_inverse eInv.left e.left ⟨i2⟩ ⟨i1⟩

end HodgeAtoms.Stack

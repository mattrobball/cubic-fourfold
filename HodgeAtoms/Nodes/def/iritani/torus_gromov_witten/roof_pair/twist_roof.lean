module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.chow_comp
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_chow
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.product_twist_lift
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.torus_chow
import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.chow_degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" m ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin m))

set_option backward.isDefEq.respectTransparency false

/-- Postcomposing a flat Cartesian leg with an aligned equivalence preserves its square and its Chow pullback. -/
theorem mixedProjectionTwist_roof (m : ℕ) (hm : m = 1 ∨ m = 2)
    {Q B : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GT(m)).X (Over.mk (𝟙 S))))
    (c : StackOver.Hom B (quotientStackOver (GT(m)).X (Over.mk (𝟙 S))))
    (hM : IsSeparatedDMFiniteType (StackOver.twoFibreProduct q c))
    (τ : StackOver.Hom (StackOver.twoFibreProduct q c) (StackOver.twoFibreProduct q c))
    (hb : τ.left.vcomp (StackOver.twoFibreProductSnd q c).left =
      (StackOver.twoFibreProductSnd q c).left)
    (hq : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct q c).X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
        (τ.left.vcomp (StackOver.twoFibreProductFst q c).left)
        (StackOver.twoFibreProductFst q c).left))
    (heq : τ.left.IsFiberwiseEquiv)
    {A : StackOver S} (hA : IsSeparatedDMFiniteType A)
    (p : StackOver.Hom A (StackOver.twoFibreProduct q c))
    (hp : IsFlatMorphismDMStacks p.left) (r : ℕ) (dp : IsPureRelativeDimensionDMStacks p.left r)
    {W : StackInGroupoids.{0}} (a : StackInGroupoids.Hom A.X W) (d : StackInGroupoids.Hom W B.X)
    (sq : IsTwoCartesian p.left a (StackOver.twoFibreProductSnd q c).left d) :
    let pt : StackOver.Hom A (StackOver.twoFibreProduct q c) :=
      Over.homMk (p.left ≫ τ.left) (by rw [Category.assoc, Over.w τ, Over.w p])
    IsTwoCartesian pt.left a (StackOver.twoFibreProductSnd q c).left d ∧
      ∃ (h : IsFlatMorphismDMStacks pt.left) (δ : IsPureRelativeDimensionDMStacks pt.left r),
        ∀ k z, rationalChowFlatPullback hA hM pt h r δ k z =
          rationalChowFlatPullback hA hM p hp r dp k z := by
  intro pt
  constructor
  · let b := (StackOver.twoFibreProductSnd q c).left
    have hi : (𝟙 B.X : StackInGroupoids.Hom B.X B.X).IsFiberwiseEquiv :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T =>
        (show (𝟭 (B.X.toSchPseudofunctor.obj ⟨Opposite.op T⟩)).IsEquivalence from inferInstance)
    have w : τ.left.vcomp b = b.vcomp (𝟙 B.X) := hb.trans (Category.comp_id b).symm
    let iso := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := (StackOver.twoFibreProduct q c).X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor)) _ _ w
    have hs : IsTwoCartesian τ.left b b (𝟙 B.X) := by
      apply isTwoCartesian_of_isFiberwiseEquiv heq hi iso.hom.as
      intro U
      exact ⟨iso.inv.as.app U, congrArg (fun x => x.as.app U) iso.hom_inv_id,
        congrArg (fun x => x.as.app U) iso.inv_hom_id⟩
    exact isTwoCartesian_paste_left hs sq rfl (show d = d ≫ 𝟙 B.X from (Category.comp_id (X := W) (Y := B.X) d).symm)
  obtain ⟨_,hτ,dτ⟩ := equiv_isProper_flat_pureDimensionZero hM hM τ heq
  obtain ⟨hpt,dpt,_⟩ := rationalChowFlatPullback_comp hA hM hM p τ hp hτ r 0 dp dτ 0
  have δ : IsPureRelativeDimensionDMStacks pt.left r := Nat.zero_add r ▸
    (show IsPureRelativeDimensionDMStacks pt.left (0 + r) from dpt)
  refine ⟨hpt,δ,fun k z => ?_⟩
  obtain ⟨_,_,hc⟩ := rationalChowFlatPullback_comp hA hM hM p τ hp hτ r 0 dp dτ k
  have ht := mixedProjectionTwist_chowLowRank m hm q c hM τ hb hq heq hτ dτ k z
  symm
  refine (congrArg (rationalChowFlatPullback hA hM p hp r dp k) ht.symm).trans ?_
  rw [rationalChowFlatPullback_reindex]
  show rationalChowReindex _ ((rationalChowFlatPullback hA hM p hp r dp (k + ((0:ℕ):ℤ))) _) = _
  rw [← hc z, rationalChowReindex_trans]
  exact rationalChowFlatPullback_dimension_transport hA hM pt hpt (Nat.zero_add r) dpt δ k z

end HodgeAtoms.Stack

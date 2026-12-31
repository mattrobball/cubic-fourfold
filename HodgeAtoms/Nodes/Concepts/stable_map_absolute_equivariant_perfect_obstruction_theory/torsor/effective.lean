module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.rank_inputs.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.atlas.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- Effective descent for a bundle on the principal projection. The descended
bundle receives every compatible map from a pulled-back module. -/
theorem goodPairEffectiveBundle
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v dim)
    (hP : IsDeligneMumford (a.principalCover q).X) (hZ : IsDeligneMumford (a.mixed q).X)
    : DmEffectiveBundleDescent (a.principalProjection q).left hP hZ := by
  obtain ⟨W,l,he,hs⟩ := goodPairLiftAtlas a q hZ
  let U := a.pair.torsorObject
  have h : IsRepresentableWith (HoldsViaSome @Surjective) (a.principalProjection q).left :=
    twoFiberProductFst_isRepresentableWith_gen (StackOver.twoFibreProductSnd q a.classifying).left
      (schemeStackMap U.π.left) (fun _ => inferInstance) (fun _ => inferInstance)
      (schemeStackMap_of_stableUnderBaseChange (@Surjective) U.π.left U.isTorsor.isSurjective)
  exact dmEffectiveOfLiftAtlas (a.principalProjection q).left hP hZ
    ⟨h.1, h.2.1, fun T t => ⟨(h.2.2 T t).choose, trivial⟩⟩ l he hs

end HodgeAtoms

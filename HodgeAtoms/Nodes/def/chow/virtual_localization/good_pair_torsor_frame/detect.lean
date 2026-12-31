module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.dm_kernel_pair_arrow_equation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_hom_descent
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.coinduced_homology
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.homology_compare.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {r : ℕ} {i d : ℤ}
  {Q : StackOver (Spec (CommRingCat.of k))}
  (a : EdidinGrahamStablePair (K := k) r i d)
  (q : StackOver.Hom Q (quotientStackOver
    (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))))

/-- Maps to a quasi-coherent complex descend uniquely along the principal cover if they
satisfy the kernel pair equation. -/
theorem goodPairPrincipalProjection_descendHom
    (hP : IsDeligneMumford (a.principalCover q).X) (hZ : IsDeligneMumford (a.mixed q).X)
    (E K : DerivedCategory (DifferentialStackModules (a.mixed q).X))
    (hK : IsDmSmallQcoh hZ K) :
    let t := (a.principalProjection q).left
    let L := dmStackDerivedPullback t hZ hP
    Function.Injective (fun f : E ⟶ K => L.map f) ∧
      ∀ j : L.obj E ⟶ L.obj K, (∃ f : E ⟶ K, L.map f = j) ↔ DmKernelPairArrowEquation t hP hZ j := by
  let G := (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))).X
  obtain ⟨_, _, _, e, _, p, cart⟩ := goodPairPrincipalCoverClassified G a.pair.quotient
    q a.pair.torsorObject a.classifying a.classifies
  let z : StackOver.Hom (a.mixed q) (quotientStackOver G
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))) :=
    @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of k)))) _ _ _ _
      (StackOver.twoFibreProductFst q a.classifying) q
  exact torusTorsorDerivedHomDescent r (a.principalProjection q) hP hZ E K hK z e p cart

/-- The principal cover detects morphisms to a truncated complex with quasi-coherent truncation. -/
theorem goodPairPrincipalProjection_truncated_injective
    (hP : IsDeligneMumford (a.principalCover q).X) (hZ : IsDeligneMumford (a.mixed q).X)
    (E K : DerivedCategory (DifferentialStackModules (a.mixed q).X))
    (hK : IsDmSmallQcoh hZ ((DerivedCategory.TStructure.t.truncGE (-1)).obj K)) :
    Function.Injective (fun f : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj K =>
      dmTruncatedPullback (a.principalProjection q).left hZ hP f) := by
  let G := Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))
  let U := a.pair.torsorObject
  have : SmoothOfRelativeDimension r G.hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
  have : IsFppfGTorsor (G := G) U.π := U.isTorsor
  have : SmoothOfRelativeDimension r U.π.left :=
    fppfTorsor_smoothOfRelativeDimension (G := G) U.π
  have baseChange (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      (h : P U.π.left) : IsRepresentableWith (HoldsViaSome P) (a.principalProjection q).left :=
    twoFiberProductFst_isRepresentableWith_gen (StackOver.twoFibreProductSnd q a.classifying).left
      (schemeStackMap U.π.left) (fun _ => inferInstance) (fun _ => inferInstance)
      (schemeStackMap_of_stableUnderBaseChange P U.π.left h)
  let t := (a.principalProjection q).left
  let A := (DerivedCategory.TStructure.t.truncGE (-1)).obj K
  let L := dmStackDerivedPullback t hZ hP
  obtain ⟨ha, hl, hr⟩ := dmModulePullback_exact_of_flat t hZ hP
    (baseChange (@Flat) (by infer_instance))
  have ge : (L.obj A).IsGE (-1) := by
    refine (DerivedCategory.isGE_iff _ _).mpr fun n hn => ?_
    obtain ⟨e⟩ := dmDerivedPullback_homologyIso t hZ hP hl hr n
    exact (Functor.map_isZero (dmModulePullback t hZ hP)
      (DerivedCategory.isZero_of_isGE A (-1) n hn)).of_iso (e.app A).symm
  intro f g h
  apply (goodPairPrincipalProjection_descendHom a q hP hZ E A hK).1
  change L.map f = L.map g
  rw [← cancel_mono ((DerivedCategory.TStructure.t.truncGEπ (-1)).app (L.obj A))]
  exact (dmTruncatedPullback_comp_map_truncGEπ t hZ hP f).symm.trans
    ((congrArg (· ≫ _) h).trans (dmTruncatedPullback_comp_map_truncGEπ t hZ hP g))

end HodgeAtoms

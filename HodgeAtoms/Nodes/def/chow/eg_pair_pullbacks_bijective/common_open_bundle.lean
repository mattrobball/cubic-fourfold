module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.associated_bundle_points
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.common_space_chain
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.open_complement_fibre
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.torsor_pair
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.scheme_bundle_pullback

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Factors `a.commonFst b q : a.common b q ⟶ a.mixed q` through the open complement of a closed
substack `Z₀` inside the geometric vector bundle `E_b` over `a.mixed q` associated to `b.pair`,
providing mutual quasi-inverses between `a.common b q` and `E_b \ Z₀`, together with the scheme
trivialization data `covE` and `Z_Ba` needed to bound the dimension of `Z₀`. -/
@[blueprint "eg_pair_common_open_bundle"]
theorem commonOpenBundle_exists
    {K : Type u} [Field K] {t : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of K))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K))))))
    (a b : EdidinGrahamStablePair (K := K) t v d)
    (hMa : IsSeparatedDMFiniteType (a.mixed q)) :
    let S := Spec (CommRingCat.of K)
    let I := ULift.{u} (Fin b.pair.dimension)
    let V_b := Over.mk ((AffineSpace I S) ↘ S)
    letI := a.pair.action
    letI := b.pair.action
    ∃ (ℱ : FiniteLocallyFreeSheaf a.pair.quotient.left)
      (covE : Limits.pullback a.pair.openTorsor.E.hom V_b.hom ⟶
        ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
          ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).left)
      (Z_Ba : Set ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
          ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).left)
      (ℳ : StackFiniteLocallyFreeModule (a.mixed q).X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection (a.mixed q).X hMa.1 b.pair.dimension ℳ)
      (toE_Ba : StackInGroupoids.Hom (bundleTotalSpace hMa.1 bundle).X
        (schemeStack ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
          ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).left))
      (Z₀ : ClosedSubstack (bundleTotalSpace hMa.1 bundle).X)
      (e : StackOver.Hom (a.common b q) (Z₀.openComplement (bundleTotalSpace hMa.1 bundle)).1)
      (eInv : StackOver.Hom (Z₀.openComplement (bundleTotalSpace hMa.1 bundle)).1 (a.common b q)),
      IsPullback covE (Limits.pullback.fst a.pair.openTorsor.E.hom V_b.hom)
        ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
          ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom
        a.pair.openTorsor.π.left ∧
      IsClosed Z_Ba ∧
      covE.base ⁻¹' Z_Ba =
        (Limits.pullback.snd a.pair.openTorsor.E.hom V_b.hom).base ⁻¹'
          (Set.range b.pair.openTorsor.eps.left)ᶜ ∧
      toE_Ba.vcomp (schemeStackMap ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
          ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom) =
        (bundleProj hMa.1 bundle).left.vcomp (StackOver.twoFibreProductSnd q a.classifying).left ∧
      (∀ (T : Scheme.{u})
          (y : (bundleTotalSpace hMa.1 bundle).X.toSchPseudofunctor.obj ⟨op T⟩),
        Z₀.objects.prop ⟨op T⟩ y →
          Set.range ((toE_Ba.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ Z_Ba) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.common b q).X.toSchPseudofunctor)
          (G := (a.common b q).X.toSchPseudofunctor))
        (e.left.vcomp eInv.left)
        (Pseudofunctor.StrongTrans.id (a.common b q).X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (Z₀.openComplement (bundleTotalSpace hMa.1 bundle)).1.X.toSchPseudofunctor)
          (G := (Z₀.openComplement (bundleTotalSpace hMa.1 bundle)).1.X.toSchPseudofunctor))
        (eInv.left.vcomp e.left)
        (Pseudofunctor.StrongTrans.id
          (Z₀.openComplement (bundleTotalSpace hMa.1 bundle)).1.X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.common b q).X.toSchPseudofunctor)
          (G := (a.mixed q).X.toSchPseudofunctor))
        (e.left.vcomp ((Z₀.openComplement (bundleTotalSpace hMa.1 bundle)).2.left.vcomp
          (bundleProj hMa.1 bundle).left))
        (a.commonFst b q).left) ∧
      (∀ (htoE : toE_Ba.vcomp (schemeStackMap ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
            ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom) =
          (bundleProj hMa.1 bundle).left.vcomp (StackOver.twoFibreProductSnd q a.classifying).left)
          (c : Scheme.{u}ᵒᵖ),
        ((twoFibreProductLift.{u, u + 1} (StackOver.twoFibreProductSnd q a.classifying).left
          (schemeStackMap ((MorphismProperty.Over.forget _ _ a.pair.quotient.left).obj
            ((totalSpaceScheme a.pair.quotient.left).obj ℱ)).hom)
          (bundleProj hMa.1 bundle).left toE_Ba (eqToIso htoE.symm)).app ⟨c⟩).toFunctor.IsEquivalence) := by
  intro S I V_b
  let _ := a.pair.action
  let _ := b.pair.action
  obtain ⟨ℱ, covE, Z, hrank, hsq, hZ, hpre, hbij⟩ :=
    associatedVectorBundle_openComplement a.pair b.pair
  obtain ⟨ℳ, bundle, toE, Z₀, hcomm, hsub, hopen, hL⟩ :=
    schemeFiniteLocallyFree_pullbackBundle (a.mixed q) hMa.1 a.pair.quotient.left
      (StackOver.twoFibreProductSnd q a.classifying).left b.pair.dimension ℱ hrank Z hZ
  obtain ⟨mA⟩ := a.classifies
  obtain ⟨mB⟩ := b.classifies
  have hW := exists_twoFiber_torsorPair_overEquiv a.pair.torsorObject b.pair.torsorObject
    b.pair.openTorsor.eps a.classifying.left b.classifying.left mA mB covE Z hZ hbij
  have hU := exists_openComplement_overEquiv (bundleTotalSpace hMa.1 bundle) Z₀
    (StackOver.twoFibreProductSnd q a.classifying).left _ (bundleProj hMa.1 bundle).left toE
    (eqToIso hcomm.symm) (fun ⟨c⟩ => hL hcomm c) ⟨Zᶜ, hZ.isOpen_compl⟩ hopen
  let j := (Z₀.openComplement (bundleTotalSpace hMa.1 bundle)).2
  let π := bundleProj hMa.1 bundle
  obtain ⟨e, eInv, h1, h2, h3⟩ := exists_overHom_of_overEquiv (P := a.common b q)
    (CategoryStruct.comp
      (X := ((Z₀.openComplement (bundleTotalSpace hMa.1 bundle)).1).toOver)
      (Y := (bundleTotalSpace hMa.1 bundle).toOver) (Z := (a.mixed q).toOver) j π)
    (a.commonFst b q)
    (twoFiber_common_overEquiv q.left a.classifying.left b.classifying.left _
      (j.left.vcomp π.left) hW hU)
  exact ⟨ℱ, covE, Z, ℳ, bundle, toE, Z₀, e, eInv, hsq, hZ, hpre, hcomm, hsub, h1, h2, h3, hL⟩

end HodgeAtoms.Stack

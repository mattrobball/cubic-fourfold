module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
import HodgeAtoms.Nodes.«def».chow.refined_gysin_two_iso_helpers.q
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.virtual_pullback_flat_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.specialization_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport along 2-isomorphisms of the two arrows in the base-change square:
the proper comparison map between the two 2-fibre products is 2-isomorphic to
the lift of the defining 2-cell of the first product transported along the two
given 2-isomorphisms, compatibly with both projections, and it intertwines the
two refined Gysin maps in every degree. -/
@[blueprint "refined_gysin_two_iso"]
theorem refinedGysin_twoIso {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z)
    (i i' : StackOver.Hom Y' Y) (g g' : StackOver.Hom Z Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi' : IsStackRegularClosedImmersionOfCodimension d i'.left)
    (α :
      let f : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := i.left
      let f' : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := i'.left
      f ≅ f')
    (β :
      let f : Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
      let f' : Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g'.left
      f ≅ f') :
    let W := StackOver.twoFibreProduct g i
    let W' := StackOver.twoFibreProduct g' i'
    let hW := twoFibreProduct_dmFiniteType hY' hY hZ i g
    let hW' := twoFibreProduct_dmFiniteType hY' hY hZ i' g'
    let θ : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left ≫ g'.left ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left ≫ i'.left :=
      (Bicategory.whiskerLeftIso
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left) β).symm.trans
        ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left i.left).trans
          (Bicategory.whiskerLeftIso
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) α))
    ∃ (q : StackOver.Hom W W') (hq : IsProperMorphismDMStacks hW hW' q),
      (let qL : W.X.toSchPseudofunctor ⟶ W'.X.toSchPseudofunctor := q.left
       Nonempty (qL ≅ TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g'.left i'.left
         (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left)
         (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) θ)) ∧
      IsTwoCartesian q.left (StackOver.twoFibreProductFst g i).left
        (StackOver.twoFibreProductFst g' i').left
        (𝟙 Z.X.toSchPseudofunctor) ∧
      IsTwoCartesian q.left (StackOver.twoFibreProductSnd g i).left
        (StackOver.twoFibreProductSnd g' i').left
        (𝟙 Y'.X.toSchPseudofunctor) ∧
      ∀ (a : ℤ),
        (chowProperPushforward K (a - (d : ℤ)) hW hW' q hq).comp
            (refinedGysin hY' hY hZ i g d hi a) =
          refinedGysin hY' hY hZ i' g' d hi' a := by
  classical
  obtain ⟨F, hF⟩ := refinedGysin_eq_gysin hY' hY hZ i g d hi
  obtain ⟨F', hF'⟩ := refinedGysin_eq_gysin hY' hY hZ i' g' d hi'
  let W := StackOver.twoFibreProduct g i
  let W' := StackOver.twoFibreProduct g' i'
  let hW : IsSeparatedDMFiniteType W := twoFibreProduct_dmFiniteType hY' hY hZ i g
  let hW' : IsSeparatedDMFiniteType W' := twoFibreProduct_dmFiniteType hY' hY hZ i' g'
  let θ : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left ≫ g'.left ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left ≫ i'.left :=
    (Bicategory.whiskerLeftIso
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left) β).symm.trans
      ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left i.left).trans
        (Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) α))
  obtain ⟨q, hqeq, hlift, hsqZ, hsqY⟩ :=
    refinedGysin_twoIso_q hY' hY hZ i i' g g' α β
  obtain ⟨hq, hqflat, hqn⟩ := equiv_isProper_flat_pureDimensionZero hW hW' q hqeq
  refine ⟨q, hq, hlift, hsqZ, hsqY, ?_⟩
  let idZ : StackOver.Hom Z Z := (𝟙 (StackOver.toOver Z) : StackOver.Hom Z Z)
  obtain ⟨hidZflat, hidZpure, hidZpull⟩ := rationalChowFlatPullback_id Z hZ
  have hsqZ' : IsTwoCartesian q.left (StackOver.twoFibreProductFst g i).left
      (StackOver.twoFibreProductFst g' i').left idZ.left := hsqZ
  have hsqY' : IsTwoCartesian q.left (StackOver.twoFibreProductSnd g i).left
      (StackOver.twoFibreProductSnd g' i').left (𝟙 Y'.X.toSchPseudofunctor) := hsqY
  obtain ⟨m, hmpar, hmsq, hm, hmn⟩ :=
    exists_deformation_baseChange_flat idZ q hsqZ' F'.deformation F.deformation
      hZ hZ F'.deformationFinite F.deformationFinite hidZflat hidZpure
  obtain ⟨c, hc⟩ := exists_zero_fibre_map F'.deformation F.deformation m hmpar
  obtain ⟨hcflat, hcn⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hc) hm hmn
  have hspec := fun (k : ℤ) (x : rationalChowGroup Z.X k) =>
    stackDeformationSpecialization_flatPullback_of_isTwoCartesian
      idZ F'.deformation F.deformation hZ hZ F'.deformationFinite F.deformationFinite
      F'.parameterFlat F.parameterFlat F'.openFlat F'.openDim F.openFlat F.openDim
      hidZflat 0 hidZpure F'.coneFinite F.coneFinite m hmpar hmsq hm hmn
      c hc hcflat hcn k x
  have hα : Nonempty (@Iso (Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory i.left i'.left) := ⟨α⟩
  have hβ : Nonempty (@Iso (Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory g.left (idZ.left.vcomp g'.left)) :=
    ⟨β ≪≫ (Bicategory.leftUnitor (B := TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
      (show Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g'.left)).symm⟩
  obtain ⟨u, hu, hue⟩ := exists_bundle_comparison hY' hY hZ i' i hα g' d idZ g hβ F' F q hsqZ'
    m hmpar hmsq c hc
  have hv := normalConeBundleVirtualPullback_flatPullback_of_isTwoCartesian
    (K := K) (W := W') (Z := Z) (W₁ := W) (Z₁ := Z)
    (w := StackOver.twoFibreProductFst g' i')
    (w₁ := StackOver.twoFibreProductFst g i)
    (hW := hW') (hW₁ := hW) (hZ := hZ) (hZ₁ := hZ)
    d (F'.toNormalConeEmbeddingInBundle) (F.toNormalConeEmbeddingInBundle)
    idZ hidZflat 0 hidZpure q hqflat hqn hsqZ' c hcflat hcn hspec u hu hue
  intro a
  apply LinearMap.ext
  intro x
  change chowProperPushforward K (a - (d : ℤ)) hW hW' q hq
      (refinedGysin hY' hY hZ i g d hi a x) =
    refinedGysin hY' hY hZ i' g' d hi' a x
  have hvx := LinearMap.congr_fun (hv a) x
  simp only [LinearMap.comp_apply] at hvx
  have hidx : rationalChowFlatPullback hZ hZ idZ hidZflat 0 hidZpure a x =
      rationalChowReindex (Int.add_zero a).symm x :=
    rationalChowFlatPullback_id_eq_reindex hZ hidZflat hidZpure a x
  rw [hidx] at hvx
  rw [← hF (a + ((0 : ℕ) : ℤ))] at hvx
  let h' : a - (d : ℤ) = a + ((0 : ℕ) : ℤ) - (d : ℤ) := by omega
  have hre := refinedGysin_reindex hY' hY hZ i g d hi
    (m := a) (n := a + ((0 : ℕ) : ℤ)) (Int.add_zero a).symm h' x
  rw [hre] at hvx
  have hback := congrArg
    (fun y => rationalChowReindex (X := W.X) h'.symm y) hvx
  rw [rationalChowReindex_trans_apply h' h'.symm
    (refinedGysin hY' hY hZ i g d hi a x)] at hback
  rw [rationalChowReindex_trans_apply _ h'.symm
    (rationalChowFlatPullback hW hW' q hqflat 0 hqn (a - (d : ℤ))
      (normalConeBundleVirtualPullback F'.toNormalConeEmbeddingInBundle hZ a x))] at hback
  rw [rationalChowReindex_eq_proof _ rfl (refinedGysin hY' hY hZ i g d hi a x)] at hback
  rw [rationalChowReindex_rfl] at hback
  rw [rationalChowReindex_eq_proof _ (Int.add_zero (a - (d : ℤ)))
    (rationalChowFlatPullback hW hW' q hqflat 0 hqn (a - (d : ℤ))
      (normalConeBundleVirtualPullback F'.toNormalConeEmbeddingInBundle hZ a x))] at hback
  have hgoal := congrArg
    (fun y => chowProperPushforward K (a - (d : ℤ)) hW hW' q hq y) hback
  have hpush := chowProperPushforward_flatPullback_of_equiv
    (K := K) (hX := hW) (hY := hW') q hqeq hq hqflat hqn (a - (d : ℤ))
    (normalConeBundleVirtualPullback F'.toNormalConeEmbeddingInBundle hZ a x)
  have hfin := hgoal.trans hpush
  rw [hF' a]
  exact hfin

end HodgeAtoms.Stack

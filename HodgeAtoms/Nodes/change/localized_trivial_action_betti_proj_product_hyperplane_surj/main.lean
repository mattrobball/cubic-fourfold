module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_equiv.open_complement_hom_P1
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_equiv.p1_to_trivial_bundle
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a separated finite-type DM stack `X` over a field `K`, the open complement of the
hyperplane in `P^{n+1} × X` is fibrewise equivalent over `X` to the total space of a
rank-`n+1` vector bundle, compatibly with the projection to `X`. -/
theorem exists_openComplement_equiv_trivialBundle
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X) (n : ℕ) :
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
    let q := StackOver.twoFibreProductSnd
      (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
    let H := projProductHyperplane K n X
    let U := (H.openComplement P).1
    ∃ (E : StackFiniteLocallyFreeModule X.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 (n + 1) E)
      (e : StackOver.Hom U (bundleTotalSpace hX.1 bundle)),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e.left.vcomp (bundleProj hX.1 bundle).left)
        ((H.openComplement P).2.left.vcomp q.left)) := by
  intro P q H U
  let B : Scheme.{u} := Spec (CommRingCat.of K)
  let Proj := AlgebraicGeometry.ProjectiveSpace (n + 1) K
  let r : Proj ⟶ B := AlgebraicGeometry.ProjectiveSpace.toSpec (n + 1) K
  let Ω : Proj.Opens := AlgebraicGeometry.ProjectiveSpace.U (n + 1) K (Fin.last (n + 1))
  let ΩStack : StackOver B :=
    ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩
  let P1 := StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL ΩStack)
  obtain ⟨e1, he1, ⟨i1⟩⟩ := exists_openComplement_hom_P1 X hX n
  obtain ⟨E, bundle, ψ, hψ, ⟨i2⟩⟩ := exists_P1_to_trivialBundle X hX n
  let η : U.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (H.openComplement P).2.left.vcomp q.left
  let f := e1.left.vcomp ψ.left
  have hAssoc : f.vcomp (bundleProj hX.1 bundle).left =
      e1.left.vcomp (ψ.left.vcomp (bundleProj hX.1 bundle).left) :=
    strongTrans_vcomp_assoc.{u} e1.left ψ.left (bundleProj hX.1 bundle).left
  let iTop : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (f.vcomp (bundleProj hX.1 bundle).left) η :=
    eqToIso hAssoc ≪≫
      Bicategory.whiskerLeftIso (a := U.X.toSchPseudofunctor)
        (b := P1.X.toSchPseudofunctor) (c := X.X.toSchPseudofunctor)
        e1.left i2 ≪≫ i1
  have hfib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := U.X) (Y := (bundleTotalSpace hX.1 bundle).X) f :=
    StackInGroupoids.Hom.IsFiberwiseEquiv.comp
      (X := U.X) (Y := P1.X) (Z := (bundleTotalSpace hX.1 bundle).X)
      (hf := he1) (hg := hψ)
  let V := bundleTotalSpace hX.1 bundle
  let hVbase : V.toBase = (bundleProj hX.1 bundle).left.vcomp X.toBase :=
    (Over.w (bundleProj hX.1 bundle)).symm
  let hAssocBase : f.vcomp ((bundleProj hX.1 bundle).left.vcomp X.toBase) =
      (f.vcomp (bundleProj hX.1 bundle).left).vcomp X.toBase :=
    (strongTrans_vcomp_assoc.{u} f (bundleProj hX.1 bundle).left X.toBase).symm
  have hUbase : (η.vcomp X.toBase) = U.toBase := by
    dsimp only [η]
    have h1 := strongTrans_vcomp_assoc.{u} (H.openComplement P).2.left q.left X.toBase
    have h2 : q.left.vcomp X.toBase = P.toBase := Over.w q
    have h3 : (H.openComplement P).2.left.vcomp P.toBase = U.toBase :=
      Over.w (H.openComplement P).2
    exact h1.trans ((congrArg (fun t => (H.openComplement P).2.left.vcomp t) h2).trans h3)
  let iBase : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.X.toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
      (f.vcomp V.toBase) U.toBase :=
    eqToIso (congrArg (fun t => f.vcomp t) hVbase) ≪≫
      eqToIso hAssocBase ≪≫
      Bicategory.whiskerRightIso (a := U.X.toSchPseudofunctor)
        (b := X.X.toSchPseudofunctor) (c := (schemeStack B).toSchPseudofunctor) iTop X.toBase ≪≫
      eqToIso hUbase
  let e : StackOver.Hom U V :=
    Over.homMk (U := StackOver.toOver U) (V := StackOver.toOver V) f
      (HodgeAtoms.hom_schemeStack_eq_of_iso iBase)
  refine ⟨E, bundle, e, ?_, ?_⟩
  · change StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := U.X) (Y := (bundleTotalSpace hX.1 bundle).X) f
    exact hfib
  · refine ⟨?iso⟩
    change @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (f.vcomp (bundleProj hX.1 bundle).left) η
    exact iTop

/-- Flat pullback from `X` to the open complement of the hyperplane in `P^{n+1} × X` is
surjective in every shifted degree. -/
theorem projProductHyperplanePullbackSurj_holds
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X) (n : ℕ) :
    projProductHyperplanePullbackSurj K X hX n := by
  rw [projProductHyperplanePullbackSurj_def]
  intro P q H hP hH hU uX hj qfp hu huFlat huDim k' y
  let U : StackOver (Spec (CommRingCat.of K)) := (H.openComplement P).1
  obtain ⟨E, bundle, e, he, ⟨iTop⟩⟩ :=
    exists_openComplement_equiv_trivialBundle X hX n
  let η : U.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (H.openComplement P).2.left.vcomp q.left
  let V : StackOver (Spec (CommRingCat.of K)) := bundleTotalSpace hX.1 bundle
  have hV : IsSeparatedDMFiniteType V :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX (n + 1) E bundle
  have hproj := bundleProjection_flatPureRelativeDimension_overBase X hX (n + 1) E bundle
  have hfFlat : IsFlatMorphismDMStacks (bundleProj hX.1 bundle).left := hproj.1
  have hfDim : IsPureRelativeDimensionDMStacks (bundleProj hX.1 bundle).left (n + 1) := hproj.2
  have hsurjV : ∀ d : ℤ, Function.Surjective
      (rationalChowFlatPullback hV hX (bundleProj hX.1 bundle) hfFlat (n + 1) hfDim d) := by
    intro d
    have hbij := rationalChowVectorBundleHomotopy X hX (n + 1) E bundle hV hfFlat hfDim d
    exact hbij.surjective
  let hProp := equiv_isProper_flat_pureDimensionZero hU hV e he
  have heProper : IsProperMorphismDMStacks hU hV e := hProp.1
  have heFlat : IsFlatMorphismDMStacks e.left := hProp.2.1
  have hePure : IsPureRelativeDimensionDMStacks e.left 0 := hProp.2.2
  have heEquiv : ∀ S : Scheme.{u}, (e.left.app ⟨op S⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he
  have hinj : ∀ d : ℤ,
      Function.Injective (chowProperPushforward K d hU hV e heProper) := by
    intro d a b hab
    have ha := rationalChowFlatPullback_comp_pushforward_of_isEquivalence
      hU hV e heEquiv heProper heFlat hePure d a
    have hb := rationalChowFlatPullback_comp_pushforward_of_isEquivalence
      hU hV e heEquiv heProper heFlat hePure d b
    calc a = rationalChowReindex (X := U.X) (Int.add_zero d)
            (rationalChowFlatPullback hU hV e heFlat 0 hePure d
              (chowProperPushforward K d hU hV e heProper a)) := ha.symm
      _ = rationalChowReindex (X := U.X) (Int.add_zero d)
            (rationalChowFlatPullback hU hV e heFlat 0 hePure d
              (chowProperPushforward K d hU hV e heProper b)) := by rw [hab]
      _ = b := hb
  have hsurjG : ∀ d : ℤ, Function.Surjective
      (rationalChowFlatPullback hU hX uX huFlat (n + 1) huDim d) := by
    intro d
    have hcell : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e.left.vcomp (bundleProj hX.1 bundle).left) uX.left) := by
      refine ⟨?iso⟩
      change @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e.left.vcomp (bundleProj hX.1 bundle).left) η
      exact iTop
    intro y
    obtain ⟨a, ha⟩ := hsurjV d
      (chowProperPushforward K (d + ((n + 1 : ℕ) : ℤ)) hU hV e heProper y)
    refine ⟨a, ?_⟩
    have hEq := rationalChowFlatPullback_eq_pushforward_of_equiv hU hV hX
      e he heProper (bundleProj hX.1 bundle) uX hcell
      hfFlat huFlat (n + 1) hfDim huDim d a
    have hEq' : chowProperPushforward K (d + ((n + 1 : ℕ) : ℤ)) hU hV e heProper
          (rationalChowFlatPullback hU hX uX huFlat (n + 1) huDim d a) =
        chowProperPushforward K (d + ((n + 1 : ℕ) : ℤ)) hU hV e heProper y := by
      rw [← hEq, ha]
    exact hinj (d + ((n + 1 : ℕ) : ℤ)) hEq'
  exact hsurjG k' y

end HodgeAtoms.Stack

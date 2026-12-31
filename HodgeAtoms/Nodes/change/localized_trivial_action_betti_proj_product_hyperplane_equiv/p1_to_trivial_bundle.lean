module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_open_affine
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.space_rep_equivalence

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A fiberwise equivalence gives an equivalence on every test scheme (in the raw
`LocallyDiscrete` indexing). -/
lemma app_isEquiv_of_fiberwiseEquiv
    {S : Scheme.{u}} {A B0 : StackOver S}
    {f : StackInGroupoids.Hom A.X B0.X}
    (hf : f.IsFiberwiseEquiv) :
    ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (f.app T).toFunctor.IsEquivalence := by
  intro T
  cases T with
  | mk a =>
    cases a with
    | op S' => exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff f).mp hf S'

/-- A fiberwise equivalence on every raw test scheme is a fiberwise equivalence. -/
lemma fiberwiseEquiv_of_app_isEquiv
    {S : Scheme.{u}} {A B0 : StackOver S}
    {f : StackInGroupoids.Hom A.X B0.X}
    (h : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (f.app T).toFunctor.IsEquivalence) :
    f.IsFiberwiseEquiv :=
  (StackInGroupoids.Hom.isFiberwiseEquiv_iff f).mpr (fun S' => h ⟨op S'⟩)

/-- Changing the first factor of a 2-fibre product along an equality of stacks preserves
fibrewise equivalence and compatibility with the second projection. -/
lemma transport_stackOver_product
    {S : Scheme.{u}} {A B0 : StackOver S} (h : A = B0)
    {U0 : SchPseudofunctor.{u}} {X0 : StackOver S}
    {η : U0.StrongTrans X0.X.toSchPseudofunctor}
    (f0 : U0.StrongTrans
      (StackOver.twoFibreProduct (toBaseHomL A) (toBaseHomL X0)).X.toSchPseudofunctor)
    (hf0 : ∀ T, (f0.app T).toFunctor.IsEquivalence)
    (i0 : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U0) (G := X0.X.toSchPseudofunctor))
      (f0.vcomp (StackOver.twoFibreProductSnd (toBaseHomL A) (toBaseHomL X0)).left)
      η)) :
    ∃ f1 : U0.StrongTrans
      (StackOver.twoFibreProduct (toBaseHomL B0) (toBaseHomL X0)).X.toSchPseudofunctor,
      (∀ T, (f1.app T).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U0) (G := X0.X.toSchPseudofunctor))
        (f1.vcomp (StackOver.twoFibreProductSnd (toBaseHomL B0) (toBaseHomL X0)).left)
        η) := by
  cases h
  exact ⟨f0, hf0, i0⟩

/-- From `X × Ω` (with `Ω` the last affine chart of `P^{n+1}`) to the total space of a trivial
rank-`n+1` vector bundle over `X`, compatibly with the projections to `X`. -/
theorem exists_P1_to_trivialBundle
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X) (n : ℕ) :
    let B : Scheme.{u} := Spec (CommRingCat.of K)
    let Proj := AlgebraicGeometry.ProjectiveSpace (n + 1) K
    let r : Proj ⟶ B := AlgebraicGeometry.ProjectiveSpace.toSpec (n + 1) K
    let Ω : Proj.Opens := AlgebraicGeometry.ProjectiveSpace.U (n + 1) K (Fin.last (n + 1))
    let ΩStack : StackOver B :=
      ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩
    let P1 := StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL ΩStack)
    ∃ (E : StackFiniteLocallyFreeModule X.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 (n + 1) E)
      (ψ : StackOver.Hom P1 (bundleTotalSpace hX.1 bundle)),
      ψ.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (ψ.left.vcomp (bundleProj hX.1 bundle).left)
        (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left) := by
  intro B Proj r Ω ΩStack P1
  classical
  let chartIso := projectiveSpaceChartOpenIso (n + 1) K (Fin.last (n + 1))
  have hchart : chartIso.hom ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin (n + 1)) K)) =
      Ω.ι ≫ r :=
    projectiveSpaceChartOpenIso_hom_comp_toSpec (n := n + 1) K (Fin.last (n + 1))
  let κ : (schemeStack Ω.toScheme).toSchPseudofunctor ⟶
      (schemeStack (Spec (CommRingCat.of (MvPolynomial (Fin (n + 1)) K)))).toSchPseudofunctor :=
    schemeStackMap chartIso.hom
  let A0 : StackOver B :=
    ⟨schemeStack (Spec (CommRingCat.of (MvPolynomial (Fin (n + 1)) K))),
      schemeStackMap (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (Fin (n + 1)) K)))⟩
  have hbaseEΩ : κ.vcomp A0.toBase = ΩStack.toBase := by
    have h := schemeStackMap_comp_eq chartIso.hom
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin (n + 1)) K)))
    rw [hchart] at h
    exact h.symm
  let eΩ : StackOver.Hom ΩStack A0 :=
    Over.homMk (U := StackOver.toOver ΩStack) (V := StackOver.toOver A0) κ
      (HodgeAtoms.hom_schemeStack_eq_of_iso (eqToIso hbaseEΩ))
  have heΩ : eΩ.left.IsFiberwiseEquiv := by
    change StackInGroupoids.Hom.IsFiberwiseEquiv (X := ΩStack.X) (Y := A0.X) κ
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff κ).mpr ?_
    intro S'
    exact schemeStackMap_isEquivalence chartIso.hom ⟨op S'⟩
  let P2 := StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL A0)
  let P3' := StackOver.twoFibreProduct (toBaseHomL A0) (toBaseHomL X)
  obtain ⟨ψ12, hψ12, ⟨i12⟩, _⟩ :=
    exists_twoFibreProduct_replace_snd (S := B) (X := X) (Y := ΩStack) (Y' := A0) eΩ heΩ
  obtain ⟨eS, heS, ⟨_⟩, ⟨iSsnd⟩⟩ :=
    exists_twoFibreProduct_swap (S := B) X A0
  let sndP3' : P3'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd (toBaseHomL A0) (toBaseHomL X)).left
  let f0 := ψ12.left.vcomp eS.left
  have hf0 : ∀ T, (f0.app T).toFunctor.IsEquivalence := by
    have h12 : ∀ T, (ψ12.left.app T).toFunctor.IsEquivalence :=
      app_isEquiv_of_fiberwiseEquiv hψ12
    have hS : ∀ T, (eS.left.app T).toFunctor.IsEquivalence :=
      app_isEquiv_of_fiberwiseEquiv heS
    intro T
    have h1 : (ψ12.left.app T).toFunctor.IsEquivalence := h12 T
    have h2 : (eS.left.app T).toFunctor.IsEquivalence := hS T
    exact inferInstanceAs ((ψ12.left.app T).toFunctor ⋙ (eS.left.app T).toFunctor).IsEquivalence
  have hiSsnd' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P2.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (eS.left.vcomp sndP3')
      (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL A0)).left := iSsnd
  have hi12' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (ψ12.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL A0)).left)
      (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left := i12
  have hAssoc0 : f0.vcomp sndP3' =
      ψ12.left.vcomp (eS.left.vcomp sndP3') :=
    strongTrans_vcomp_assoc.{u} ψ12.left eS.left sndP3'
  let i0 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (f0.vcomp sndP3')
      (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left :=
    eqToIso hAssoc0 ≪≫
      Bicategory.whiskerLeftIso (a := P1.X.toSchPseudofunctor)
        (b := P2.X.toSchPseudofunctor) (c := X.X.toSchPseudofunctor)
        ψ12.left hiSsnd' ≪≫ hi12'
  have hA : A0 = affineSpaceStack K (n + 1) := (affineSpaceStack_eq K (n + 1)).symm
  obtain ⟨f1, hf1, ⟨i1⟩⟩ :=
    transport_stackOver_product (S := B) hA (U0 := P1.X.toSchPseudofunctor)
      (X0 := X) (η := (StackOver.twoFibreProductFst
        (toBaseHomL X) (toBaseHomL ΩStack)).left) f0 hf0 ⟨i0⟩
  obtain ⟨E, bundle, e3, he3, h3eq⟩ :=
    exists_affineProduct_equiv_trivialVectorBundle K (n + 1) X hX.1
  let P3 := StackOver.twoFibreProduct (toBaseHomL (affineSpaceStack K (n + 1))) (toBaseHomL X)
  let sndP3 : P3.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd (toBaseHomL (affineSpaceStack K (n + 1))) (toBaseHomL X)).left
  have h3eq'' : e3.left.vcomp (bundleProj hX.1 bundle).left = sndP3 := h3eq
  have hi1' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (f1.vcomp sndP3)
      (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left := i1
  let V := bundleTotalSpace hX.1 bundle
  let f := f1.vcomp e3.left
  have hAssocChain : f.vcomp (bundleProj hX.1 bundle).left =
      f1.vcomp (e3.left.vcomp (bundleProj hX.1 bundle).left) :=
    strongTrans_vcomp_assoc.{u} f1 e3.left (bundleProj hX.1 bundle).left
  let iChain : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (f.vcomp (bundleProj hX.1 bundle).left)
      (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left :=
    eqToIso hAssocChain ≪≫
      Bicategory.whiskerLeftIso (a := P1.X.toSchPseudofunctor)
        (b := P3.X.toSchPseudofunctor) (c := X.X.toSchPseudofunctor)
        f1 (eqToIso h3eq'') ≪≫ hi1'
  have hffib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := P1.X) (Y := V.X) f :=
    StackInGroupoids.Hom.IsFiberwiseEquiv.comp
      (X := P1.X) (Y := P3.X) (Z := V.X)
      (hf := fiberwiseEquiv_of_app_isEquiv (A := P1) (B0 := P3) (f := f1) hf1)
      (hg := he3)
  let hP1base : P1.toBase = (StackOver.twoFibreProductFst
      (toBaseHomL X) (toBaseHomL ΩStack)).left.vcomp X.toBase := rfl
  let hVbase : V.toBase = (bundleProj hX.1 bundle).left.vcomp X.toBase :=
    (Over.w (bundleProj hX.1 bundle)).symm
  let hAssocBase : f.vcomp ((bundleProj hX.1 bundle).left.vcomp X.toBase) =
      (f.vcomp (bundleProj hX.1 bundle).left).vcomp X.toBase :=
    (strongTrans_vcomp_assoc.{u} f (bundleProj hX.1 bundle).left X.toBase).symm
  let iBase : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P1.X.toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
      (f.vcomp V.toBase) P1.toBase :=
    eqToIso (congrArg (fun t => f.vcomp t) hVbase) ≪≫
      eqToIso hAssocBase ≪≫
      Bicategory.whiskerRightIso (a := P1.X.toSchPseudofunctor)
        (b := X.X.toSchPseudofunctor) (c := (schemeStack B).toSchPseudofunctor) iChain X.toBase ≪≫
      eqToIso hP1base.symm
  let ψ : StackOver.Hom P1 V :=
    Over.homMk (U := StackOver.toOver P1) (V := StackOver.toOver V) f
      (HodgeAtoms.hom_schemeStack_eq_of_iso iBase)
  refine ⟨E, bundle, ψ, ?_, ?_⟩
  · change StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := P1.X) (Y := (bundleTotalSpace hX.1 bundle).X) f
    exact hffib
  · refine ⟨?iso⟩
    change @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (f.vcomp (bundleProj hX.1 bundle).left)
      (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left
    exact iChain

end HodgeAtoms.Stack

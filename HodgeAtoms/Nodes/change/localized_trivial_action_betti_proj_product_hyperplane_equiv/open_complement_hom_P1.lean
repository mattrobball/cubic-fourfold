module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_step
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_equiv.open_complement_equiv
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_equiv.open_complement_objects
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_equiv.p1_to_trivial_bundle
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A lift to the swapped 2-fibre product built from an equality of the second structure map
is an equivalence on every test scheme. -/
lemma lift_swap_app_isEquivalence
    {F G H0 : SchPseudofunctor.{u}}
    (α : F.StrongTrans H0) (β β' : G.StrongTrans H0) (h : β = β')
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β'
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} β α)
      (h ▸ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} β α).symm)).app T).toFunctor.IsEquivalence := by
  cases h
  exact TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} β α T

/-- Transport the structure isomorphism of a 2-fibre product along an equality of its second
structure map. -/
noncomputable def twoFiberProduct_snd_iso_fst_transport
    {F G H0 : SchPseudofunctor.{u}}
    (α : F.StrongTrans H0) (β β' : G.StrongTrans H0) (h : β = β') :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} β α) (G := H0))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α).vcomp α)
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} β α).vcomp β') :=
  h ▸ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} β α).symm

/-- The lifted swap is a fibrewise equivalence, stated with `twoFiberProduct_snd_iso_fst_transport`. -/
lemma lift_swap_app_isEquivalence_transport
    {F G H0 : SchPseudofunctor.{u}}
    (α : F.StrongTrans H0) (β β' : G.StrongTrans H0) (h : β = β') :
    ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} α β'
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} β α)
        (twoFiberProduct_snd_iso_fst_transport α β β' h)).app T).toFunctor.IsEquivalence := by
  intro T
  cases h
  exact TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} β α T

/-- The structure map of the projective space stack over a field is the scheme stack map. -/
lemma projStack_toBaseHomL_left {K : Type u} [Field K] (m : ℕ) :
    (toBaseHomL (projStack K m)).left =
      schemeStackMap (AlgebraicGeometry.ProjectiveSpace.toSpec m K) := by
  simpa only [projStack] using toBaseHomL_left (projStack K m)

/-- The structure map of the chart stack over a field is the scheme stack map. -/
lemma chartStack_toBaseHomL_left {B : Scheme.{u}} {Proj : Scheme.{u}} (r : Proj ⟶ B)
    (Ω : Proj.Opens) :
    (toBaseHomL ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩).left =
      schemeStackMap (Ω.ι ≫ r) := by
  simpa only using toBaseHomL_left ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩

/-- The structure map of a projective-space stack over a scheme is the scheme stack map. -/
lemma stackOverBaseHomL_left {B : Scheme.{u}} {Proj : Scheme.{u}} (r : Proj ⟶ B) :
    (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩).left =
      schemeStackMap r := by
  simpa only using toBaseHomL_left ⟨schemeStack Proj, schemeStackMap r⟩

/-- Membership in the open complement of the hyperplane is avoidance of the hyperplane on the
projective factor. -/
lemma projProduct_openComplement_iff
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (n : ℕ)
    (T : Scheme.{u})
    (z : (StackOver.twoFibreProduct (toBaseHomL (projStack K (n + 1)))
      (toBaseHomL X)).X.toSchPseudofunctor.obj ⟨op T⟩) :
    let Proj := AlgebraicGeometry.ProjectiveSpace (n + 1) K
    let Ω : Proj.Opens := AlgebraicGeometry.ProjectiveSpace.U (n + 1) K (Fin.last (n + 1))
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
    let H := projProductHyperplane K n X
    ((H.openComplementObjects P.X).prop ⟨op T⟩ z ↔
      Set.range (((StackOver.twoFibreProductFst
        (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)).left.app ⟨op T⟩).toFunctor.obj z).down.as.base
          ⊆ (Ω : Set Proj)) := by
  intro Proj Ω P H
  classical
  let W : ClosedSubstack (schemeStack Proj) :=
    Classical.choose (closedSubstack_of_isClosedImmersion
      (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
  have hW : ∀ (S : Scheme.{u}) (g : S ⟶ Proj),
      W.objects.prop ⟨op S⟩ ⟨⟨g⟩⟩ ↔
        ∃ h : S ⟶ AlgebraicGeometry.ProjectiveSpace n K,
          h ≫ AlgebraicGeometry.ProjectiveSpace.hyperplane n K = g :=
    Classical.choose_spec (closedSubstack_of_isClosedImmersion
      (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
  have hHdef : H = W.inverseImage
      (StackOver.twoFibreProductFst (toBaseHomL (projStack K (n + 1)))
        (toBaseHomL X)).left := by
    simpa only [H, W] using projProductHyperplane_def K n X
  rw [hHdef]
  exact openComplement_schemeHyperplane_iff n W hW _ T z

/-- Equal second structure maps give equivalent 2-fibre products, compatibly with the first
projection. -/
lemma exists_twoFiberProduct_equiv_of_hom_eq
    {B : Scheme.{u}} {X Y ΩS : StackOver B}
    (f : StackOver.Hom X Y) (g1 g2 : StackOver.Hom ΩS Y) (h : g1 = g2) :
    ∃ e : StackOver.Hom (StackOver.twoFibreProduct f g1) (StackOver.twoFibreProduct f g2),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct f g1).X.toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
        (e.left.vcomp (StackOver.twoFibreProductFst f g2).left)
        (StackOver.twoFibreProductFst f g1).left) := by
  cases h
  let P : StackOver B := StackOver.twoFibreProduct f g1
  let idHom : StackOver.Hom P P :=
    StackOver.Hom.mk' (Pseudofunctor.StrongTrans.id P.X.toSchPseudofunctor)
      (fun _ _ => rfl)
  refine ⟨idHom, ?_, ?_⟩
  · change StackInGroupoids.Hom.IsFiberwiseEquiv (X := P.X) (Y := P.X)
      (Pseudofunctor.StrongTrans.id P.X.toSchPseudofunctor)
    exact StackInGroupoids.Hom.isFiberwiseEquiv_id P.X
  · refine ⟨?_⟩
    change @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.id P.X.toSchPseudofunctor |>.vcomp
        (StackOver.twoFibreProductFst f g1).left)
      (StackOver.twoFibreProductFst f g1).left
    exact CategoryTheory.Pseudofunctor.StrongTrans.leftUnitor
      (StackOver.twoFibreProductFst f g1).left

/-- Variable consumer for the open-complement equivalence towards `X × Ω`. -/
lemma openComplement_hom_P1_consumer
    {B : Scheme.{u}} (E : StackOver B) (Z0 : ClosedSubstack E.X)
    (X : StackOver B) (Proj : Scheme.{u}) (r : Proj ⟶ B)
    (Ω : Proj.Opens)
    (p : E.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (hqbase : p.vcomp X.toBase = E.toBase)
    (hjbase : (Z0.openComplement E).2.left.vcomp E.toBase =
      (Z0.openComplement E).1.toBase)
    (h : ∃ G : StackInGroupoids.Hom (Z0.openComplement E).1.X
        (twoFibreProductStack (toBaseHomL X).left (schemeStackMap (Ω.ι ≫ r))),
      (∀ T, (G.app T).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z0.openComplement E).1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (G.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (toBaseHomL X).left
          (schemeStackMap (Ω.ι ≫ r))))
        ((Z0.openComplement E).2.left.vcomp p))) :
    let gX : X.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor :=
      (toBaseHomL X).left
    let T1 : StackInGroupoids.{u} :=
      twoFibreProductStack gX (schemeStackMap (Ω.ι ≫ r))
    let P1c : StackOver B :=
      { X := T1
        toBase := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          gX (schemeStackMap (Ω.ι ≫ r))).vcomp X.toBase }
    ∃ e1 : StackOver.Hom (Z0.openComplement E).1 P1c,
      e1.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z0.openComplement E).1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e1.left.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          gX (schemeStackMap (Ω.ι ≫ r))))
        ((Z0.openComplement E).2.left.vcomp p)) := by
  intro gX T1 P1c
  obtain ⟨G, hG, ⟨hGfst⟩⟩ := h
  let U := (Z0.openComplement E).1
  let j : U.X.toSchPseudofunctor ⟶ E.X.toSchPseudofunctor :=
    (Z0.openComplement E).2.left
  let G1 : U.X.toSchPseudofunctor ⟶ P1c.X.toSchPseudofunctor := G
  have hG1 : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (G1.app T).toFunctor.IsEquivalence := hG
  have hGfst1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (G1.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        gX (schemeStackMap (Ω.ι ≫ r))))
      (j.vcomp p) := hGfst
  have hP1base : P1c.toBase =
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        gX (schemeStackMap (Ω.ι ≫ r))).vcomp X.toBase := rfl
  have hAssocL : (G1.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        gX (schemeStackMap (Ω.ι ≫ r)))).vcomp X.toBase =
      G1.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        gX (schemeStackMap (Ω.ι ≫ r))).vcomp X.toBase) :=
    strongTrans_vcomp_assoc.{u} G1 _ X.toBase
  have hAssocR : (j.vcomp p).vcomp X.toBase = j.vcomp (p.vcomp X.toBase) :=
    strongTrans_vcomp_assoc.{u} j p X.toBase
  let iBase : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.X.toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
      (G1.vcomp P1c.toBase) U.toBase :=
    eqToIso (congrArg (fun t => G1.vcomp t) hP1base) ≪≫
      eqToIso hAssocL.symm ≪≫
      Bicategory.whiskerRightIso (a := U.X.toSchPseudofunctor)
        (b := X.X.toSchPseudofunctor) (c := (schemeStack B).toSchPseudofunctor)
        hGfst1 X.toBase ≪≫
      eqToIso hAssocR ≪≫
      eqToIso (congrArg (fun t => j.vcomp t) hqbase) ≪≫
      eqToIso hjbase
  let e1 : StackOver.Hom U P1c :=
    Over.homMk (U := StackOver.toOver U) (V := StackOver.toOver P1c) G1
      (HodgeAtoms.hom_schemeStack_eq_of_iso iBase)
  refine ⟨e1, ?_, ?_⟩
  · change StackInGroupoids.Hom.IsFiberwiseEquiv (X := U.X) (Y := P1c.X) G1
    exact fiberwiseEquiv_of_app_isEquiv (A := U) (B0 := P1c) (f := G1) hG1
  · refine ⟨?iso⟩
    change @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (G1.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        gX (schemeStackMap (Ω.ι ≫ r)))) (j.vcomp p)
    exact hGfst1

/-- Convert the clean source `X × Ω` for the open-complement equivalence to the 2-fibre product
of `X` with the last affine chart stack over the base. -/
lemma openComplement_hom_P1_consumer_draft
    {B : Scheme.{u}} (E : StackOver B) (Z0 : ClosedSubstack E.X)
    (X : StackOver B) (Proj : Scheme.{u}) (r : Proj ⟶ B) (Ω : Proj.Opens)
    (hΩleft :
      (toBaseHomL ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩).left =
        schemeStackMap (Ω.ι ≫ r))
    (p : E.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (clean : ∃ e1 : StackOver.Hom (Z0.openComplement E).1
        { X := twoFibreProductStack (toBaseHomL X).left (schemeStackMap (Ω.ι ≫ r))
          toBase := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (toBaseHomL X).left (schemeStackMap (Ω.ι ≫ r))).vcomp X.toBase },
      e1.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z0.openComplement E).1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e1.left.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (toBaseHomL X).left (schemeStackMap (Ω.ι ≫ r))))
        ((Z0.openComplement E).2.left.vcomp p))) :
    let ΩStack : StackOver B := ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩
    let P1 := StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL ΩStack)
    ∃ e1 : StackOver.Hom (Z0.openComplement E).1 P1,
      e1.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z0.openComplement E).1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e1.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left)
        ((Z0.openComplement E).2.left.vcomp p)) := by
  intro ΩStack P1
  let g1 : StackOver.Hom ΩStack (baseStackL B) := toBaseHomL ΩStack
  let g2 : StackOver.Hom ΩStack (baseStackL B) :=
    Over.homMk (schemeStackMap (Ω.ι ≫ r)) (by
      change (schemeStackMap (Ω.ι ≫ r)).vcomp (schemeStackMap (𝟙 B)) =
        schemeStackMap (Ω.ι ≫ r)
      simpa only [Category.comp_id] using
        (schemeStackMap_comp_eq (Ω.ι ≫ r) (𝟙 B)).symm)
  have hle : g1.left = g2.left := by
    change (toBaseHomL ΩStack).left = schemeStackMap (Ω.ι ≫ r)
    simpa only [ΩStack] using hΩleft
  have hg : g2 = g1 := (CategoryTheory.Over.OverMorphism.ext hle).symm
  obtain ⟨e, he, ⟨ie⟩⟩ :=
    exists_twoFiberProduct_equiv_of_hom_eq (f := toBaseHomL X) (g1 := g2) (g2 := g1) hg
  obtain ⟨e1c, he1c, ⟨i1c⟩⟩ := clean
  let e1c' : StackOver.Hom (Z0.openComplement E).1
      (StackOver.twoFibreProduct (toBaseHomL X) g2) := e1c
  let eprod : StackOver.Hom (StackOver.twoFibreProduct (toBaseHomL X) g2)
      (StackOver.twoFibreProduct (toBaseHomL X) g1) := e
  let e1p : StackOver.Hom (Z0.openComplement E).1
      (StackOver.twoFibreProduct (toBaseHomL X) g1) :=
    @CategoryStruct.comp (CategoryTheory.Over (schemeStack B))
      (inferInstance : CategoryStruct (CategoryTheory.Over (schemeStack B)))
      (StackOver.toOver (Z0.openComplement E).1)
      (StackOver.toOver (StackOver.twoFibreProduct (toBaseHomL X) g2))
      (StackOver.toOver (StackOver.twoFibreProduct (toBaseHomL X) g1))
      e1c' eprod
  let e1 : StackOver.Hom (Z0.openComplement E).1 P1 := e1p
  refine ⟨e1, ?_, ?_⟩
  · have hcomp : StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := (Z0.openComplement E).1.X)
        (Y := (StackOver.twoFibreProduct (toBaseHomL X) g1).X)
        (e1c.left.vcomp e.left) := he1c.comp he
    exact hcomp
  · refine ⟨?_⟩
    change @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (Z0.openComplement E).1.X.toSchPseudofunctor)
      (G := X.X.toSchPseudofunctor))
      ((e1c'.left.vcomp e.left).vcomp
        (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left)
      ((Z0.openComplement E).2.left.vcomp p)
    have hAssoc : (e1c'.left.vcomp e.left).vcomp
        (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left =
        e1c'.left.vcomp (e.left.vcomp
          (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left) :=
      strongTrans_vcomp_assoc.{u} e1c'.left e.left _
    exact eqToIso hAssoc ≪≫
      Bicategory.whiskerLeftIso (a := (Z0.openComplement E).1.X.toSchPseudofunctor)
        (b := (StackOver.twoFibreProduct (toBaseHomL X) g2).X.toSchPseudofunctor)
        (c := X.X.toSchPseudofunctor) e1c'.left ie ≪≫ i1c

/-- From the 2-fibre-product open-complement equivalence towards `X × Ω` (with the chart
stack over the base), build the draft product `X × ΩStack` conclusion. -/
lemma openComplement_hom_P1_from_wrapper
    {B : Scheme.{u}} (E : StackOver B) (Z0 : ClosedSubstack E.X)
    (X : StackOver B) (Proj : Scheme.{u}) (r : Proj ⟶ B) (Ω : Proj.Opens)
    (hΩleft :
      (toBaseHomL ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩).left =
        schemeStackMap (Ω.ι ≫ r))
    (p : E.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (hqbase : p.vcomp X.toBase = E.toBase)
    (hjbase : (Z0.openComplement E).2.left.vcomp E.toBase =
      (Z0.openComplement E).1.toBase)
    (τ : E.X.toSchPseudofunctor ⟶ (schemeStack Proj).toSchPseudofunctor)
    (θ : p ≫ (toBaseHomL X).left ≅ τ ≫ schemeStackMap r)
    (hL : ∀ T, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (toBaseHomL X).left (schemeStackMap r) p τ θ).app T).toFunctor.IsEquivalence)
    (hΩ : ∀ (T : Scheme.{u}) (z : E.X.toSchPseudofunctor.obj ⟨op T⟩),
      (Z0.openComplementObjects E.X).prop ⟨op T⟩ z ↔
        Set.range ((τ.app ⟨op T⟩).toFunctor.obj z).down.as.base ⊆ (Ω : Set Proj)) :
    let ΩStack : StackOver B := ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩
    let P1 := StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL ΩStack)
    ∃ e1 : StackOver.Hom (Z0.openComplement E).1 P1,
      e1.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (Z0.openComplement E).1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e1.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left)
        ((Z0.openComplement E).2.left.vcomp p)) := by
  intro ΩStack P1
  exact openComplement_hom_P1_consumer_draft (B := B) E Z0 X Proj r Ω hΩleft p
    (openComplement_hom_P1_consumer (B := B) E Z0 X Proj r Ω p hqbase hjbase
      (exists_openComplement_hyperplane_equiv_XΩ (S := B) E Z0
        (A := X.X) (B := B) (E' := Proj) (f := (toBaseHomL X).left) (r := r)
        (p := p) (τ := τ) (θ := θ) (hL := hL) Ω hΩ))

/-- Product-form wrapper reduction: from a closed substack of the 2-fibre product of a
projective-space stack with `X`, avoid the hyperplane and obtain the draft conclusion. -/
lemma openComplement_hom_P1_product
    {B : Scheme.{u}} (X : StackOver B) (Proj : Scheme.{u}) (r : Proj ⟶ B)
    (Ω : Proj.Opens)
    (H : ClosedSubstack
      (StackOver.twoFibreProduct
        (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩) (toBaseHomL X)).X)
    (hΩleft :
      (toBaseHomL ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩).left =
        schemeStackMap (Ω.ι ≫ r))
    (hΩ : ∀ (T : Scheme.{u})
      (z : (StackOver.twoFibreProduct
        (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩)
        (toBaseHomL X)).X.toSchPseudofunctor.obj ⟨op T⟩),
      (H.openComplementObjects
        (StackOver.twoFibreProduct
          (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩)
          (toBaseHomL X)).X).prop ⟨op T⟩ z ↔
        Set.range (((StackOver.twoFibreProductFst
          (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩)
          (toBaseHomL X)).left.app ⟨op T⟩).toFunctor.obj z).down.as.base ⊆
            (Ω : Set Proj)) :
    let ΩStack : StackOver B := ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩
    let P := StackOver.twoFibreProduct
      (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩) (toBaseHomL X)
    let P1 := StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL ΩStack)
    ∃ e1 : StackOver.Hom (H.openComplement P).1 P1,
      e1.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (H.openComplement P).1.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e1.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL ΩStack)).left)
        ((H.openComplement P).2.left.vcomp
          (StackOver.twoFibreProductSnd
            (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩) (toBaseHomL X)).left)) := by
  intro ΩStack P P1
  let fP : (schemeStack Proj).toSchPseudofunctor ⟶
      (schemeStack B).toSchPseudofunctor :=
    (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩).left
  let gX : X.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor :=
    (toBaseHomL X).left
  let q : StackOver.Hom P X :=
    StackOver.twoFibreProductSnd
      (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩) (toBaseHomL X)
  let p : P.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := q.left
  let τ : P.X.toSchPseudofunctor ⟶ (schemeStack Proj).toSchPseudofunctor :=
    (StackOver.twoFibreProductFst
      (toBaseHomL ⟨schemeStack Proj, schemeStackMap r⟩) (toBaseHomL X)).left
  have hfP : fP = schemeStackMap r := stackOverBaseHomL_left r
  let θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P.X.toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
      (p.vcomp gX) (τ.vcomp (schemeStackMap r)) :=
    twoFiberProduct_snd_iso_fst_transport gX fP (schemeStackMap r) hfP
  have hL : ∀ T, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      gX (schemeStackMap r) p τ θ).app T).toFunctor.IsEquivalence := by
    intro T
    exact lift_swap_app_isEquivalence_transport gX fP (schemeStackMap r) hfP T
  exact openComplement_hom_P1_from_wrapper (B := B) P H X Proj r Ω hΩleft p
    (Over.w q) (Over.w (H.openComplement P).2) τ θ hL hΩ

/-- The open complement of the hyperplane in `P^{n+1} × X` maps fibrewise equivalently over
`X` to the product `X × Ω` over the last affine chart `Ω`. -/
theorem exists_openComplement_hom_P1
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X) (n : ℕ) :
    let B : Scheme.{u} := Spec (CommRingCat.of K)
    let Proj := AlgebraicGeometry.ProjectiveSpace (n + 1) K
    let r : Proj ⟶ B := AlgebraicGeometry.ProjectiveSpace.toSpec (n + 1) K
    let Ω : Proj.Opens := AlgebraicGeometry.ProjectiveSpace.U (n + 1) K (Fin.last (n + 1))
    let ΩStack : StackOver B :=
      ⟨schemeStack Ω.toScheme, schemeStackMap (Ω.ι ≫ r)⟩
    let P := StackOver.twoFibreProduct (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
    let q := StackOver.twoFibreProductSnd
      (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
    let H := projProductHyperplane K n X
    let U := (H.openComplement P).1
    let P1 := StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL ΩStack)
    ∃ e1 : StackOver.Hom U P1,
      e1.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (e1.left.vcomp (StackOver.twoFibreProductFst
          (toBaseHomL X) (toBaseHomL ΩStack)).left)
        ((H.openComplement P).2.left.vcomp q.left)) := by
  intro B Proj r Ω ΩStack P q H U P1
  exact openComplement_hom_P1_product (B := B) X Proj r Ω H
    (chartStack_toBaseHomL_left r Ω)
    (fun T z => projProduct_openComplement_iff X n T z)


end HodgeAtoms.Stack

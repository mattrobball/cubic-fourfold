module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.two_fibre_product_replace_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism of the stacks underlying two stacks over `SS` which is compatible with morphisms
over `SS` to a third stack over `SS` lies over `SS`. -/
private theorem cartesianOpen_over_of_iso {SS : Scheme.{u}} {P P' X' : StackOver SS}
    (d : StackInGroupoids.Hom P.X P'.X) (a : StackOver.Hom P' X') (b : StackOver.Hom P X')
    (θ : @Iso (P.X.toSchPseudofunctor ⟶ X'.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (d.vcomp a.left) b.left) :
    d.vcomp P'.toBase = P.toBase := by
  let z : X'.X.toSchPseudofunctor ⟶ (schemeStack SS).toSchPseudofunctor := X'.toBase
  have h₁ : (d.vcomp a.left).vcomp X'.toBase = b.left.vcomp X'.toBase :=
    hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso θ z)
  have h₂ : d.vcomp (a.left.vcomp X'.toBase) = (d.vcomp a.left).vcomp X'.toBase :=
    (hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.associator d a.left X'.toBase)).symm
  have h₃ : a.left.vcomp X'.toBase = P'.toBase := Over.w a
  have h₄ : b.left.vcomp X'.toBase = P.toBase := Over.w b
  exact (congrArg (fun m : StackInGroupoids.Hom P'.X (schemeStack SS) => d.vcomp m) h₃.symm).trans
    (h₂.trans (h₁.trans h₄))

/-- Transport of the pullback `VB ×_V U0` across the cartesian comparison
`VB ≃ V ×_Q B`: it is equivalent over `SS` to `(V ×_Q B) ×_V U0`. -/
private theorem cartesianOpen_transport {SS : Scheme.{u}} {V Q B VB U0 : StackOver SS}
    (p : StackOver.Hom V Q) (ψ : StackOver.Hom B Q) (πB : StackOver.Hom VB B)
    (φ : StackOver.Hom VB V)
    (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VB.X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
      (φ.left.vcomp p.left) (πB.left.vcomp ψ.left))
    (hcart : ∀ Uu : Scheme.{u},
      ((twoFibreProductLift.{u, u + 1} p.left ψ.left φ.left πB.left θ).app
        ⟨op Uu⟩).toFunctor.IsEquivalence)
    (j : StackOver.Hom U0 V) :
    ∃ (dOver : StackOver.Hom (StackOver.twoFibreProduct φ j)
        (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j))
      (liftOver : StackOver.Hom VB (StackOver.twoFibreProduct p ψ)),
      dOver.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct φ j).X.toSchPseudofunctor)
          (G := (StackOver.twoFibreProduct p ψ).X.toSchPseudofunctor))
        (dOver.left.vcomp (StackOver.twoFibreProductFst
          (StackOver.twoFibreProductFst p ψ) j).left)
        ((StackOver.twoFibreProductFst φ j).left.vcomp liftOver.left)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := VB.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor))
        (liftOver.left.vcomp (StackOver.twoFibreProductSnd p ψ).left) πB.left) := by
  classical
  let Z : StackOver SS := StackOver.twoFibreProduct p ψ
  let lift : StackInGroupoids.Hom VB.X Z.X :=
    twoFibreProductLift.{u, u + 1} p.left ψ.left φ.left πB.left θ
  let hlift_fst : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VB.X.toSchPseudofunctor) (G := V.X.toSchPseudofunctor))
      (lift.vcomp (StackOver.twoFibreProductFst p ψ).left) φ.left :=
    twoFibreProductLift_fstIso.{u, u + 1} p.left ψ.left φ.left πB.left θ
  let hlift_snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VB.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor))
      (lift.vcomp (StackOver.twoFibreProductSnd p ψ).left) πB.left :=
    twoFibreProductLift_sndIso.{u, u + 1} p.left ψ.left φ.left πB.left θ
  let liftOver : StackOver.Hom VB Z :=
    Over.homMk lift (cartesianOpen_over_of_iso lift (StackOver.twoFibreProductFst p ψ) φ
      hlift_fst)
  have hliftEquiv : lift.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff lift).mpr (fun T => hcart T)
  let M1 : StackOver SS := StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j
  obtain ⟨d, hdEquiv, ⟨jmod, hjmod⟩⟩ := exists_equiv_of_isTwoCartesian_over
    (stackTwoFibreProductCartesianCell_isTwoCartesian
      (StackOver.twoFibreProductFst p ψ).left j.left)
    (stackTwoFibreProductCartesianCell_isTwoCartesian φ.left j.left)
    lift hliftEquiv hlift_fst.hom.as
      (fun Uu => ⟨hlift_fst.inv.as.app Uu,
        congrArg (fun x => x.as.app Uu) hlift_fst.hom_inv_id,
        congrArg (fun x => x.as.app Uu) hlift_fst.inv_hom_id⟩)
  let hd_fst : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct φ j).X.toSchPseudofunctor)
        (G := Z.X.toSchPseudofunctor))
      (d.vcomp (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j).left)
      ((StackOver.twoFibreProductFst φ j).left.vcomp lift) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun a => @asIso _ _ _ _ (jmod.app a) (hjmod a)) (fun g => jmod.naturality g)
  let dOver : StackOver.Hom (StackOver.twoFibreProduct φ j) M1 :=
    Over.homMk d (cartesianOpen_over_of_iso d (StackOver.twoFibreProductFst
      (StackOver.twoFibreProductFst p ψ) j)
      (@CategoryStruct.comp (Over (schemeStack SS)) _ (StackOver.twoFibreProduct φ j).toOver
        VB.toOver Z.toOver (StackOver.twoFibreProductFst φ j) liftOver) hd_fst)
  exact ⟨dOver, liftOver, hdEquiv, ⟨hd_fst⟩, ⟨hlift_snd⟩⟩

set_option profiler true in
/-- Right unitor for a morphism of stacks over `SS`, as an isomorphism of strong
transformations. -/
private theorem cartesianOpen_comp_id_iso {SS : Scheme.{u}} {X Y : StackOver SS}
    (f : StackOver.Hom X Y) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := X.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (f.left.vcomp (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor)) f.left) :=
  ⟨Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f.left⟩

/-- Left unitor for a morphism of stacks over `SS`, as an isomorphism of strong
transformations. -/
private theorem cartesianOpen_id_comp_iso {SS : Scheme.{u}} {X Y : StackOver SS}
    (f : StackOver.Hom X Y) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := X.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      ((Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor).vcomp f.left) f.left) :=
  ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f.left⟩

/-- The pasted equivalence over `B`, assembled from the cartesian transport over `Q`. -/
private theorem cartesianOpen_paste_top {SS : Scheme.{u}} {V Q B U0 : StackOver SS}
    (p : StackOver.Hom V Q) (ψ : StackOver.Hom B Q) (j : StackOver.Hom U0 V)
    (d2 : StackInGroupoids.Hom
      (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X
      (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j).X)
    (m1Over : StackOver.Hom (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j) B)
    (hm1eq : m1Over.left =
      (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j).left.vcomp
        (StackOver.twoFibreProductSnd p ψ).left)
    (fstZ2id : StackOver.Hom (StackOver.twoFibreProduct ψ
      (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)) B)
    (hfstZ2id : fstZ2id.left =
      (StackOver.twoFibreProductFst ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).left.vcomp
        (Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor))
    (hd2_snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
        (G := B.X.toSchPseudofunctor))
      (d2.vcomp ((StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j).left.vcomp
        (StackOver.twoFibreProductSnd p ψ).left))
      ((StackOver.twoFibreProductFst ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).left.vcomp
        (Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor)))
    (hd2Equiv : d2.IsFiberwiseEquiv) :
    ∃ (d2Over : StackOver.Hom (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p))
        (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j)),
      d2Over.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct ψ
            (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
          (G := B.X.toSchPseudofunctor))
        (d2Over.left.vcomp m1Over.left) fstZ2id.left) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct ψ
            (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
          (G := B.X.toSchPseudofunctor))
        fstZ2id.left
        (StackOver.twoFibreProductFst ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).left) := by
  classical
  let hd2_snd' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
        (G := B.X.toSchPseudofunctor))
      (d2.vcomp m1Over.left) fstZ2id.left := by
    rw [hm1eq, hfstZ2id]
    exact hd2_snd
  let d2Over : StackOver.Hom (StackOver.twoFibreProduct ψ
      (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p))
      (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j) :=
    Over.homMk d2 (cartesianOpen_over_of_iso d2 m1Over fstZ2id hd2_snd')
  let cC : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
        (G := B.X.toSchPseudofunctor))
      fstZ2id.left
      (StackOver.twoFibreProductFst ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).left := by
    rw [hfstZ2id]
    exact Classical.choice (cartesianOpen_comp_id_iso
      (StackOver.twoFibreProductFst ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)))
  exact ⟨d2Over, hd2Equiv, ⟨hd2_snd'⟩, ⟨cC⟩⟩

/-- Pasting the cartesian square for `VB ×_V U0` with the square for `V ×_Q B` gives an
equivalence from `B ×_Q U` to `(V ×_Q B) ×_V U`, over `B`. -/
private theorem cartesianOpen_paste {SS : Scheme.{u}} {V Q B U0 : StackOver SS}
    (p : StackOver.Hom V Q) (ψ : StackOver.Hom B Q) (j : StackOver.Hom U0 V) :
    ∃ (d2Over : StackOver.Hom (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p))
        (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j))
      (m1Over : StackOver.Hom (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j) B)
      (fstZ2id : StackOver.Hom (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)) B),
      d2Over.left.IsFiberwiseEquiv ∧
      m1Over.left = (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j).left.vcomp
        (StackOver.twoFibreProductSnd p ψ).left ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct ψ
            (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
          (G := B.X.toSchPseudofunctor))
        (d2Over.left.vcomp m1Over.left) fstZ2id.left) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct ψ
            (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
          (G := B.X.toSchPseudofunctor))
        fstZ2id.left
        (StackOver.twoFibreProductFst ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).left) := by
  classical
  let jQ : StackOver.Hom U0 Q :=
    @CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p
  let Z2 : StackOver SS := StackOver.twoFibreProduct ψ jQ
  have hpaste : IsTwoCartesian
      ((StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j).left.vcomp
        (StackOver.twoFibreProductSnd p ψ).left)
      (StackOver.twoFibreProductSnd (StackOver.twoFibreProductFst p ψ) j).left ψ.left jQ.left :=
    isTwoCartesian_paste_left
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian p.left ψ.left))
      (stackTwoFibreProductCartesianCell_isTwoCartesian
        (StackOver.twoFibreProductFst p ψ).left j.left) rfl rfl
  have hidEquiv : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
      (Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor) := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact Functor.IsEquivalence.mk' (𝟭 _) (Iso.refl _) (Iso.refl _)
  let ψs : B.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := ψ.left
  let i' : Pseudofunctor.StrongTrans.Modification
      ((Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor).vcomp ψ.left) ψ.left :=
    (Bicategory.leftUnitor ψs).hom.as
  obtain ⟨d2, hd2Equiv, ⟨jmod2, hjmod2⟩⟩ := exists_equiv_of_isTwoCartesian_over hpaste
    (stackTwoFibreProductCartesianCell_isTwoCartesian ψ.left jQ.left)
    (Pseudofunctor.StrongTrans.id _) hidEquiv i'
    (fun Uu => ⟨(Bicategory.leftUnitor ψs).inv.as.app Uu,
      by exact congrArg (fun x => x.as.app Uu) (Bicategory.leftUnitor ψs).hom_inv_id,
      by exact congrArg (fun x => x.as.app Uu) (Bicategory.leftUnitor ψs).inv_hom_id⟩)
  let hd2_snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z2.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor))
      (d2.vcomp ((StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j).left.vcomp
        (StackOver.twoFibreProductSnd p ψ).left))
      ((StackOver.twoFibreProductFst ψ jQ).left.vcomp
        (Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor)) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun a => @asIso _ _ _ _ (jmod2.app a) (hjmod2 a)) (fun g => jmod2.naturality g)
  let m1Over : StackOver.Hom (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j) B :=
    Over.homMk ((StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j).left.vcomp
        (StackOver.twoFibreProductSnd p ψ).left)
      ((hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.associator
        (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j).left
        (StackOver.twoFibreProductSnd p ψ).left B.toOver.hom)).trans
        ((congrArg (fun m => (StackOver.twoFibreProductFst
            (StackOver.twoFibreProductFst p ψ) j).left.vcomp m)
          (Over.w (StackOver.twoFibreProductSnd p ψ))).trans
          (Over.w (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j))))
  let fstZ2id : StackOver.Hom Z2 B :=
    Over.homMk ((StackOver.twoFibreProductFst ψ jQ).left.vcomp
        (Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor))
      ((hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.associator
        (StackOver.twoFibreProductFst ψ jQ).left
        (Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor) B.toOver.hom)).trans
        ((congrArg (fun m => (StackOver.twoFibreProductFst ψ jQ).left.vcomp m)
          (hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.isoMk (fun a => Iso.refl _)
            (fun g => by simp)))).trans
          (Over.w (StackOver.twoFibreProductFst ψ jQ))))
  obtain ⟨d2Over, hd2Equiv', ⟨hd2_snd'⟩, ⟨cC⟩⟩ :=
    cartesianOpen_paste_top p ψ j d2 m1Over rfl fstZ2id rfl hd2_snd hd2Equiv
  exact ⟨d2Over, m1Over, fstZ2id, hd2Equiv', rfl, ⟨hd2_snd'⟩, ⟨cC⟩⟩

/-- Pasting the two cells defining the comparison over `B` into one cell over free
morphisms of pseudofunctors. -/
private def cartesianOpen_paste_cell {A Bs Cs Ds Es : SchPseudofunctor.{u}}
    {dOver : A ⟶ Bs} {f1 : Bs ⟶ Cs} {s2 : Cs ⟶ Ds} {lift : Es ⟶ Cs}
    {fφ : A ⟶ Es} {πB : Es ⟶ Ds}
    (hd_fst : dOver ≫ f1 ≅ fφ ≫ lift) (hlift_snd : lift ≫ s2 ≅ πB) :
    dOver ≫ (f1 ≫ s2) ≅ fφ ≫ πB :=
  (α_ dOver f1 s2).symm ≪≫ Bicategory.whiskerRightIso hd_fst s2 ≪≫
    α_ fφ lift s2 ≪≫ Bicategory.whiskerLeftIso fφ hlift_snd

/-- Conjugating a cell by an inverse morphism, over free morphisms. -/
private def cartesianOpen_inner_cell {X As Ds : SchPseudofunctor.{u}}
    {dInv : X ⟶ As} {dOver : As ⟶ X} {m1 : X ⟶ Ds} {g : As ⟶ Ds}
    (cdA : dInv ≫ dOver ≅ 𝟙 X) (cA : dOver ≫ m1 ≅ g) :
    dInv ≫ g ≅ m1 :=
  Bicategory.whiskerLeftIso dInv cA.symm ≪≫ (α_ dInv dOver m1).symm ≪≫
    Bicategory.whiskerRightIso cdA m1 ≪≫ λ_ m1

/-- Pasting the outer cell over free morphisms. -/
private def cartesianOpen_outer_cell {Zs Ms As Es Ds : SchPseudofunctor.{u}}
    {w1 : Zs ⟶ Ms} {w2 : Ms ⟶ As} {fφ : As ⟶ Es} {πB : Es ⟶ Ds}
    {m : Ms ⟶ Ds} {fz2 fz : Zs ⟶ Ds}
    (inner : w2 ≫ (fφ ≫ πB) ≅ m) (h1 : w1 ≫ m ≅ fz2) (cC : fz2 ≅ fz) :
    ((w1 ≫ w2) ≫ fφ) ≫ πB ≅ fz :=
  α_ (w1 ≫ w2) fφ πB ≪≫ (α_ w1 w2 (fφ ≫ πB) ≪≫ Bicategory.whiskerLeftIso w1 inner) ≪≫
    h1 ≪≫ cC

/-- Assembly of the cartesian open immersion from the two transports. -/
private theorem cartesianOpen_assemble {SS : Scheme.{u}} {V Q B VB U0 : StackOver SS}
    (p : StackOver.Hom V Q) (ψ : StackOver.Hom B Q) (πB : StackOver.Hom VB B)
    (φ : StackOver.Hom VB V) (j : StackOver.Hom U0 V)
    (dOver : StackOver.Hom (StackOver.twoFibreProduct φ j)
      (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j))
    (liftOver : StackOver.Hom VB (StackOver.twoFibreProduct p ψ))
    (hdEquiv : dOver.left.IsFiberwiseEquiv)
    (hd_fst : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct φ j).X.toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p ψ).X.toSchPseudofunctor))
      (dOver.left.vcomp (StackOver.twoFibreProductFst
        (StackOver.twoFibreProductFst p ψ) j).left)
      ((StackOver.twoFibreProductFst φ j).left.vcomp liftOver.left))
    (hlift_snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VB.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor))
      (liftOver.left.vcomp (StackOver.twoFibreProductSnd p ψ).left) πB.left)
    (d2Over : StackOver.Hom (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p))
      (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j))
    (hd2Equiv : d2Over.left.IsFiberwiseEquiv)
    (m1Over : StackOver.Hom (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j) B)
    (hm1eq : m1Over.left =
      (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst p ψ) j).left.vcomp
        (StackOver.twoFibreProductSnd p ψ).left)
    (fstZ2id : StackOver.Hom (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)) B)
    (hd2_snd' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
        (G := B.X.toSchPseudofunctor))
      (d2Over.left.vcomp m1Over.left) fstZ2id.left)
    (cC : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
        (G := B.X.toSchPseudofunctor))
      fstZ2id.left
      (StackOver.twoFibreProductFst ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).left)
    (hjB0 : representableOpenImmersion VB.X.toSchPseudofunctor
      (StackOver.twoFibreProduct φ j).X.toSchPseudofunctor
      (StackOver.twoFibreProductFst φ j).left) :
    ∃ (jB : StackOver.Hom (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)) VB),
      representableOpenImmersion VB.X.toSchPseudofunctor
        (StackOver.twoFibreProduct ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor
        jB.left ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct ψ
            (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
          (G := B.X.toSchPseudofunctor))
        (jB.left.vcomp πB.left)
        (StackOver.twoFibreProductFst ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).left) ∧
      (∀ (Tm : Scheme.{u}) (v : VB.X.toSchPseudofunctor.obj ⟨op Tm⟩)
          (u : U0.X.toSchPseudofunctor.obj ⟨op Tm⟩),
        Nonempty ((φ.left.app ⟨op Tm⟩).toFunctor.obj v ≅ (j.left.app ⟨op Tm⟩).toFunctor.obj u) →
        ∃ w : (StackOver.twoFibreProduct ψ
            (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor.obj ⟨op Tm⟩,
          Nonempty ((jB.left.app ⟨op Tm⟩).toFunctor.obj w ≅ v)) := by
  classical
  obtain ⟨dInv, hdInvEquiv, ⟨cdA⟩, ⟨cdB⟩⟩ :=
    StackOver.exists_inverse_of_isFiberwiseEquiv dOver hdEquiv
  let eW : StackOver.Hom (StackOver.twoFibreProduct ψ
      (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p))
      (StackOver.twoFibreProduct φ j) :=
    @CategoryStruct.comp (Over (schemeStack SS)) _
      (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).toOver
      (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j).toOver
      (StackOver.twoFibreProduct φ j).toOver d2Over dInv
  let jB : StackOver.Hom (StackOver.twoFibreProduct ψ
      (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)) VB :=
    @CategoryStruct.comp (Over (schemeStack SS)) _
      (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).toOver
      (StackOver.twoFibreProduct φ j).toOver VB.toOver eW
      (StackOver.twoFibreProductFst φ j)
  have heW : eW.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff] at hd2Equiv hdInvEquiv ⊢
    intro T
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (hd2Equiv T) (hdInvEquiv T)
  have hjB : representableOpenImmersion VB.X.toSchPseudofunctor
      (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor
      jB.left := by
    change representableOpenImmersion _ _
      (eW.left.vcomp (StackOver.twoFibreProductFst φ j).left)
    exact representableOpenImmersion_vcomp_of_isFiberwiseEquiv eW.left heW
      (StackOver.twoFibreProductFst φ j).left hjB0
  let cA : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct φ j).X.toSchPseudofunctor)
        (G := B.X.toSchPseudofunctor))
      (dOver.left.vcomp m1Over.left)
      ((StackOver.twoFibreProductFst φ j).left.vcomp πB.left) := by
    rw [hm1eq]
    exact cartesianOpen_paste_cell hd_fst hlift_snd
  let inner : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct (StackOver.twoFibreProductFst p ψ) j).X.toSchPseudofunctor)
        (G := B.X.toSchPseudofunctor))
      (dInv.left.vcomp ((StackOver.twoFibreProductFst φ j).left.vcomp πB.left)) m1Over.left :=
    cartesianOpen_inner_cell cdA cA
  let cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
        (G := B.X.toSchPseudofunctor))
      (jB.left.vcomp πB.left)
      (StackOver.twoFibreProductFst ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).left :=
    cartesianOpen_outer_cell inner hd2_snd' cC
  refine ⟨jB, hjB, ⟨cell⟩, ?_⟩
  intro Tm v u ⟨α⟩
  letI : (eW.left.app ⟨op Tm⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff eW.left).mp heW Tm
  let c : Limits.CategoricalPullback (φ.left.app ⟨op Tm⟩).toFunctor
      (j.left.app ⟨op Tm⟩).toFunctor := ⟨v, u, α⟩
  let w : (StackOver.twoFibreProduct ψ
      (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor.obj ⟨op Tm⟩ :=
    (eW.left.app ⟨op Tm⟩).toFunctor.objPreimage c
  have hη := (eW.left.app ⟨op Tm⟩).toFunctor.objObjPreimageIso c
  refine ⟨w, ⟨?_⟩⟩
  change ((StackOver.twoFibreProductFst φ j).left.app ⟨op Tm⟩).toFunctor.obj
    ((eW.left.app ⟨op Tm⟩).toFunctor.obj w) ≅ v
  exact ((StackOver.twoFibreProductFst φ j).left.app ⟨op Tm⟩).toFunctor.mapIso hη

/-- The total space of a vector bundle pulled back along `ψ : B → Q`, with its open substack
cut out by a representable open immersion `j : U → V` over `Q`, is a representable open
immersion over `B`; its domain is the 2-fibre product `B ×_Q U`. -/
@[blueprint "HodgeAtoms.Stack.cartesianOpenImmersion_exists"]
theorem cartesianOpenImmersion_exists {SS : Scheme.{u}} {V Q B VB U0 : StackOver SS}
    (p : StackOver.Hom V Q) (ψ : StackOver.Hom B Q) (πB : StackOver.Hom VB B)
    (φ : StackOver.Hom VB V)
    (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VB.X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
      (φ.left.vcomp p.left) (πB.left.vcomp ψ.left))
    (hcart : ∀ Uu : Scheme.{u},
      ((twoFibreProductLift.{u, u + 1} p.left ψ.left φ.left πB.left θ).app
        ⟨op Uu⟩).toFunctor.IsEquivalence)
    (j : StackOver.Hom U0 V)
    (hj : representableOpenImmersion V.X.toSchPseudofunctor U0.X.toSchPseudofunctor j.left) :
    ∃ (jB : StackOver.Hom (StackOver.twoFibreProduct ψ
        (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)) VB),
      representableOpenImmersion VB.X.toSchPseudofunctor
        (StackOver.twoFibreProduct ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor
        jB.left ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (StackOver.twoFibreProduct ψ
            (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor)
          (G := B.X.toSchPseudofunctor))
        (jB.left.vcomp πB.left)
        (StackOver.twoFibreProductFst ψ
          (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).left) ∧
      (∀ (Tm : Scheme.{u}) (v : VB.X.toSchPseudofunctor.obj ⟨op Tm⟩)
          (u : U0.X.toSchPseudofunctor.obj ⟨op Tm⟩),
        Nonempty ((φ.left.app ⟨op Tm⟩).toFunctor.obj v ≅ (j.left.app ⟨op Tm⟩).toFunctor.obj u) →
        ∃ w : (StackOver.twoFibreProduct ψ
            (@CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p)).X.toSchPseudofunctor.obj ⟨op Tm⟩,
          Nonempty ((jB.left.app ⟨op Tm⟩).toFunctor.obj w ≅ v)) := by
  classical
  obtain ⟨dOver, liftOver, hdEquiv, ⟨hd_fst⟩, ⟨hlift_snd⟩⟩ :=
    cartesianOpen_transport p ψ πB φ θ hcart j
  have hjB0 : representableOpenImmersion VB.X.toSchPseudofunctor
      (StackOver.twoFibreProduct φ j).X.toSchPseudofunctor
      (StackOver.twoFibreProductFst φ j).left :=
    representableOpenImmersion_of_twoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian φ.left j.left) hj
  obtain ⟨d2Over, m1Over, fstZ2id, hd2Equiv, hm1eq, ⟨hd2_snd'⟩, ⟨cC⟩⟩ :=
    cartesianOpen_paste p ψ j
  exact cartesianOpen_assemble p ψ πB φ j dOver liftOver hdEquiv hd_fst hlift_snd
    d2Over hd2Equiv m1Over hm1eq fstZ2id hd2_snd' cC hjB0

end HodgeAtoms.Stack

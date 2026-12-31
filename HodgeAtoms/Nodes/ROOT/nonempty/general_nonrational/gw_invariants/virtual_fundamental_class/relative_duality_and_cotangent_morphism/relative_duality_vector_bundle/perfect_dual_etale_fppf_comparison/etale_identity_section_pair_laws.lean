module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open Bicategory
open scoped Bicategory

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor
local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "ModIso[" Src ", " Tgt "]" =>
  @Iso (Pseudofunctor.StrongTrans Src Tgt)
    (Pseudofunctor.StrongTrans.homCategory (F := Src) (G := Tgt))

variable {X Y Z : StackInGroupoids.{u}}

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The map from the sheafified representable determined by the diagonal section pair. -/
def etaleIdentityPairOnRepresentable
    (hX : IsDeligneMumford X) (V : Site(X)) :
    (uliftYoneda.{u + 1} ⋙ presheafToSheaf J(X) (Type (u + 1))).obj V ⟶
      (sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).obj V := by
  let P := (sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).obj V
  refine ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
    (uliftYoneda.{u + 1}.obj V) P).symm (uliftYonedaEquiv.{u + 1}.symm ?_)
  refine ⟨𝟙 V.V, ?_⟩
  let A := (ofAlgSpace V.V).toSchPseudofunctor
  let F := X.toSchPseudofunctor
  let e₁ : ModIso[A, F] ((SpaceMap (𝟙 V.V.obj)).vcomp V.v)
      ((Pseudofunctor.StrongTrans.id A).vcomp V.v) :=
    Bicategory.whiskerRightIso
      (show HodgeAtoms.Stack.ofPresheafHom (𝟙 V.V.obj) ≅ 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} V.V.obj) from
            CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} V.V.obj) V.v
  let e₂ : ModIso[A, F] ((Pseudofunctor.StrongTrans.id A).vcomp V.v) V.v :=
    Pseudofunctor.StrongTrans.leftUnitor V.v
  let e₃ : ModIso[A, F] V.v (V.v.vcomp (Pseudofunctor.StrongTrans.id F)) :=
    (Pseudofunctor.StrongTrans.rightUnitor V.v).symm
  exact e₁ ≪≫ e₂ ≪≫ e₃

set_option maxHeartbeats 1200000 in
/-- The diagonal section-pair maps are natural isomorphisms on the sheafified representables. -/
@[blueprint "etale_identity_section_pair_laws"]
theorem etaleIdentitySectionPairLaws (hX : IsDeligneMumford X) :
    (∀ {V V' : Site(X)} (a : V ⟶ V'),
      (uliftYoneda.{u + 1} ⋙ presheafToSheaf J(X) (Type (u + 1))).map a ≫
          etaleIdentityPairOnRepresentable hX V' =
        etaleIdentityPairOnRepresentable hX V ≫
          (sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).map a) ∧
    (∀ V, IsIso (etaleIdentityPairOnRepresentable hX V)) := by
  let diag (V : Site(X)) :
      (sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V hX hX).obj (op V) := by
    refine ⟨𝟙 V.V, ?_⟩
    let A := (ofAlgSpace V.V).toSchPseudofunctor
    let F := X.toSchPseudofunctor
    let e₁ : ModIso[A, F] ((SpaceMap (𝟙 V.V.obj)).vcomp V.v)
        ((Pseudofunctor.StrongTrans.id A).vcomp V.v) :=
      Bicategory.whiskerRightIso
        (show HodgeAtoms.Stack.ofPresheafHom (𝟙 V.V.obj) ≅ 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} V.V.obj) from
            CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} V.V.obj) V.v
    let e₂ : ModIso[A, F] ((Pseudofunctor.StrongTrans.id A).vcomp V.v) V.v :=
      Pseudofunctor.StrongTrans.leftUnitor V.v
    let e₃ : ModIso[A, F] V.v (V.v.vcomp (Pseudofunctor.StrongTrans.id F)) :=
      (Pseudofunctor.StrongTrans.rightUnitor V.v).symm
    exact e₁ ≪≫ e₂ ≪≫ e₃
  have hetale_eq (V : Site(X)) :
      etaleIdentityPairOnRepresentable hX V =
        ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
          (uliftYoneda.{u + 1}.obj V)
          ((sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).obj V)).symm
          (uliftYonedaEquiv.{u + 1}.symm (diag V)) := rfl
  have hrightUnitor_hom : ∀ (W : Site(X)) (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
      ((Pseudofunctor.StrongTrans.rightUnitor W.v).hom.as.app T).toNatTrans.app x = 𝟙 _ :=
    fun _ _ _ => rfl
  have hrightUnitor_inv : ∀ (W : Site(X)) (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
      ((Pseudofunctor.StrongTrans.rightUnitor W.v).inv.as.app T).toNatTrans.app x = 𝟙 _ :=
    fun _ _ _ => rfl
  have hdiag_app : ∀ (V : Site(X)) (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace V.V).toSchPseudofunctor.obj T),
      ((diag V).2.hom.as.app T).toNatTrans.app x = 𝟙 _ := by
    intro V T x
    dsimp only [diag]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    have h1 : (((Bicategory.whiskerRightIso
        (show HodgeAtoms.Stack.ofPresheafHom (𝟙 V.V.obj) ≅ 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} V.V.obj) from
            CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} V.V.obj) V.v).hom.as.app
          T).toNatTrans.app x) = 𝟙 _ := by
      change (V.v.app T).toFunctor.map
        (((CategoryTheory.Pseudofunctor.ofPresheafMapId V.V.obj).hom.as.app
          T).toNatTrans.app x) = 𝟙 _
      have hp : ((CategoryTheory.Pseudofunctor.ofPresheafMapId V.V.obj).hom.as.app
          T).toNatTrans.app x = 𝟙 x := by
        rcases x with ⟨⟨x⟩⟩
        exact Subsingleton.elim (α := (Discrete.mk x ⟶ Discrete.mk x)) _ _
      rw [hp]
      exact CategoryTheory.Functor.map_id _ _
    have h2 : ((Pseudofunctor.StrongTrans.leftUnitor V.v).hom.as.app T).toNatTrans.app x =
        𝟙 _ := rfl
    have h3 : ((Pseudofunctor.StrongTrans.rightUnitor V.v).symm.hom.as.app T).toNatTrans.app x =
        𝟙 _ := rfl
    rw [h1, h2, h3]
    erw [Category.id_comp, Category.id_comp]
    rfl
  have hdiag_inv : ∀ (V : Site(X)) (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace V.V).toSchPseudofunctor.obj T),
      ((diag V).2.inv.as.app T).toNatTrans.app x = 𝟙 _ := by
    intro V T x
    have h := congrArg (fun m => (m.as.app T).toNatTrans.app x) (diag V).2.hom_inv_id
    change ((diag V).2.hom.as.app T).toNatTrans.app x ≫
        ((diag V).2.inv.as.app T).toNatTrans.app x = 𝟙 _ at h
    erw [hdiag_app V T x, Category.id_comp] at h
    exact h
  constructor
  · intro V V' a
    apply ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
      (uliftYoneda.{u + 1}.obj V)
      ((sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).obj V')).injective
    apply uliftYonedaEquiv.{u + 1}.injective
    have hL : uliftYonedaEquiv.{u + 1}
        ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
          (uliftYoneda.{u + 1}.obj V)
          ((sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).obj V')
          ((uliftYoneda.{u + 1} ⋙ presheafToSheaf J(X) (Type (u + 1))).map a ≫
            etaleIdentityPairOnRepresentable hX V')) =
        (sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V' hX hX).map a.op (diag V') := by
      rw [Functor.comp_map, Adjunction.homEquiv_naturality_left, hetale_eq V',
        Equiv.apply_symm_apply]
      erw [uliftYonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
      rfl
    have hR : uliftYonedaEquiv.{u + 1}
        ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
          (uliftYoneda.{u + 1}.obj V)
          ((sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).obj V')
          (etaleIdentityPairOnRepresentable hX V ≫
            (sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).map a)) =
        ((sectionPairPostcomposition (𝟙 X.toSchPseudofunctor) a hX hX).hom.app (op V)) (diag V) := by
      rw [Adjunction.homEquiv_naturality_right, hetale_eq V, Equiv.apply_symm_apply]
      exact congrArg ((sectionPairPostcomposition (𝟙 X.toSchPseudofunctor) a hX hX).hom.app (op V))
        (Equiv.apply_symm_apply uliftYonedaEquiv.{u + 1} (diag V))
    rw [hL, hR]
    refine Sigma.ext ((Category.comp_id a.φ).trans (Category.id_comp a.φ).symm) (heq_of_eq ?_)
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    change ((diag V').2.hom.as.app T).toNatTrans.app
        (ULift.up (Discrete.mk (a.φ.hom.app T.as x.down.as))) ≫
        (a.α T.as x.down.as).inv =
      (a.α T.as x.down.as).inv ≫ ((diag V).2.hom.as.app T).toNatTrans.app x
    erw [hdiag_app V' T _, hdiag_app V T x, Category.id_comp, Category.comp_id]
  · intro V
    let P := (sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).obj V
    let f : uliftYoneda.{u + 1}.obj V ⟶
        (sheafToPresheaf J(X) (Type (u + 1))).obj P :=
      uliftYonedaEquiv.{u + 1}.symm (diag V)
    have hf : IsIso f := by
      have : ∀ W : (Site(X))ᵒᵖ, IsIso (f.app W) := by
        intro W
        have hα : ∀ (g : EtaleSiteHom W.unop V) (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
            (x : W.unop.V.obj.obj T),
            (g.α T x).hom = (g.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
          fun g T x =>
            congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
              (Pseudofunctor.StrongTrans.isoApp_hom g.iso ⟨T⟩)
        have hα_inv : ∀ (g : EtaleSiteHom W.unop V) (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
            (x : W.unop.V.obj.obj T),
            (g.α T x).inv = (g.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
          fun g T x =>
            congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
              (Pseudofunctor.StrongTrans.isoApp_inv g.iso ⟨T⟩)
        let invFun : (sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V hX hX).obj W →
            (uliftYoneda.{u + 1}.obj V).obj W := fun s =>
          ULift.up
            { φ := s.1
              iso := (Pseudofunctor.StrongTrans.rightUnitor W.unop.v).symm ≪≫ s.2.symm }
        refine ⟨TypeCat.ofHom invFun, ?_, ?_⟩
        · ext ⟨k⟩
          apply congrArg ULift.up
          refine EtaleSiteHom.ext_α (Category.comp_id k.φ) (fun T x => heq_of_eq ?_)
          rw [hα]
          change (((Pseudofunctor.StrongTrans.rightUnitor W.unop.v).symm ≪≫
              ((sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V hX hX).map k.op (diag V)).2.symm).hom.as.app
                ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
            (k.α T x).hom
          erw [Cat.Hom₂.comp_app]
          change ((Pseudofunctor.StrongTrans.rightUnitor W.unop.v).inv.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk x)) ≫
              ((k.α T x).hom ≫
                ((diag V).2.inv.as.app ⟨T⟩).toNatTrans.app
                  (ULift.up (Discrete.mk (k.φ.hom.app T x)))) =
            (k.α T x).hom
          erw [hrightUnitor_inv W.unop ⟨T⟩ _, hdiag_inv V ⟨T⟩ _, Category.comp_id, Category.id_comp]
        · ext ⟨φ, η⟩
          refine Sigma.ext (Category.comp_id φ) (heq_of_eq ?_)
          apply Iso.ext
          apply Pseudofunctor.StrongTrans.homCategory.ext
          intro T
          apply Cat.Hom₂.ext
          ext x
          change ((diag V).2.hom.as.app T).toNatTrans.app
              (ULift.up (Discrete.mk (φ.hom.app T.as x.down.as))) ≫
              (((invFun ⟨φ, η⟩).down).α T.as x.down.as).inv =
            (η.hom.as.app T).toNatTrans.app x
          rw [hα_inv]
          erw [hdiag_app V T _, Category.id_comp, Cat.Hom₂.comp_app,
            hrightUnitor_hom W.unop T x, Category.comp_id]
          rfl
      exact NatIso.isIso_of_isIso_app f
    have hEq : etaleIdentityPairOnRepresentable hX V =
        (presheafToSheaf J(X) (Type (u + 1))).map f ≫
          (sheafificationAdjunction J(X) (Type (u + 1))).counit.app P := by
      rw [hetale_eq V]
      exact (sheafificationAdjunction J(X) (Type (u + 1))).homEquiv_counit _ _ f
    rw [hEq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (Functor.map_isIso (presheafToSheaf J(X) (Type (u + 1))) f)
      (isIso_sheafificationAdjunction_counit P)

end HodgeAtoms.Stack

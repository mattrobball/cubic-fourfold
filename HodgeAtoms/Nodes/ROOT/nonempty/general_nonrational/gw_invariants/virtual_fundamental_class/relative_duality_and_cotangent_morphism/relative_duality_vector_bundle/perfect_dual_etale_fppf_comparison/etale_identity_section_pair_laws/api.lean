module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api

public noncomputable section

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


/-- Representables on the Deligne–Mumford étale site are sheaves of types. -/
theorem etale_yoneda_isSheaf (hX : IsDeligneMumford X) (V : Site(X)) :
    Presheaf.IsSheaf J(X) (yoneda.obj V) := by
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
  let P := (sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).obj V
  have hP : P.obj = sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V hX hX := by
    dsimp only [P]
    rw [sectionPairFunctor.eq_def]
  have hPSheaf : Presheaf.IsSheaf J(X) (sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V hX hX) := by
    rw [← hP]
    exact P.property
  let f : uliftYoneda.{u + 1}.obj V ⟶
      sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V hX hX :=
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
            ((((sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V hX hX).map k.op (diag V)).2.inv.as.app
                ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) = (k.α T x).hom
        erw [hrightUnitor_inv W.unop ⟨T⟩ _, Category.id_comp]
        have hi := sectionPairPresheaf_map_snd_inv_app (𝟙 X.toSchPseudofunctor) hX hX V k
          (diag V) ⟨T⟩ (ULift.up (Discrete.mk x))
        apply eq_of_heq
        refine hi.trans (heq_of_eq ?_)
        erw [hdiag_inv V ⟨T⟩ _, Category.comp_id]
        rfl
      · ext ⟨φ, η⟩
        refine Sigma.ext (Category.comp_id φ) (heq_of_eq ?_)
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        change (((sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V hX hX).map
          ((invFun ⟨φ, η⟩).down).op (diag V)).2.hom.as.app T).toNatTrans.app x =
            (η.hom.as.app T).toNatTrans.app x
        have hi := sectionPairPresheaf_map_snd_hom_app (𝟙 X.toSchPseudofunctor) hX hX V
          ((invFun ⟨φ, η⟩).down) (diag V) T x
        apply eq_of_heq
        refine hi.trans (heq_of_eq ?_)
        change ((diag V).2.hom.as.app T).toNatTrans.app
            (ULift.up (Discrete.mk (φ.hom.app T.as x.down.as))) ≫
            (((invFun ⟨φ, η⟩).down).α T.as x.down.as).inv =
          (η.hom.as.app T).toNatTrans.app x
        rw [hα_inv]
        erw [hdiag_app V T _, Category.id_comp, Cat.Hom₂.comp_app,
          hrightUnitor_hom W.unop T x, Category.comp_id]
        rfl
    exact NatIso.isIso_of_isIso_app f
  have hLift : Presheaf.IsSheaf J(X) (uliftYoneda.{u + 1}.obj V) :=
    (Presheaf.isSheaf_of_iso_iff (asIso f)).2 hPSheaf
  exact (Presheaf.isSheaf_of_iso_iff ((uliftYonedaIsoYoneda.{u + 1, u + 1}).app V)).1 hLift

end HodgeAtoms.Stack

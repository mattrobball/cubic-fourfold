module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_projection_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

lemma pointOfScheme_eq_quot_public {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (m : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor) (s : S) :
    dmFiniteTypeProperStacks.pointOfScheme X S m s =
    (show dmFiniteTypeProperStacks.points X from
      Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (m.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj ⟨⟨S.fromSpecResidueField s⟩⟩⟩) := by
  refine Quot.sound ⟨Spec (S.residueField s),
    ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).app _ ≪≫
    (Cat.Hom.toNatIso (m.naturality (S.fromSpecResidueField s).op.toLoc)).symm.app ⟨⟨𝟙 S⟩⟩ ≪≫
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId _)).symm.app _

private lemma schemeStack_sub {S₀ : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (schemeStack S₀).toSchPseudofunctor.obj ⟨b⟩} (m₁ m₂ : x ⟶ y) : m₁ = m₂ := by
  have hxy : x = y := HodgeAtoms.Stack.pt_injective (hom_eq (yoneda.obj S₀) m₁)
  subst hxy
  cases m₁ with | mk m₁ => cases m₂ with | mk m₂ =>
  cases m₁; cases m₂; rfl

private lemma categoricalPullback_schemeStack_sub
    {C : Cat.{u, u + 1}} {S₁ S₂ : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    (F₁ : (schemeStack S₁).toSchPseudofunctor.obj ⟨b⟩ ⟶ C)
    (F₂ : (schemeStack S₂).toSchPseudofunctor.obj ⟨b⟩ ⟶ C)
    {x y : CategoricalPullback F₁.toFunctor F₂.toFunctor} (m₁ m₂ : x ⟶ y) : m₁ = m₂ := by
  apply CategoricalPullback.hom_ext <;> exact schemeStack_sub _ _

private def natIso_of_components_subsingleton
    {C : Type*} [Category C] {D : Type*} [Category D]
    (hsub : ∀ {x y : D} (m₁ m₂ : x ⟶ y), m₁ = m₂)
    {F G : C ⥤ D} (app : ∀ X, F.obj X ≅ G.obj X) : F ≅ G :=
  NatIso.ofComponents app (fun _ => hsub _ _)

private lemma baseChange_hπ_obj
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A) :
    pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd =
      k ≫ yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B)
        (r_A.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qY))) := by
  have h := congrArg (fun τ : yoneda.obj A ⟶ yoneda.obj B => τ.app b k)
    (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B)
      (r_A.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qY))))
  exact h.symm

private lemma baseChange_hrA_snd_eq
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (schemeStack A_U).toSchPseudofunctor.obj b) :
    ((r_A.app b).toFunctor.obj
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)).app b).toFunctor.obj x)).snd =
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).app b).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.as.unop ⟶ B_U)) from ⟨⟨x.down.as ≫ p₂⟩⟩) := by
  rcases b with ⟨b⟩
  rcases x with ⟨⟨k⟩⟩
  have hpt :
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj ⟨⟨k ≫ p₁⟩⟩).snd =
      pt (yoneda.obj B)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).app ⟨b⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.unop ⟶ B_U)) from ⟨⟨k ≫ p₂⟩⟩)) := by
    change pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj ⟨⟨k ≫ p₁⟩⟩).snd =
      (k ≫ p₂) ≫ i
    rw [hπ b (k ≫ p₁), Category.assoc, Category.assoc, hsq]
  exact HodgeAtoms.Stack.pt_injective hpt

set_option backward.isDefEq.respectTransparency false in
private def baseChangeR_U
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i) :
    (schemeStack A_U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)) := by
  let P := HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁) ≫ r_A
  let a := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qY
  let b := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qY
  let p₂Map := HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₂)
  let iMap := HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)
  have h : P ≫ b ≅ p₂Map ≫ iMap := by
    refine Pseudofunctor.StrongTrans.isoMk (fun S => Cat.Hom.isoMk
      (NatIso.ofComponents (fun x => eqToIso
        (baseChange_hrA_snd_eq f qY r_A π hπ i p₁ p₂ hsq S x))
        (fun _ => schemeStack_sub _ _))) ?_
    intro S T w
    ext x
    exact schemeStack_sub _ _
  exact TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (iMap ≫ qY)
    (P ≫ a) p₂Map
    (α_ P a f ≪≫ Bicategory.whiskerLeftIso P (TauCeti.Stack.twoFiberProduct.iso f qY) ≪≫
      (α_ P b qY).symm ≪≫ Bicategory.whiskerRightIso h qY ≪≫ α_ p₂Map iMap qY)

set_option backward.isDefEq.respectTransparency false in
private lemma baseChangeR_U_iso_hom
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (schemeStack A_U).toSchPseudofunctor.obj S) :
    (((baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq).app S).toFunctor.obj x).iso.hom =
      ((r_A.app S).toFunctor.obj
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)).app S).toFunctor.obj x)).iso.hom ≫
        (qY.app S).toFunctor.map (eqToHom (baseChange_hrA_snd_eq f qY r_A π hπ i p₁ p₂ hsq S x)) := by
  change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma baseChangeR_U_nat_fst
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    {a₀ b₀ : LocallyDiscrete Scheme.{u}ᵒᵖ} (w : a₀ ⟶ b₀)
    (x : (schemeStack A_U).toSchPseudofunctor.obj a₀) :
    (((baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq).naturality w).hom.toNatTrans.app x).fst =
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)).vcomp
        r_A).naturality w).hom.toNatTrans.app x).fst := by
  let P := HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁) ≫ r_A
  let a := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qY
  change ((P ≫ a).naturality w).hom.toNatTrans.app x = _
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app P a w x]
  change ((P.naturality w).hom.toNatTrans.app x).fst ≫ 𝟙 _ = _
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private lemma twoFiberProduct_lift_comp_iso_hom
    {P Q R S : SchPseudofunctor.{u}}
    (f : P.StrongTrans R) (q : S.StrongTrans R) (i : Q.StrongTrans S) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (i ≫ q)).obj b) :
    let p₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (i ≫ q)
    let p₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (i ≫ q)
    (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f q p₁ (p₂ ≫ i)
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (i ≫ q) ≪≫ (α_ p₂ i q).symm) b x).hom =
      x.iso.hom := by
  change x.iso.hom ≫ 𝟙 _ = x.iso.hom
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private def baseChangeIProd
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {B_U : Scheme.{u}} (i : B_U ⟶ B) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} f
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY) :=
  let iMap := HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)
  let q_BU := iMap ≫ qY
  let p₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f q_BU
  let p₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f q_BU
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f qY p₁ (p₂ ≫ iMap)
    (TauCeti.Stack.twoFiberProduct.iso f q_BU ≪≫ (α_ p₂ iMap qY).symm)

set_option backward.isDefEq.respectTransparency false in
private lemma baseChangeIProd_nat_fst
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {a₀ b₀ : LocallyDiscrete Scheme.{u}ᵒᵖ} (w : a₀ ⟶ b₀)
    (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)).obj a₀) :
    (((baseChangeIProd f qY i).naturality w).hom.toNatTrans.app x).fst = 𝟙 _ :=
  TauCeti.Stack.twoFiberProduct.liftNaturality_hom_app_fst f qY _ _ _ w x

set_option backward.isDefEq.respectTransparency false in
private def baseChange_fwd
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    (T : Scheme.{u})
    (s : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback ((baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq).app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (r_A.app ⟨b⟩).toFunctor ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor :=
  { obj := fun c =>
      let p₁Map := HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)
      let iMap := HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)
      let q_BU := iMap.vcomp qY
      have hfsnd : ((r_A.app ⟨b⟩).toFunctor.obj ((p₁Map.app ⟨b⟩).toFunctor.obj c.fst)).snd =
          (((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor.obj c.snd).snd := by
        have h1 := baseChange_hrA_snd_eq f qY r_A π hπ i p₁ p₂ hsq ⟨b⟩ c.fst
        have h2 : c.fst.down.as ≫ p₂ = ((s.app ⟨b⟩).toFunctor.obj c.snd).snd.down.as :=
          hom_eq (yoneda.obj B_U) c.iso.hom.snd
        rw [h1]
        have hpt :
            pt (yoneda.obj B)
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).app ⟨b⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (b.unop ⟶ B_U)) from
                  ⟨⟨c.fst.down.as ≫ p₂⟩⟩)) =
            pt (yoneda.obj B)
              (((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor.obj c.snd).snd := by
          change (c.fst.down.as ≫ p₂) ≫ i =
            ((s.app ⟨b⟩).toFunctor.obj c.snd).snd.down.as ≫ i
          rw [h2]
        exact HodgeAtoms.Stack.pt_injective hpt
      ⟨(p₁Map.app ⟨b⟩).toFunctor.obj c.fst, c.snd,
        CategoricalPullback.mkIso
          ((CategoricalPullback.π₁ (f.app ⟨b⟩).toFunctor (q_BU.app ⟨b⟩).toFunctor).mapIso c.iso)
          (eqToIso hfsnd)
          (by
            have hw := c.iso.hom.w
            rw [baseChangeR_U_iso_hom f qY r_A π hπ i p₁ p₂ hsq ⟨b⟩ c.fst] at hw
            change (f.app ⟨b⟩).toFunctor.map c.iso.hom.fst ≫
                ((s.app ⟨b⟩).toFunctor.obj c.snd).iso.hom =
              (((r_A.app ⟨b⟩).toFunctor.obj ((p₁Map.app ⟨b⟩).toFunctor.obj c.fst)).iso.hom ≫
                (qY.app ⟨b⟩).toFunctor.map (eqToHom (baseChange_hrA_snd_eq f qY r_A π hπ i p₁ p₂ hsq ⟨b⟩ c.fst))) ≫
                (qY.app ⟨b⟩).toFunctor.map ((iMap.app ⟨b⟩).toFunctor.map c.iso.hom.snd) at hw
            have hi : (((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor.obj c.snd).iso.hom =
                ((s.app ⟨b⟩).toFunctor.obj c.snd).iso.hom :=
              twoFiberProduct_lift_comp_iso_hom f qY iMap ⟨b⟩ ((s.app ⟨b⟩).toFunctor.obj c.snd)
            rw [hi]
            change (f.app ⟨b⟩).toFunctor.map c.iso.hom.fst ≫
                ((s.app ⟨b⟩).toFunctor.obj c.snd).iso.hom =
              ((r_A.app ⟨b⟩).toFunctor.obj ((p₁Map.app ⟨b⟩).toFunctor.obj c.fst)).iso.hom ≫
                (qY.app ⟨b⟩).toFunctor.map (eqToHom hfsnd)
            rw [hw, Category.assoc, ← CategoryTheory.Functor.map_comp]
            exact congrArg (_ ≫ (qY.app ⟨b⟩).toFunctor.map ·) (schemeStack_sub _ _))⟩
    map := fun k =>
      ⟨((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)).app ⟨b⟩).toFunctor.map k.fst,
       k.snd, by
         apply CategoricalPullback.hom_ext
         · have h := congrArg CategoricalPullback.Hom.fst k.w
           exact h
         · exact schemeStack_sub _ _⟩
    map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact schemeStack_sub _ _
    map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact schemeStack_sub _ _ }

set_option backward.isDefEq.respectTransparency false in
/-- Apply a category-generic lifting operation to each compatible pair indexed by `d`. -/
private def baseChange_liftK
    {C : Type*} [Category C]
    {A B B_U A_U S : C} (π : A ⟶ B) (i : B_U ⟶ B)
    (lift : ∀ {R : C} (h : R ⟶ A) (k : R ⟶ B_U), h ≫ π = k ≫ i → (R ⟶ A_U))
    {D : Type*} (h : D → (S ⟶ A)) (k : D → (S ⟶ B_U))
    (hcompat : ∀ d, h d ≫ π = k d ≫ i) (d : D) :
    S ⟶ A_U :=
  lift (h d) (k d) (hcompat d)

set_option backward.isDefEq.respectTransparency false in
private lemma baseChange_lift_p₁
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A)
    (lift : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U), h ≫ π = k ≫ i → (S ⟶ A_U))
    (hlift_fst : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U) (hw : h ≫ π = k ≫ i),
      lift h k hw ≫ p₁ = h)
    (T : Scheme.{u})
    (s : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)))
    (b : Scheme.{u}ᵒᵖ)
    (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) :
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)).app ⟨b⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (b.unop ⟶ A_U)) from
        ⟨⟨baseChange_liftK π i lift
          (fun (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
            ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) => d.fst.down.as)
          (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
          (fun d => by
            have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                d.fst.down.as ≫ π := hπ b d.fst.down.as
            have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
              hom_eq (yoneda.obj B) d.iso.hom.snd
            exact h1.symm.trans h2)
          d⟩⟩) = d.fst := by
  have hpt : pt (yoneda.obj A)
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)).app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A_U)) from
          ⟨⟨baseChange_liftK π i lift
            (fun (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
              ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) => d.fst.down.as)
            (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
            (fun d => by
              have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                  d.fst.down.as ≫ π := hπ b d.fst.down.as
              have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                  ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
                hom_eq (yoneda.obj B) d.iso.hom.snd
              exact h1.symm.trans h2)
            d⟩⟩)) = pt (yoneda.obj A) d.fst := by
    change baseChange_liftK π i lift
        (fun (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
          ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) => d.fst.down.as)
        (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
        (fun d => by
          have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
              d.fst.down.as ≫ π := hπ b d.fst.down.as
          have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
              ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
            hom_eq (yoneda.obj B) d.iso.hom.snd
          exact h1.symm.trans h2)
        d ≫ p₁ = d.fst.down.as
    dsimp only [baseChange_liftK]
    exact hlift_fst _ _ _
  exact HodgeAtoms.Stack.pt_injective hpt

set_option backward.isDefEq.respectTransparency false in
private lemma baseChange_lift_p₂
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₂ : A_U ⟶ B_U)
    (lift : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U), h ≫ π = k ≫ i → (S ⟶ A_U))
    (hlift_snd : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U) (hw : h ≫ π = k ≫ i),
      lift h k hw ≫ p₂ = k)
    (T : Scheme.{u})
    (s : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)))
    (b : Scheme.{u}ᵒᵖ)
    (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) :
    (show ULift.{u + 1} (Discrete (b.unop ⟶ B_U)) from
      ⟨⟨baseChange_liftK π i lift
        (fun (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
          ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) => d.fst.down.as)
        (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
        (fun d => by
          have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
              d.fst.down.as ≫ π := hπ b d.fst.down.as
          have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
              ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
            hom_eq (yoneda.obj B) d.iso.hom.snd
          exact h1.symm.trans h2)
        d ≫ p₂⟩⟩) =
      ((s.app ⟨b⟩).toFunctor.obj d.snd).snd := by
  have hpt : pt (yoneda.obj B_U)
      (show ULift.{u + 1} (Discrete (b.unop ⟶ B_U)) from
        ⟨⟨baseChange_liftK π i lift
          (fun (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
            ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) => d.fst.down.as)
          (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
          (fun d => by
            have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                d.fst.down.as ≫ π := hπ b d.fst.down.as
            have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
              hom_eq (yoneda.obj B) d.iso.hom.snd
            exact h1.symm.trans h2)
          d ≫ p₂⟩⟩) =
      pt (yoneda.obj B_U)
        (show ULift.{u + 1} (Discrete (b.unop ⟶ B_U)) from
          ⟨⟨((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as⟩⟩) := by
    change baseChange_liftK π i lift
        (fun (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
          ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) => d.fst.down.as)
        (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
        (fun d => by
          have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
              d.fst.down.as ≫ π := hπ b d.fst.down.as
          have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
              ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
            hom_eq (yoneda.obj B) d.iso.hom.snd
          exact h1.symm.trans h2)
        d ≫ p₂ =
      ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as
    dsimp only [baseChange_liftK]
    exact hlift_snd _ _ _
  exact HodgeAtoms.Stack.pt_injective hpt

set_option backward.isDefEq.respectTransparency false in
private def baseChange_bwd
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    (lift : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U), h ≫ π = k ≫ i → (S ⟶ A_U))
    (hlift_fst : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U) (hw : h ≫ π = k ≫ i),
      lift h k hw ≫ p₁ = h)
    (hlift_snd : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U) (hw : h ≫ π = k ≫ i),
      lift h k hw ≫ p₂ = k)
    (hpb_ext : ∀ {S : Scheme.{u}} {m₁ m₂ : S ⟶ A_U}, m₁ ≫ p₁ = m₂ ≫ p₁ → m₁ ≫ p₂ = m₂ ≫ p₂ → m₁ = m₂)
    (T : Scheme.{u})
    (s : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (r_A.app ⟨b⟩).toFunctor ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq).app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
  let liftK (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
      ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) : b.unop ⟶ A_U :=
    baseChange_liftK π i lift
      (fun d => d.fst.down.as)
      (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
      (fun d => by
        have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
            d.fst.down.as ≫ π := hπ b d.fst.down.as
        have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
            ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
          hom_eq (yoneda.obj B) d.iso.hom.snd
        exact h1.symm.trans h2)
      d
  { obj := fun d =>
      let p₁Map := HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)
      have hp₁ : (p₁Map.app ⟨b⟩).toFunctor.obj ⟨⟨liftK d⟩⟩ = d.fst :=
        baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d
      ⟨⟨⟨liftK d⟩⟩, d.snd,
        CategoricalPullback.mkIso
          ((CategoricalPullback.π₁ (f.app ⟨b⟩).toFunctor (qY.app ⟨b⟩).toFunctor).mapIso
            ((r_A.app ⟨b⟩).toFunctor.mapIso (eqToIso hp₁)) ≪≫
            (CategoricalPullback.π₁ (f.app ⟨b⟩).toFunctor (qY.app ⟨b⟩).toFunctor).mapIso d.iso)
          (eqToIso (by
            change (show ULift.{u + 1} (Discrete (b.unop ⟶ B_U)) from
              ⟨⟨liftK d ≫ p₂⟩⟩) = ((s.app ⟨b⟩).toFunctor.obj d.snd).snd
            exact baseChange_lift_p₂ f qY r_A π hπ i p₂ lift hlift_snd T s b d))
          (by
            let iMap := HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)
            have hw1 := ((r_A.app ⟨b⟩).toFunctor.map (eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d))).w
            have hw2 := d.iso.hom.w
            have hi : (((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor.obj d.snd).iso.hom =
                ((s.app ⟨b⟩).toFunctor.obj d.snd).iso.hom :=
              twoFiberProduct_lift_comp_iso_hom f qY iMap ⟨b⟩ ((s.app ⟨b⟩).toFunctor.obj d.snd)
            rw [hi] at hw2
            rw [baseChangeR_U_iso_hom]
            change (f.app ⟨b⟩).toFunctor.map
                (((r_A.app ⟨b⟩).toFunctor.map (eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d))).fst ≫ d.iso.hom.fst) ≫
                ((s.app ⟨b⟩).toFunctor.obj d.snd).iso.hom =
              (((r_A.app ⟨b⟩).toFunctor.obj ((p₁Map.app ⟨b⟩).toFunctor.obj ⟨⟨liftK d⟩⟩)).iso.hom ≫
                (qY.app ⟨b⟩).toFunctor.map (eqToHom (baseChange_hrA_snd_eq f qY r_A π hπ i p₁ p₂ hsq ⟨b⟩ ⟨⟨liftK d⟩⟩))) ≫
              (qY.app ⟨b⟩).toFunctor.map ((iMap.app ⟨b⟩).toFunctor.map (eqToHom (baseChange_lift_p₂ f qY r_A π hπ i p₂ lift hlift_snd T s b d)))
            rw [CategoryTheory.Functor.map_comp, Category.assoc, hw2, ← Category.assoc, hw1,
              Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
              ← CategoryTheory.Functor.map_comp]
            exact congrArg (_ ≫ (qY.app ⟨b⟩).toFunctor.map ·) (schemeStack_sub _ _))⟩
    map := fun {d₁ d₂} k =>
      have hlift_eq : liftK d₁ = liftK d₂ := by
        apply hpb_ext
        · dsimp only [liftK, baseChange_liftK]
          rw [hlift_fst, hlift_fst]
          exact hom_eq (yoneda.obj A) k.fst
        · dsimp only [liftK, baseChange_liftK]
          rw [hlift_snd, hlift_snd]
          exact hom_eq (yoneda.obj B_U) ((s.app ⟨b⟩).toFunctor.map k.snd).snd
      ⟨eqToHom (congrArg (fun m => (⟨⟨m⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ A_U)))) hlift_eq),
       k.snd, by
         let p₁Map := HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)
         apply CategoricalPullback.hom_ext
         · have hk1 := congrArg CategoricalPullback.Hom.fst k.w
           rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at hk1
           change ((r_A.app ⟨b⟩).toFunctor.map ((p₁Map.app ⟨b⟩).toFunctor.map (eqToHom _))).fst ≫
               (((r_A.app ⟨b⟩).toFunctor.map (eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d₂))).fst ≫ d₂.iso.hom.fst) =
             (((r_A.app ⟨b⟩).toFunctor.map (eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d₁))).fst ≫ d₁.iso.hom.fst) ≫
               ((s.app ⟨b⟩).toFunctor.map k.snd).fst
           rw [← Category.assoc, ← CategoricalPullback.comp_fst, ← CategoryTheory.Functor.map_comp,
             show (p₁Map.app ⟨b⟩).toFunctor.map (eqToHom _) ≫ eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d₂) =
                 eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d₁) ≫ k.fst from schemeStack_sub _ _,
             CategoryTheory.Functor.map_comp, CategoricalPullback.comp_fst, Category.assoc,
             hk1, Category.assoc]
           rfl
         · exact schemeStack_sub _ _⟩
    map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact schemeStack_sub _ _
    map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact schemeStack_sub _ _ }

set_option backward.isDefEq.respectTransparency false in
private def baseChange_pbEq
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    (lift : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U), h ≫ π = k ≫ i → (S ⟶ A_U))
    (hlift_fst : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U) (hw : h ≫ π = k ≫ i),
      lift h k hw ≫ p₁ = h)
    (hlift_snd : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U) (hw : h ≫ π = k ≫ i),
      lift h k hw ≫ p₂ = k)
    (hpb_ext : ∀ {S : Scheme.{u}} {m₁ m₂ : S ⟶ A_U}, m₁ ≫ p₁ = m₂ ≫ p₁ → m₁ ≫ p₂ = m₂ ≫ p₂ → m₁ = m₂)
    (T : Scheme.{u})
    (s : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)))
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback ((baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq).app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ≌
      CategoricalPullback (r_A.app ⟨b⟩).toFunctor ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor :=
  { functor := baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b
    inverse := baseChange_bwd f qY r_A π hπ i p₁ p₂ hsq lift hlift_fst hlift_snd hpb_ext T s b
    unitIso := NatIso.ofComponents (fun c =>
      have hc_eq : c.fst =
          ⟨⟨baseChange_liftK π i lift
            (fun (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
              ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) => d.fst.down.as)
            (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
            (fun d => by
              have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                  d.fst.down.as ≫ π := hπ b d.fst.down.as
              have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                  ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
                hom_eq (yoneda.obj B) d.iso.hom.snd
              exact h1.symm.trans h2)
            ((baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b).obj c)⟩⟩ := by
        have hraw : c.fst.down.as =
            baseChange_liftK π i lift
              (fun (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
                ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) => d.fst.down.as)
              (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
              (fun d => by
                have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                    d.fst.down.as ≫ π := hπ b d.fst.down.as
                have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                    ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
                  hom_eq (yoneda.obj B) d.iso.hom.snd
                exact h1.symm.trans h2)
              ((baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b).obj c) := by
          apply hpb_ext
          · exact (hlift_fst _ _ _).symm
          · exact (hom_eq (yoneda.obj B_U) c.iso.hom.snd).trans (hlift_snd _ _ _).symm
        have hpt : pt (yoneda.obj A_U) c.fst =
            pt (yoneda.obj A_U)
              (show ULift.{u + 1} (Discrete (b.unop ⟶ A_U)) from
                ⟨⟨baseChange_liftK π i lift
                  (fun (d : CategoricalPullback (r_A.app ⟨b⟩).toFunctor
                    ((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor) => d.fst.down.as)
                  (fun d => ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as)
                  (fun d => by
                    have h1 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                        d.fst.down.as ≫ π := hπ b d.fst.down.as
                    have h2 : pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj d.fst).snd =
                        ((s.app ⟨b⟩).toFunctor.obj d.snd).snd.down.as ≫ i :=
                      hom_eq (yoneda.obj B) d.iso.hom.snd
                    exact h1.symm.trans h2)
                  ((baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b).obj c)⟩⟩) := by
          change c.fst.down.as = _
          exact hraw
        exact HodgeAtoms.Stack.pt_injective hpt
      CategoricalPullback.mkIso (eqToIso hc_eq) (Iso.refl _) (by
        let p₁Map := HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)
        apply CategoricalPullback.hom_ext
        · change ((r_A.app ⟨b⟩).toFunctor.map ((p₁Map.app ⟨b⟩).toFunctor.map (eqToHom hc_eq))).fst ≫
              (((r_A.app ⟨b⟩).toFunctor.map
                (eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b
                  ((baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b).obj c)))).fst ≫
                c.iso.hom.fst) = c.iso.hom.fst ≫ ((s.app ⟨b⟩).toFunctor.map (𝟙 c.snd)).fst
          rw [((s.app ⟨b⟩).toFunctor.map_id c.snd), ← Category.assoc,
            ← CategoricalPullback.comp_fst, ← CategoryTheory.Functor.map_comp,
            show (p₁Map.app ⟨b⟩).toFunctor.map (eqToHom hc_eq) ≫
                eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b
                  ((baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b).obj c)) = 𝟙 _ from schemeStack_sub _ _,
            CategoryTheory.Functor.map_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        · exact schemeStack_sub _ _))
      (fun _ => by apply CategoricalPullback.hom_ext <;> exact schemeStack_sub _ _)
    counitIso := NatIso.ofComponents (fun d =>
      CategoricalPullback.mkIso (eqToIso (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d)) (Iso.refl _) (by
        apply CategoricalPullback.hom_ext
        · change ((r_A.app ⟨b⟩).toFunctor.map
              (eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d))).fst ≫ d.iso.hom.fst =
            (((r_A.app ⟨b⟩).toFunctor.map
              (eqToHom (baseChange_lift_p₁ f qY r_A π hπ i p₁ lift hlift_fst T s b d))).fst ≫ d.iso.hom.fst) ≫
              (((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor.map (𝟙 d.snd)).fst
          rw [((s.vcomp (baseChangeIProd f qY i)).app ⟨b⟩).toFunctor.map_id]
          exact (Category.comp_id _).symm
        · exact schemeStack_sub _ _))
      (fun _ => by apply CategoricalPullback.hom_ext <;> exact schemeStack_sub _ _)
    functor_unitIso_comp := fun _ => by apply CategoricalPullback.hom_ext <;> exact schemeStack_sub _ _ }

set_option backward.isDefEq.respectTransparency false in
private lemma baseChange_hsi_inv
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    (T : Scheme.{u})
    (s : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
    (((s.vcomp (baseChangeIProd f qY i)).naturality u.toLoc).inv.toNatTrans.app y).fst =
      ((s.naturality u.toLoc).inv.toNatTrans.app y).fst := by
  let iProd := baseChangeIProd f qY i
  have hc := congrArg CategoricalPullback.Hom.fst
    (Pseudofunctor.StrongTrans.comp_naturality_hom_app s iProd u.toLoc y)
  rw [CategoricalPullback.comp_fst] at hc
  have hifst := baseChangeIProd_nat_fst f qY i u.toLoc ((s.app ⟨b⟩).toFunctor.obj y)
  have hc' : (((s.vcomp iProd).naturality u.toLoc).hom.toNatTrans.app y).fst =
      ((s.naturality u.toLoc).hom.toNatTrans.app y).fst :=
    hc.trans (by rw [hifst]; erw [Category.comp_id]; rfl)
  have hinv1 := congrArg CategoricalPullback.Hom.fst
    (Cat.Hom.hom_inv_id_toNatTrans_app ((s.vcomp iProd).naturality u.toLoc) y)
  have hinv2 := congrArg CategoricalPullback.Hom.fst
    (Cat.Hom.hom_inv_id_toNatTrans_app (s.naturality u.toLoc) y)
  rw [CategoricalPullback.comp_fst] at hinv1 hinv2
  have : IsIso (((s.vcomp iProd).naturality u.toLoc).hom.toNatTrans.app y).fst :=
    ⟨⟨(((s.vcomp iProd).naturality u.toLoc).inv.toNatTrans.app y).fst, hinv1,
      congrArg CategoricalPullback.Hom.fst
        (Cat.Hom.inv_hom_id_toNatTrans_app ((s.vcomp iProd).naturality u.toLoc) y)⟩⟩
  exact (cancel_epi _).mp (hinv1.trans (hc' ▸ hinv2).symm)

set_option backward.isDefEq.respectTransparency false in
private lemma baseChange_hFwdNat_w
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    (T : Scheme.{u})
    (s : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (c : CategoricalPullback ((baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq).app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor) :
    ((r_A.app ⟨b'⟩).toFunctor.map
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)).naturality
          u.toLoc).hom.toNatTrans.app c.fst)).fst ≫
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_A (s.vcomp (baseChangeIProd f qY i)) u).obj
        ((baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b).obj c)).iso.hom.fst =
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq) s u).obj c).iso.hom.fst := by
  let p₁Map := HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)
  let r_U := baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq
  let iProd := baseChangeIProd f qY i
  have h1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_A (s.vcomp iProd) u).obj
      ((baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b).obj c)).iso.hom.fst =
      ((r_A.naturality u.toLoc).hom.toNatTrans.app ((p₁Map.app ⟨b⟩).toFunctor.obj c.fst)).fst ≫
      (X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom.fst ≫
      (((s.vcomp iProd).naturality u.toLoc).inv.toNatTrans.app c.snd).fst := by
    have h := congrArg CategoricalPullback.Hom.fst
      (twoFibreProduct_map_obj_iso_hom.{u, u + 1} r_A (s.vcomp iProd) u
        ((baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b).obj c))
    rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h
    exact h
  have h2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_U s u).obj c).iso.hom.fst =
      ((r_U.naturality u.toLoc).hom.toNatTrans.app c.fst).fst ≫
      (X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom.fst ≫
      ((s.naturality u.toLoc).inv.toNatTrans.app c.snd).fst := by
    have h := congrArg CategoricalPullback.Hom.fst
      (twoFibreProduct_map_obj_iso_hom.{u, u + 1} r_U s u c)
    rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h
    exact h
  have hcomp : (((p₁Map.vcomp r_A).naturality u.toLoc).hom.toNatTrans.app c.fst).fst =
      ((r_A.app ⟨b'⟩).toFunctor.map ((p₁Map.naturality u.toLoc).hom.toNatTrans.app c.fst)).fst ≫
      ((r_A.naturality u.toLoc).hom.toNatTrans.app ((p₁Map.app ⟨b⟩).toFunctor.obj c.fst)).fst := by
    have h := congrArg CategoricalPullback.Hom.fst
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app p₁Map r_A u.toLoc c.fst)
    rw [CategoricalPullback.comp_fst] at h
    exact h
  have hsi_inv := baseChange_hsi_inv f qY i T s u c.snd
  have hrU_nat_fst := baseChangeR_U_nat_fst f qY r_A π hπ i p₁ p₂ hsq u.toLoc c.fst
  rw [h1, h2, hrU_nat_fst, hsi_inv, ← Category.assoc, ← hcomp]

set_option backward.isDefEq.respectTransparency false in
private def baseChange_hFwdNat_app
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    (T : Scheme.{u})
    (s : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (c : CategoricalPullback ((baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq).app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor) :
    (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq) s u ⋙
        baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b').obj c ≅
      (baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_A (s.vcomp (baseChangeIProd f qY i)) u).obj c :=
  let p₁Map := HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)
  CategoricalPullback.mkIso ((Cat.Hom.toNatIso (p₁Map.naturality u.toLoc)).app c.fst)
    (Iso.refl _) (by
      apply CategoricalPullback.hom_ext
      · change ((r_A.app ⟨b'⟩).toFunctor.map ((p₁Map.naturality u.toLoc).hom.toNatTrans.app c.fst)).fst ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_A (s.vcomp (baseChangeIProd f qY i)) u).obj
              ((baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b).obj c)).iso.hom.fst =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq) s u).obj c).iso.hom.fst ≫
            (((s.vcomp (baseChangeIProd f qY i)).app ⟨b'⟩).toFunctor.map (𝟙 _)).fst
        rw [((s.vcomp (baseChangeIProd f qY i)).app ⟨b'⟩).toFunctor.map_id]
        change _ = ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq) s u).obj c).iso.hom.fst ≫ 𝟙 _
        rw [Category.comp_id]
        exact baseChange_hFwdNat_w f qY r_A π hπ i p₁ p₂ hsq T s u c
      · exact schemeStack_sub _ _)

set_option backward.isDefEq.respectTransparency false in
private def baseChange_hFwdNat
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    (T : Scheme.{u})
    (s : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY)))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq) s u ⋙
        baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b' ≅
      baseChange_fwd f qY r_A π hπ i p₁ p₂ hsq T s b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_A (s.vcomp (baseChangeIProd f qY i)) u :=
  natIso_of_components_subsingleton
    (fun m₁ m₂ => categoricalPullback_schemeStack_sub
      (r_A.app ⟨b'⟩) ((s.vcomp (baseChangeIProd f qY i)).app ⟨b'⟩) m₁ m₂)
    (fun c => baseChange_hFwdNat_app f qY r_A π hπ i p₁ p₂ hsq T s u c)

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeR_U_rep
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (π : A ⟶ B)
    (hπ : ∀ (b : Scheme.{u}ᵒᵖ) (k : b.unop ⟶ A),
      pt (yoneda.obj B) ((r_A.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ A)) from ⟨⟨k⟩⟩)).snd = k ≫ π)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    {A_U : Scheme.{u}} (p₁ : A_U ⟶ A) (p₂ : A_U ⟶ B_U) (hsq : p₁ ≫ π = p₂ ≫ i)
    (lift : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U), h ≫ π = k ≫ i → (S ⟶ A_U))
    (hlift_fst : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U) (hw : h ≫ π = k ≫ i),
      lift h k hw ≫ p₁ = h)
    (hlift_snd : ∀ {S : Scheme.{u}} (h : S ⟶ A) (k : S ⟶ B_U) (hw : h ≫ π = k ≫ i),
      lift h k hw ≫ p₂ = k)
    (hpb_ext : ∀ {S : Scheme.{u}} {m₁ m₂ : S ⟶ A_U}, m₁ ≫ p₁ = m₂ ≫ p₁ → m₁ ≫ p₂ = m₂ ≫ p₂ → m₁ = m₂)
    {Q : BaseHomProperty.{u}}
    (hQ : IsRepresentableWith Q r_A) :
    IsRepresentableWith Q (baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq) := by
  classical
  let q_BU : (schemeStack B_U).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY
  let r_U := baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq
  let iProd := baseChangeIProd f qY i
  refine ⟨(schemeStack A_U).isGroupoid,
    twoFibreProduct_isGroupoid.{u, u + 1} f q_BU X.isGroupoid (schemeStack B_U).isGroupoid, fun T s => ?_⟩
  obtain ⟨RA, hRA⟩ := hQ.2.2 T (s.vcomp iProd)
  let pbEq (b : Scheme.{u}ᵒᵖ) := baseChange_pbEq f qY r_A π hπ i p₁ p₂ hsq lift hlift_fst hlift_snd hpb_ext T s b
  let bwd (b : Scheme.{u}ᵒᵖ) := baseChange_bwd f qY r_A π hπ i p₁ p₂ hsq lift hlift_fst hlift_snd hpb_ext T s b
  let hBwdNat {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_A (s.vcomp iProd) u ⋙ bwd b' ≅
        bwd b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_U s u :=
    natIso_of_components_subsingleton
      (fun m₁ m₂ => categoricalPullback_schemeStack_sub (r_U.app ⟨b'⟩) (s.app ⟨b'⟩) m₁ m₂)
      (fun d =>
        (bwd b').mapIso
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_A (s.vcomp iProd) u).mapIso ((pbEq b).counitIso.symm.app d)) ≪≫
        (bwd b').mapIso ((baseChange_hFwdNat f qY r_A π hπ i p₁ p₂ hsq T s u).symm.app ((bwd b).obj d)) ≪≫
        (pbEq b').unitIso.symm.app ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} r_U s u).obj ((bwd b).obj d)))
  let R' : SpaceRep r_U s :=
    { space := RA.space
      isAlgebraicSpace := RA.isAlgebraicSpace
      equiv := fun b => RA.equiv b ⋙ bwd b
      isEquivalence := fun b =>
        let : (RA.equiv b).IsEquivalence := RA.isEquivalence b
        ((RA.equiv b).asEquivalence.trans (pbEq b).symm).isEquivalence_functor
      naturality := fun {b b'} u =>
        natIso_of_components_subsingleton
          (fun m₁ m₂ => categoricalPullback_schemeStack_sub (r_U.app ⟨b'⟩) (s.app ⟨b'⟩) m₁ m₂)
          (fun x =>
            (bwd b').mapIso ((RA.naturality u).app x) ≪≫
              (hBwdNat u).app ((RA.equiv b).obj x)) }
  have hbase : R'.toBase = RA.toBase := by ext b x; rfl
  exact ⟨R', hbase.symm ▸ hRA⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_atlas_base_change_step1
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (hrAE : IsRepresentableWith (HoldsViaSome @Etale) r_A)
    (hrAS : IsRepresentableWith (HoldsViaSome @Surjective) r_A)
    {B_U : Scheme.{u}} (i : B_U ⟶ B) :
    let π : A ⟶ B := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B)
      (r_A.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qY)))
    let q_BU : (schemeStack B_U).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY
    ∃ r_U : (schemeStack (Limits.pullback π i : Scheme.{u})).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f q_BU),
      IsRepresentableWith (HoldsViaSome @Etale) r_U ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r_U ∧
      ∀ c : (Limits.pullback π i : Scheme.{u}),
        dmFiniteTypeProperStacks.pointOfScheme X (Limits.pullback π i : Scheme.{u})
          (r_U.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f q_BU)) c =
        dmFiniteTypeProperStacks.pointOfScheme X A
          (r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qY))
          ((Limits.pullback.fst π i).base c) := by
  intro π q_BU
  have hπ := baseChange_hπ_obj f qY r_A
  let A_U : Scheme.{u} := Limits.pullback π i
  let p₁ : A_U ⟶ A := Limits.pullback.fst π i
  let p₂ : A_U ⟶ B_U := Limits.pullback.snd π i
  have hsq : p₁ ≫ π = p₂ ≫ i := Limits.pullback.condition
  let r_U := baseChangeR_U f qY r_A π hπ i p₁ p₂ hsq
  refine ⟨r_U,
    baseChangeR_U_rep f qY r_A π hπ i p₁ p₂ hsq
      (fun h k hw => Limits.pullback.lift h k hw)
      (fun _ _ _ => Limits.pullback.lift_fst _ _ _)
      (fun _ _ _ => Limits.pullback.lift_snd _ _ _)
      (fun h1 h2 => Limits.pullback.hom_ext h1 h2) hrAE,
    baseChangeR_U_rep f qY r_A π hπ i p₁ p₂ hsq
      (fun h k hw => Limits.pullback.lift h k hw)
      (fun _ _ _ => Limits.pullback.lift_fst _ _ _)
      (fun _ _ _ => Limits.pullback.lift_snd _ _ _)
      (fun h1 h2 => Limits.pullback.hom_ext h1 h2) hrAS,
    fun c => ?_⟩
  let kc := A_U.residueField c
  let ka := A.residueField (p₁.base c)
  let φres : Spec kc ⟶ Spec ka := Spec.map (p₁.residueFieldMap c)
  have hcomm : φres ≫ A.fromSpecResidueField (p₁.base c) = A_U.fromSpecResidueField c ≫ p₁ :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField p₁ c
  rw [pointOfScheme_eq_quot_public, pointOfScheme_eq_quot_public]
  refine Quot.sound ⟨Spec kc, ⟨kc, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, φres, ⟨?_⟩⟩
  refine (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op (Spec kc))))).app _ ≪≫ ?_
  have hobj_eq :
      ((r_U.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f q_BU)).app (.mk (op (Spec kc)))).toFunctor.obj
        ⟨⟨A_U.fromSpecResidueField c⟩⟩ =
      ((r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qY)).app (.mk (op (Spec kc)))).toFunctor.obj
        (((schemeStack A).toSchPseudofunctor.map φres.op.toLoc).toFunctor.obj
          ⟨⟨A.fromSpecResidueField (p₁.base c)⟩⟩) := by
    change ((r_A.app (.mk (op (Spec kc)))).toFunctor.obj ⟨⟨A_U.fromSpecResidueField c ≫ p₁⟩⟩).fst =
      ((r_A.app (.mk (op (Spec kc)))).toFunctor.obj ⟨⟨φres ≫ A.fromSpecResidueField (p₁.base c)⟩⟩).fst
    rw [hcomm]
  exact eqToIso hobj_eq ≪≫
    (Cat.Hom.toNatIso ((r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qY)).naturality φres.op.toLoc)).app _

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_atlas_base_change_step2
    {X Y W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (t : StackInGroupoids.Hom W Y)
    {B_U : Scheme.{u}}
    (q_U : (schemeStack B_U).toSchPseudofunctor.StrongTrans W.toSchPseudofunctor)
    (hqUE : IsRepresentableWith (HoldsViaSome @Etale) q_U)
    (hqUS : IsRepresentableWith (HoldsViaSome @Surjective) q_U)
    {A_U : Scheme.{u}}
    (r_U' : (schemeStack A_U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (q_U.vcomp t)))
    (hrU'E : IsRepresentableWith (HoldsViaSome @Etale) r_U')
    (hrU'S : IsRepresentableWith (HoldsViaSome @Surjective) r_U') :
    ∃ p_U : (schemeStack A_U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t),
      IsRepresentableWith (HoldsViaSome @Etale) p_U ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p_U ∧
      ∀ c : A_U,
        dmFiniteTypeProperStacks.pointOfScheme X A_U
          (p_U.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) c =
        dmFiniteTypeProperStacks.pointOfScheme X A_U
          (r_U'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (q_U.vcomp t))) c := by
  classical
  let p₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (q_U ≫ t)
  let p₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (q_U ≫ t)
  let pbU := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f t p₁ (p₂ ≫ q_U)
    (TauCeti.Stack.twoFiberProduct.iso f (q_U ≫ t) ≪≫ (α_ p₂ q_U t).symm)
  have hpbU_iso_hom (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (q_U ≫ t)).obj b) :
      ((pbU.app b).toFunctor.obj x).iso.hom = x.iso.hom :=
    twoFiberProduct_lift_comp_iso_hom f t q_U b x
  have hpbU_rep : ∀ {Q : BaseHomProperty.{u}},
      IsRepresentableWith Q q_U → IsRepresentableWith Q pbU := by
    intro Q hQ
    refine ⟨twoFibreProduct_isGroupoid.{u, u + 1} f (q_U.vcomp t) X.isGroupoid (schemeStack B_U).isGroupoid,
      twoFibreProduct_isGroupoid.{u, u + 1} f t X.isGroupoid W.isGroupoid, fun S s => ?_⟩
    let sW := s.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)
    obtain ⟨Rq, hRq⟩ := hQ.2.2 S sW
    have hsubR : ∀ (B₀ : Scheme.{u})
        {x₁ x₂ : CategoricalPullback (q_U.app ⟨op B₀⟩).toFunctor (sW.app ⟨op B₀⟩).toFunctor}
        (φ ψ : x₁ ⟶ x₂), φ = ψ := fun B₀ _ _ φ ψ =>
      let : (Rq.equiv (op B₀)).IsEquivalence := Rq.isEquivalence (op B₀)
      (Rq.equiv (op B₀)).inv.map_injective (Subsingleton.elim _ _)
    let F (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (q_U.app ⟨b⟩).toFunctor (sW.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (pbU.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
      { obj := fun z =>
          ⟨⟨((s.app ⟨b⟩).toFunctor.obj z.snd).fst, z.fst,
            ((s.app ⟨b⟩).toFunctor.obj z.snd).iso ≪≫ (t.app ⟨b⟩).toFunctor.mapIso z.iso.symm⟩,
           z.snd,
           CategoricalPullback.mkIso (Iso.refl _) z.iso (by
             rw [hpbU_iso_hom]
             change (f.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
               (((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map z.iso.inv) ≫
                 (t.app ⟨b⟩).toFunctor.map z.iso.hom
             rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
               ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
               CategoryTheory.Functor.map_id, Category.comp_id])⟩
        map := fun {z₁ z₂} φ =>
          ⟨⟨((s.app ⟨b⟩).toFunctor.map φ.snd).fst, φ.fst, by
              have hw1 := ((s.app ⟨b⟩).toFunctor.map φ.snd).w
              have hw2 : (q_U.app ⟨b⟩).toFunctor.map φ.fst ≫ z₂.iso.hom =
                  z₁.iso.hom ≫ ((s.app ⟨b⟩).toFunctor.map φ.snd).snd := φ.w
              change (f.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫
                  (((s.app ⟨b⟩).toFunctor.obj z₂.snd).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map z₂.iso.inv) =
                (((s.app ⟨b⟩).toFunctor.obj z₁.snd).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map z₁.iso.inv) ≫
                  (t.app ⟨b⟩).toFunctor.map ((q_U.app ⟨b⟩).toFunctor.map φ.fst)
              rw [← Category.assoc, hw1, Category.assoc, Category.assoc,
                ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
              congr 1; apply congrArg (t.app ⟨b⟩).toFunctor.map
              calc ((s.app ⟨b⟩).toFunctor.map φ.snd).snd ≫ z₂.iso.inv
                  = (z₁.iso.inv ≫ z₁.iso.hom) ≫ ((s.app ⟨b⟩).toFunctor.map φ.snd).snd ≫ z₂.iso.inv := by
                      rw [Iso.inv_hom_id, Category.id_comp]
                _ = z₁.iso.inv ≫ (z₁.iso.hom ≫ ((s.app ⟨b⟩).toFunctor.map φ.snd).snd) ≫ z₂.iso.inv := by
                      rw [Category.assoc, Category.assoc]
                _ = z₁.iso.inv ≫ ((q_U.app ⟨b⟩).toFunctor.map φ.fst ≫ z₂.iso.hom) ≫ z₂.iso.inv := by
                      rw [← hw2]
                _ = z₁.iso.inv ≫ (q_U.app ⟨b⟩).toFunctor.map φ.fst := by
                      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩,
           φ.snd, by
             apply CategoricalPullback.hom_ext
             · exact (Category.comp_id _).trans (Category.id_comp _).symm
             · exact φ.w⟩
        map_id := fun z => by
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · have h := congrArg CategoricalPullback.Hom.fst ((s.app ⟨b⟩).toFunctor.map_id z.snd)
              exact h
            · rfl
          · rfl
        map_comp := fun φ ψ => by
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · have h := congrArg CategoricalPullback.Hom.fst ((s.app ⟨b⟩).toFunctor.map_comp φ.snd ψ.snd)
              exact h
            · rfl
          · rfl }
    let G (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (pbU.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (q_U.app ⟨b⟩).toFunctor (sW.app ⟨b⟩).toFunctor :=
      { obj := fun y =>
          ⟨y.fst.snd, y.snd, (CategoricalPullback.π₂ (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).mapIso y.iso⟩
        map := fun φ =>
          ⟨φ.fst.snd, φ.snd, by
            have h := congrArg CategoricalPullback.Hom.snd φ.w
            exact h⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> rfl }
    let e (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (q_U.app ⟨b⟩).toFunctor (sW.app ⟨b⟩).toFunctor ≌
          CategoricalPullback (pbU.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
      CategoryTheory.Equivalence.mk (F b) (G b)
        (NatIso.ofComponents
          (fun z => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            change (q_U.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ z.iso.hom =
              z.iso.hom ≫ (sW.app ⟨b⟩).toFunctor.map (𝟙 _)
            rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]))
          (fun _ => hsubR b.unop _ _))
        (NatIso.ofComponents
          (fun y => CategoricalPullback.mkIso
            (CategoricalPullback.mkIso
              ((CategoricalPullback.π₁ (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).mapIso y.iso.symm)
              (Iso.refl _) (by
                change (f.app ⟨b⟩).toFunctor.map y.iso.inv.fst ≫ y.fst.iso.hom =
                  (((s.app ⟨b⟩).toFunctor.obj y.snd).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map y.iso.inv.snd) ≫
                    ((q_U.vcomp t).app ⟨b⟩).toFunctor.map (𝟙 _)
                rw [CategoryTheory.Functor.map_id]
                erw [Category.comp_id]
                have hwinv := y.iso.inv.w
                rw [hpbU_iso_hom] at hwinv
                change (f.app ⟨b⟩).toFunctor.map y.iso.inv.fst ≫ y.fst.iso.hom =
                  ((s.app ⟨b⟩).toFunctor.obj y.snd).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map y.iso.inv.snd at hwinv
                exact hwinv))
            (Iso.refl _) (by
              apply CategoricalPullback.hom_ext
              · change y.iso.inv.fst ≫ y.iso.hom.fst = 𝟙 _ ≫ ((s.app ⟨b⟩).toFunctor.map (𝟙 _)).fst
                rw [(s.app ⟨b⟩).toFunctor.map_id, Category.id_comp]
                exact congrArg CategoricalPullback.Hom.fst y.iso.inv_hom_id
              · change (q_U.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ y.iso.hom.snd =
                  y.iso.hom.snd ≫ ((s.app ⟨b⟩).toFunctor.map (𝟙 _)).snd
                rw [(q_U.app ⟨b⟩).toFunctor.map_id, (s.app ⟨b⟩).toFunctor.map_id]
                exact (Category.id_comp _).trans (Category.comp_id _).symm))
          (fun {y₁ y₂} φ => by
            apply CategoricalPullback.hom_ext
            · apply CategoricalPullback.hom_ext
              · have h1 := congrArg CategoricalPullback.Hom.fst φ.w
                rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h1
                change φ.fst.fst ≫ y₂.iso.hom.fst =
                  y₁.iso.hom.fst ≫ ((s.app ⟨b⟩).toFunctor.map φ.snd).fst at h1
                have hinv1 : y₁.iso.inv.fst ≫ y₁.iso.hom.fst = 𝟙 _ :=
                  congrArg CategoricalPullback.Hom.fst y₁.iso.inv_hom_id
                have hinv2 : y₂.iso.hom.fst ≫ y₂.iso.inv.fst = 𝟙 y₂.fst.fst :=
                  congrArg CategoricalPullback.Hom.fst y₂.iso.hom_inv_id
                change ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫ y₂.iso.inv.fst =
                  y₁.iso.inv.fst ≫ φ.fst.fst
                calc ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫ y₂.iso.inv.fst
                    = (y₁.iso.inv.fst ≫ y₁.iso.hom.fst) ≫
                        ((s.app ⟨b⟩).toFunctor.map φ.snd).fst ≫ y₂.iso.inv.fst := by
                          rw [hinv1, Category.id_comp]
                  _ = y₁.iso.inv.fst ≫ (y₁.iso.hom.fst ≫
                        ((s.app ⟨b⟩).toFunctor.map φ.snd).fst) ≫ y₂.iso.inv.fst := by
                          rw [Category.assoc, Category.assoc]
                  _ = y₁.iso.inv.fst ≫ (φ.fst.fst ≫ y₂.iso.hom.fst) ≫ y₂.iso.inv.fst := by
                        rw [← h1]
                  _ = y₁.iso.inv.fst ≫ φ.fst.fst := by
                        rw [Category.assoc, hinv2, Category.comp_id]
              · exact (Category.comp_id _).trans (Category.id_comp _).symm
            · exact (Category.comp_id _).trans (Category.id_comp _).symm))
    have hsubPB : ∀ (b : Scheme.{u}ᵒᵖ)
        {y₁ y₂ : CategoricalPullback (pbU.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor}
        (φ ψ : y₁ ⟶ y₂), φ = ψ := fun b _ _ φ ψ =>
      (e b).inverse.map_injective (hsubR b.unop _ _)
    let natG {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') :
        G b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U sW w ≅ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbU s w ⋙ G b' :=
      NatIso.ofComponents
        (fun y => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          have hsW_inv : (sW.naturality w.toLoc).inv.toNatTrans.app y.snd =
              ((s.naturality w.toLoc).inv.toNatTrans.app y.snd).snd := by
            have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app s
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) w.toLoc y.snd
            have hcomp' : (sW.naturality w.toLoc).hom.toNatTrans.app y.snd =
                ((s.naturality w.toLoc).hom.toNatTrans.app y.snd).snd :=
              hcomp.trans (Category.comp_id _)
            have hinv1 := Cat.Hom.hom_inv_id_toNatTrans_app (sW.naturality w.toLoc) y.snd
            have hinv2 := congrArg CategoricalPullback.Hom.snd
              (Cat.Hom.hom_inv_id_toNatTrans_app (s.naturality w.toLoc) y.snd)
            rw [CategoricalPullback.comp_snd] at hinv2
            have : IsIso ((sW.naturality w.toLoc).hom.toNatTrans.app y.snd) :=
              ⟨⟨(sW.naturality w.toLoc).inv.toNatTrans.app y.snd, hinv1,
                Cat.Hom.inv_hom_id_toNatTrans_app (sW.naturality w.toLoc) y.snd⟩⟩
            exact (cancel_epi _).mp (hinv1.trans (hcomp' ▸ hinv2).symm)
          have hpb_snd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbU s w).obj y).iso.hom.snd =
              (q_U.naturality w.toLoc).hom.toNatTrans.app y.fst.snd ≫
                (W.toSchPseudofunctor.map w.toLoc).toFunctor.map y.iso.hom.snd ≫
                ((s.naturality w.toLoc).inv.toNatTrans.app y.snd).snd := by
            have h := congrArg CategoricalPullback.Hom.snd
              (twoFibreProduct_map_obj_iso_hom.{u, u + 1} pbU s w y)
            rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd] at h
            have hp : ((pbU.naturality w.toLoc).hom.toNatTrans.app y.fst).snd =
                ((p₂ ≫ q_U).naturality w.toLoc).hom.toNatTrans.app y.fst := rfl
            rw [hp, Pseudofunctor.StrongTrans.comp_naturality_hom_app p₂ q_U] at h
            change _ = ((q_U.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
                (q_U.naturality w.toLoc).hom.toNatTrans.app y.fst.snd) ≫ _ at h
            rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
            exact h
          have hq_snd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U sW w).obj ((G b).obj y)).iso.hom =
              (q_U.naturality w.toLoc).hom.toNatTrans.app y.fst.snd ≫
                (W.toSchPseudofunctor.map w.toLoc).toFunctor.map y.iso.hom.snd ≫
                (sW.naturality w.toLoc).inv.toNatTrans.app y.snd :=
            twoFibreProduct_map_obj_iso_hom.{u, u + 1} q_U sW w ((G b).obj y)
          change (q_U.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbU s w).obj y).iso.hom.snd =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U sW w).obj ((G b).obj y)).iso.hom ≫
              (sW.app ⟨b'⟩).toFunctor.map (𝟙 _)
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id, hpb_snd, hq_snd, hsW_inv]))
        (fun _ => hsubR b'.unop _ _)
    let natF {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') :
        (e b).functor ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbU s w ≅
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U sW w ⋙ (e b').functor :=
      NatIso.ofComponents
        (fun z =>
          (e b').counitIso.symm.app ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pbU s w).obj ((e b).functor.obj z)) ≪≫
            (e b').functor.mapIso ((natG w).symm.app ((e b).functor.obj z)) ≪≫
            (e b').functor.mapIso ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U sW w).mapIso ((e b).unitIso.symm.app z)))
        (fun _ => hsubPB b' _ _)
    let R' : SpaceRep pbU s :=
      { space := Rq.space
        isAlgebraicSpace := Rq.isAlgebraicSpace
        equiv := fun b => Rq.equiv b ⋙ (e b).functor
        isEquivalence := fun b =>
          let : (Rq.equiv b).IsEquivalence := Rq.isEquivalence b
          ((Rq.equiv b).asEquivalence.trans (e b)).isEquivalence_functor
        naturality := fun {b b'} w =>
          NatIso.ofComponents
            (fun x =>
              (e b').functor.mapIso ((Rq.naturality w).app x) ≪≫
                (natF w).symm.app ((Rq.equiv b).obj x))
            (fun _ => hsubPB b' _ _) }
    have hbase : R'.toBase = Rq.toBase := by ext b x; rfl
    exact ⟨R', hbase.symm ▸ hRq⟩
  have hpbUE : IsRepresentableWith (HoldsViaSome @Etale) pbU := hpbU_rep hqUE
  have hpbUS : IsRepresentableWith (HoldsViaSome @Surjective) pbU := hpbU_rep hqUS
  let p_U := r_U'.vcomp pbU
  have hpUE : IsRepresentableWith (HoldsViaSome @Etale) p_U :=
    ⟨hrU'E.1, hpbUE.2.1, fun S s => by
      obtain ⟨R, hR⟩ := hpbUE.2.2 S s
      obtain ⟨Q⟩ := compositeRepresentation r_U' pbU hrU'E S s R
      exact ⟨Q, compositeProjectionEtale r_U' pbU hrU'E S s R hR Q⟩⟩
  have hpUS : IsRepresentableWith (HoldsViaSome @Surjective) p_U :=
    compositionRepresentableSurjective r_U' pbU hrU'E hrU'S hpbUS
  refine ⟨p_U, hpUE, hpUS, fun c => ?_⟩
  rw [pointOfScheme_eq_quot_public, pointOfScheme_eq_quot_public]
  rfl

/-- Base change of an étale surjective atlas `r_A : h_A ⟶ X ×_Y h_B` along a scheme morphism
`i : B_U ⟶ B` equipped with an étale surjective atlas `q_U : h_{B_U} ⟶ W` over `Y` yields an
étale surjective atlas `p_U : h_{A ×_B B_U} ⟶ X ×_Y W`. The induced maps from `A ×_B B_U` to
the point space `|X|` agree: one comes from `p_U` followed by the projection to `X`, and the other
from the pullback projection to `A`, followed by `r_A` and the projection to `X`. -/
@[blueprint "stack_rational_flat_pullback_comp.pullback_atlas_base_change"]
theorem pullback_atlas_base_change
    {X Y W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (t : StackInGroupoids.Hom W Y)
    {B : Scheme.{u}}
    (qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    {A : Scheme.{u}}
    (r_A : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f qY))
    (hrAE : IsRepresentableWith (HoldsViaSome @Etale) r_A)
    (hrAS : IsRepresentableWith (HoldsViaSome @Surjective) r_A)
    {B_U : Scheme.{u}} (i : B_U ⟶ B)
    (q_U : (schemeStack B_U).toSchPseudofunctor.StrongTrans W.toSchPseudofunctor)
    (hqUE : IsRepresentableWith (HoldsViaSome @Etale) q_U)
    (hqUS : IsRepresentableWith (HoldsViaSome @Surjective) q_U)
    (hqU_eq : q_U.vcomp t =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp qY) :
    let π : A ⟶ B := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B)
      (r_A.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f qY)))
    ∃ p_U : (schemeStack (Limits.pullback π i : Scheme.{u})).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t),
      IsRepresentableWith (HoldsViaSome @Etale) p_U ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p_U ∧
      ∀ c : (Limits.pullback π i : Scheme.{u}),
        dmFiniteTypeProperStacks.pointOfScheme X (Limits.pullback π i : Scheme.{u})
          (p_U.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) c =
        dmFiniteTypeProperStacks.pointOfScheme X A
          (r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f qY))
          ((Limits.pullback.fst π i).base c) := by
  intro π
  obtain ⟨r_U, hrUE, hrUS, hrU_fst⟩ := pullback_atlas_base_change_step1 f qY r_A hrAE hrAS i
  have htransport : ∀ (q' : (schemeStack B_U).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
      (r' : (schemeStack (Limits.pullback π i : Scheme.{u})).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f q')),
      q_U.vcomp t = q' →
      IsRepresentableWith (HoldsViaSome @Etale) r' →
      IsRepresentableWith (HoldsViaSome @Surjective) r' →
      ∃ p_U : (schemeStack (Limits.pullback π i : Scheme.{u})).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t),
        IsRepresentableWith (HoldsViaSome @Etale) p_U ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p_U ∧
        ∀ c : (Limits.pullback π i : Scheme.{u}),
          dmFiniteTypeProperStacks.pointOfScheme X (Limits.pullback π i : Scheme.{u})
            (p_U.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) c =
          dmFiniteTypeProperStacks.pointOfScheme X (Limits.pullback π i : Scheme.{u})
            (r'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f q')) c := by
    intro q' r' hq' hr'E hr'S
    subst hq'
    exact pullback_atlas_base_change_step2 f t q_U hqUE hqUS r' hr'E hr'S
  obtain ⟨p_U, hpUE, hpUS, hpU_fst⟩ := htransport _ r_U hqU_eq hrUE hrUS
  exact ⟨p_U, hpUE, hpUS, fun c => (hpU_fst c).trans (hrU_fst c)⟩

end HodgeAtoms.Stack

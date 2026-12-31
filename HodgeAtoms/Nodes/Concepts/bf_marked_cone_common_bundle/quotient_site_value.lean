module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.chart_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.value
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_transport_iso

/-!
# Values of quotient objects on two equivalent sites

An equivalence of two sites which matches two maps of abelian sheaves matches the objects of their
quotient stacks, together with the values of their classes.
-/

public section

set_option autoImplicit false

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  {A B F : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
  {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
  [HasSheafify J' AddCommGrpCat.{w}]
  {A' B' F' : Sheaf J' AddCommGrpCat.{w}} {d' : A' ⟶ B'}

/-- Two successive restrictions are the restriction along the composite. -/
theorem abPresheaf_map_map {D : Type*} [Category* D] (P : Dᵒᵖ ⥤ AddCommGrpCat.{w}) {a b c : D}
    (f : a ⟶ b) (g : b ⟶ c) (s : P.obj (op c)) :
    P.map f.op (P.map g.op s) = P.map (f ≫ g).op s :=
  (ConcreteCategory.congr_hom (P.map_comp g.op f.op) s).symm

/-- Restriction along an identity does nothing. -/
theorem abPresheaf_map_of_eq_id {D : Type*} [Category* D] (P : Dᵒᵖ ⥤ AddCommGrpCat.{w}) {a : D}
    {f : a ⟶ a} (hf : f = 𝟙 a) (s : P.obj (op a)) : P.map f.op s = s := by
  subst hf
  exact ConcreteCategory.congr_hom (P.map_id (op a)) s

/-- Along a map of the total category of a quotient stack, the value of the source is the
restriction of the value of the target. -/
theorem quotientObjectValue_of_hom (γ : cokernel d ⟶ F)
    {y z : (abelianQuotientStack J A B d).CoGrothendieck} (m : y ⟶ z) :
    quotientObjectValue γ y.base y.fiber =
      F.obj.map m.base.op (quotientObjectValue γ z.base z.fiber) := by
  have h := (quotientObjectClass_eq_of_hom y.base (x := y.fiber)
    (y := QuotientObject.pullback J A B d m.base z.fiber) m.fiber).trans
    (quotientObjectClass_pullback m.base z.fiber)
  refine (quotientObjectValue_eq γ y.base y.fiber).trans (Eq.trans ?_
    (congrArg (F.obj.map m.base.op) (quotientObjectValue_eq γ z.base z.fiber).symm))
  exact (congrArg (γ.hom.app (op y.base)) h).trans
    (ConcreteCategory.congr_hom (γ.hom.naturality m.base.op) (quotientObjectClass z.base z.fiber))

/-- The value of an object with a point of value `b` is the image of `b`. -/
theorem quotientObjectValue_of_point (γ : cokernel d ⟶ F)
    {y : (abelianQuotientStack J A B d).CoGrothendieck} {p : QuotientPoint y}
    {b : B.obj.obj (op y.base)} (h : p.HasValue b) :
    quotientObjectValue γ y.base y.fiber = (cokernel.π d ≫ γ).hom.app (op y.base) b := by
  have hs := quotientObjectClass_spec y.base (show sliceQuotientObjects J A B d y.base from y.fiber)
    (Over.mk (𝟙 y.base)) p.val
  have hid : (cokernel d).obj.map (𝟙 y.base).op (quotientObjectClass y.base y.fiber) =
      quotientObjectClass y.base y.fiber :=
    abPresheaf_map_of_eq_id (cokernel d).obj rfl _
  refine (quotientObjectValue_eq γ y.base y.fiber).trans ?_
  refine (congrArg (γ.hom.app (op y.base)) (hid.symm.trans hs.symm)).trans ?_
  exact congrArg (fun t => γ.hom.app (op y.base) ((cokernel.π d).hom.app (op y.base) t)) h.eq

/-- A functor of total categories which carries points carries values of classes, for maps out of
the cokernels which are compatible with the effect of the functor on the values of points. -/
theorem quotientObjectValue_of_preservesPoints {H : C ⥤ C'} [H.IsContinuous J J']
    {Φ : (abelianQuotientStack J A B d).CoGrothendieck ⥤
      (abelianQuotientStack J' A' B' d').CoGrothendieck}
    {β : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅ Pseudofunctor.CoGrothendieck.forget _ ⋙ H}
    {c : ∀ x : C, B.obj.obj (op x) → B'.obj.obj (op (H.obj x))}
    (hΦ : PreservesQuotientPoints Φ β c)
    (γ : cokernel d ⟶ F) (γ' : cokernel d' ⟶ F') (φ : F.obj ⟶ H.op ⋙ F'.obj)
    (hc : ∀ x b, φ.app (op x) ((cokernel.π d ≫ γ).hom.app (op x) b) =
      (cokernel.π d' ≫ γ').hom.app (op (H.obj x)) (c x b))
    (y : (abelianQuotientStack J A B d).CoGrothendieck) :
    quotientObjectValue γ' (Φ.obj y).base (Φ.obj y).fiber =
      F'.obj.map (β.hom.app y).op (φ.app (op y.base) (quotientObjectValue γ y.base y.fiber)) := by
  obtain ⟨ψ, -, hψ⟩ := hΦ.exists_points
  let q : sliceQuotientObjects J A B d y.base := y.fiber
  let top : Over y.base := Over.mk (𝟙 y.base)
  let S₀ : Sieve top := Sieve.ofObjects
    (fun W : {W : Over y.base // Nonempty (q.torsor.sheaf.obj.obj (op W))} ↦ W.val) top
  have hS₀ : S₀ ∈ (J.over y.base) top := q.torsor.coversTop top
  let S : Sieve y.base := Sieve.overEquiv top S₀
  have hS : S ∈ J y.base := (GrothendieckTopology.mem_over_iff J S₀).mp hS₀
  have hasPt : ∀ ⦃V : C⦄ (f : V ⟶ y.base), S f →
      Nonempty (q.torsor.sheaf.obj.obj (op ((Over.map f).obj (Over.mk (𝟙 V))))) := by
    intro V f hf
    have hf₀ : S₀ (Over.homMk f : Over.mk (f ≫ top.hom) ⟶ top) :=
      (Sieve.overEquiv_iff S₀ f).mp hf
    rcases hf₀ with ⟨⟨W, ⟨w⟩⟩, ⟨h⟩⟩
    let i : (Over.map f).obj (Over.mk (𝟙 V)) ⟶ Over.mk (f ≫ top.hom) :=
      Over.homMk (𝟙 V) (by simp [top])
    exact ⟨q.torsor.sheaf.obj.map (i ≫ h).op w⟩
  let G : Cᵒᵖ ⥤ Type w := (H.op ⋙ F'.obj) ⋙ forget AddCommGrpCat.{w}
  have hG : Presieve.IsSheaf J G := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj
      ((H.sheafPushforwardContinuous AddCommGrpCat.{w} J J').obj F')).property
  have key : F'.obj.map (β.inv.app y).op
      (quotientObjectValue γ' (Φ.obj y).base (Φ.obj y).fiber) =
        φ.app (op y.base) (quotientObjectValue γ y.base y.fiber) := by
    apply (hG S hS).isSeparatedFor.ext
    intro V f hf
    obtain ⟨p⟩ := hasPt f hf
    let yV := Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber f
    let m : yV ⟶ y := Pseudofunctor.CoGrothendieck.cartesianLift y.fiber f
    let pV : QuotientPoint yV := ⟨p⟩
    let b : B.obj.obj (op V) := q.toB _ p
    have hb : pV.HasValue b := ⟨rfl⟩
    have h1 := quotientObjectValue_of_hom γ' (Φ.map m)
    have h2 := quotientObjectValue_of_hom γ m
    have h3 := quotientObjectValue_of_point γ hb
    have h4 := quotientObjectValue_of_point γ' (hψ yV pV b hb)
    have hβ : H.map f ≫ β.inv.app y = β.inv.app yV ≫ (Φ.map m).base := β.inv.naturality m
    change F'.obj.map (H.map f).op (F'.obj.map (β.inv.app y).op _) =
      F'.obj.map (H.map f).op (φ.app (op y.base) _)
    have h5 : F'.obj.map (H.map f).op (φ.app (op y.base) (quotientObjectValue γ y.base y.fiber)) =
        φ.app (op V) (F.obj.map f.op (quotientObjectValue γ y.base y.fiber)) :=
      (ConcreteCategory.congr_hom (φ.naturality f.op) _).symm
    have h6 : F'.obj.map (H.map f).op (F'.obj.map (β.inv.app y).op
        (quotientObjectValue γ' (Φ.obj y).base (Φ.obj y).fiber)) =
        F'.obj.map (β.inv.app yV).op (F'.obj.map (Φ.map m).base.op
          (quotientObjectValue γ' (Φ.obj y).base (Φ.obj y).fiber)) :=
      (abPresheaf_map_map F'.obj _ _ _).trans ((congrArg (fun r => F'.obj.map r.op
        (quotientObjectValue γ' (Φ.obj y).base (Φ.obj y).fiber)) hβ).trans
          (abPresheaf_map_map F'.obj _ _ _).symm)
    refine (h6.trans (congrArg (F'.obj.map (β.inv.app yV).op) (h1.symm.trans h4))).trans
      (Eq.trans ?_ h5.symm)
    refine Eq.trans ?_ (congrArg (φ.app (op V)) (h3.symm.trans h2))
    refine Eq.trans ?_ (hc V b).symm
    have h7 := ConcreteCategory.congr_hom
      ((cokernel.π d' ≫ γ').hom.naturality (β.inv.app yV).op) (B'.obj.map (β.hom.app yV).op (c V b))
    refine h7.symm.trans (congrArg ((cokernel.π d' ≫ γ').hom.app (op (H.obj V))) ?_)
    change B'.obj.map (β.inv.app yV).op (B'.obj.map (β.hom.app yV).op (c V b)) = c V b
    exact (abPresheaf_map_map B'.obj _ _ _).trans
      (abPresheaf_map_of_eq_id B'.obj (β.inv_hom_id_app yV) _)
  refine Eq.trans ?_ (congrArg (F'.obj.map (β.hom.app y).op) key)
  exact ((abPresheaf_map_map F'.obj _ _ _).trans
    (abPresheaf_map_of_eq_id F'.obj (β.hom_inv_id_app y) _)).symm

/-- Let `H` be an equivalence which identifies two topologies, and let `d` be matched with `d'`
restricted along `H`. For compatible maps from the cokernels to sheaves `F` and `F'`, matched along
`H`, a section of `F` over `U` is the value of an object of `[B/A]` up to an isomorphism of its base
if and only if its image is the value of an object of `[B'/A']`. -/
theorem exists_quotientObjectValue_iff_of_site (H : C ⥤ C') [H.IsEquivalence]
    [H.IsDenseSubsite J J']
    (e₀ : A.obj ≅ H.op ⋙ A'.obj) (e₁ : B.obj ≅ H.op ⋙ B'.obj)
    (hd : d.hom ≫ e₁.hom = e₀.hom ≫ Functor.whiskerLeft H.op d'.hom)
    (γ : cokernel d ⟶ F) (γ' : cokernel d' ⟶ F') (φ : F.obj ≅ H.op ⋙ F'.obj)
    (hc : (cokernel.π d ≫ γ).hom ≫ φ.hom =
      e₁.hom ≫ Functor.whiskerLeft H.op (cokernel.π d' ≫ γ').hom)
    (U : C) (s : F.obj.obj (op U)) :
    (∃ (y : (abelianQuotientStack J A B d).CoGrothendieck) (ρ : y.base ≅ U),
        quotientObjectValue γ y.base y.fiber = F.obj.map ρ.hom.op s) ↔
      ∃ (y : (abelianQuotientStack J' A' B' d').CoGrothendieck) (ρ : y.base ≅ H.obj U),
        quotientObjectValue γ' y.base y.fiber = F'.obj.map ρ.hom.op (φ.hom.app (op U) s) := by
  let u (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : P ⋙ AddCommGrpCat.uliftFunctor.{w} ≅ P :=
    NatIso.ofComponents (fun S => AddEquiv.toAddCommGrpIso AddEquiv.ulift) (fun f => rfl)
  obtain ⟨Φ, β, hΦ, hpt⟩ := exists_quotient_total_equivalence_of_iso (J := J) (J' := J')
    (A := A) (B := B) (d := d) (A' := A') (B' := B') (d' := d') H (u A.obj ≪≫ e₀)
    (u B.obj ≪≫ e₁) (by
      ext S a
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hd S) a.down)
  have hval := quotientObjectValue_of_preservesPoints hpt γ γ' φ.hom
    (fun x b => ConcreteCategory.congr_hom (NatTrans.congr_app hc (op x)) b)
  have hφ : ∀ {V : C} (f : V ⟶ U), φ.hom.app (op V) (F.obj.map f.op s) =
      F'.obj.map (H.map f).op (φ.hom.app (op U) s) := fun f =>
    ConcreteCategory.congr_hom (φ.hom.naturality f.op) s
  constructor
  · rintro ⟨y, ρ, hy⟩
    refine ⟨Φ.obj y, β.app y ≪≫ H.mapIso ρ, ?_⟩
    exact (hval y).trans ((congrArg (fun r => F'.obj.map (β.hom.app y).op
      (φ.hom.app (op y.base) r)) hy).trans ((congrArg (F'.obj.map (β.hom.app y).op) (hφ ρ.hom)).trans
        (abPresheaf_map_map F'.obj _ _ _)))
  · rintro ⟨z, ρ, hz⟩
    let y := Φ.objPreimage z
    let i : Φ.obj y ≅ z := Φ.objObjPreimageIso z
    let ib : (Φ.obj y).base ≅ z.base := (Pseudofunctor.CoGrothendieck.forget _).mapIso i
    let σ : y.base ≅ U := H.preimageIso ((β.app y).symm ≪≫ ib ≪≫ ρ)
    have hσ : H.map σ.hom = β.inv.app y ≫ ib.hom ≫ ρ.hom := H.map_preimage _
    refine ⟨y, σ, ?_⟩
    have h1 := (hval y).symm.trans (quotientObjectValue_of_hom γ' i.hom)
    have hinj : Function.Injective (φ.hom.app (op y.base)) :=
      (ConcreteCategory.bijective_of_isIso (φ.hom.app (op y.base))).injective
    have hinj' : Function.Injective (F'.obj.map (β.hom.app y).op) :=
      (ConcreteCategory.bijective_of_isIso (F'.obj.map (β.hom.app y).op)).injective
    apply hinj
    apply hinj'
    refine h1.trans ?_
    have h2 : β.hom.app y ≫ H.map σ.hom = i.hom.base ≫ ρ.hom :=
      (congrArg (β.hom.app y ≫ ·) hσ).trans (β.hom_inv_id_app_assoc y _)
    refine (congrArg (F'.obj.map i.hom.base.op) hz).trans ((abPresheaf_map_map F'.obj _ _ _).trans ?_)
    refine Eq.trans ?_ (congrArg (F'.obj.map (β.hom.app y).op) (hφ σ.hom)).symm
    refine Eq.trans ?_ (abPresheaf_map_map F'.obj _ _ _).symm
    exact congrArg (fun r => F'.obj.map r.op (φ.hom.app (op U) s)) h2.symm

end HodgeAtoms.Stack

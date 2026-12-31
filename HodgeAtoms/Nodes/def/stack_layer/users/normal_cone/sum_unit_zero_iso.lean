module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The zero chain-map push-forward is canonically isomorphic to the constant functor at the
Picard unit: its component sends a contracted-product class `[p, ν]` to the chosen unit
trivialization applied to `ν`. -/
@[blueprint "def.stack_layer.users.normal_cone.sum_unit_zero_iso"]
theorem QuotientObject.pushforward_sum_unit_zero_iso {d : A ⟶ B} {d' : A' ⟶ B'} (U : C) :
    let pic := abelianQuotientStack_picardStructure J A' B' d'
    letI := (Classical.choose pic) U
    let restrict := J.overPullback AddCommGrpCat U
    let K := J.over U
    let φ₀ := restrict.map (0 : A ⟶ A')
    let φ₁ := restrict.map (0 : B ⟶ B')
    let comm := (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A'))
      (h := (0 : B ⟶ B')) (i := d') (by simp))).w
    let F := QuotientObject.pushforward (J := K) φ₀ φ₁ comm
    let φ := (abelianSheafToGrpSheaf K).map φ₀
    let fibreRaw := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec pic))).1 U
    let unitLaw := fibreRaw.2.2.2.1
    let e : QuotientObject.Trivialization J A' B' d' U (𝟙_ _) 0 := Classical.choose unitLaw
    Nonempty { z : F ≅ (Functor.const _).obj (𝟙_ (sliceQuotientObjects J A' B' d' U)) //
      ∀ (x : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (ν : (A'.over U).obj.obj (op W)),
        (z.hom.app x).toIso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
            (x.torsor.toMap φ).hom.app (op W) p) =
          e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν)) } := by
  classical
  let pic := abelianQuotientStack_picardStructure J A' B' d'
  let _inst := pic.choose U
  let restrict := J.overPullback AddCommGrpCat U
  let φ₀ := restrict.map (0 : A ⟶ A')
  let φ₁ := restrict.map (0 : B ⟶ B')
  let comm := (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A'))
    (h := (0 : B ⟶ B')) (i := d') (by simp))).w
  let K := J.over U
  let AU := A.over U
  let AU' := A'.over U
  let G := (abelianSheafToGrpSheaf K).obj AU
  let G' := (abelianSheafToGrpSheaf K).obj AU'
  let φ : G ⟶ G' := (abelianSheafToGrpSheaf K).map φ₀
  let F := QuotientObject.pushforward (J := K) φ₀ φ₁ comm
  have zero_app {F₀ G₀ : Sheaf J AddCommGrpCat.{w}} (X : Cᵒᵖ) :
      (0 : F₀ ⟶ G₀).hom.app X = 0 := by
    rw [show (0 : F₀ ⟶ G₀).hom = (0 : F₀.obj ⟶ G₀.obj) from rfl]
    exact NatTrans.app_zero X
  have pull_zero (X : (Over U)ᵒᵖ) {P Q : Sheaf J AddCommGrpCat.{w}} :
      ((restrict.map (0 : P ⟶ Q)).hom.app X) =
        (0 : P.obj.obj (op ((Over.forget U).obj X.unop)) ⟶
          Q.obj.obj (op ((Over.forget U).obj X.unop))) := by
    simp only [restrict, GrothendieckTopology.overPullback,
      Functor.sheafPushforwardContinuous_map_hom_app]
    exact zero_app _
  have hφ (X : (Over U)ᵒᵖ) (g : G.obj.obj X) : φ.hom.app X g = 1 := by
    obtain ⟨a, ha⟩ := (abelianSheafToGrpSheafObjEquiv AU X).surjective g
    rw [← ha, abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
    have hz : φ₀.hom.app X a.toAdd = 0 := by
      have h0 : φ₀.hom.app X = 0 := pull_zero X
      rw [h0]
      rfl
    simp [hz, ofAdd_zero]
  let collapseHom (P : Sheaf.Torsor G) : P.sheaf ⟶ (Sheaf.Torsor.trivial G').sheaf :=
    ObjectProperty.homMk
      { app := fun X => ↾fun _ => (1 : G'.obj.obj X)
        naturality := fun X Y f => by
          ext
          exact (map_one (G'.obj.map f).hom).symm }
  let collapse (P : Sheaf.Torsor G) : P.map φ ⟶ Sheaf.Torsor.trivial G' :=
    P.mapLift (collapseHom P) (fun X g _ => by
      rw [hφ]
      exact (mul_one (1 : G'.obj.obj X)).symm)
  have hone' (P : Sheaf.Torsor G) (X : (Over U)ᵒᵖ) (q : P.sheaf.obj.obj X) :
      (collapse P).hom.hom.app X ((P.toMap φ).hom.app X q) = (1 : G'.obj.obj X) :=
    congrArg (fun t : P.sheaf ⟶ (Sheaf.Torsor.trivial G').sheaf => t.hom.app X q)
      (Sheaf.Torsor.toMap_mapLift (collapseHom P)
        (fun X g _ => by rw [hφ]; exact (mul_one (1 : G'.obj.obj X)).symm))
  let fibreRaw := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec pic))).1 U
  let eUnit : QuotientObject.Trivialization J A' B' d' U (𝟙_ _) 0 :=
    Classical.choose (fibreRaw.2.2.2.1)
  let component (x : sliceQuotientObjects J A B d U) : F.obj x ⟶ 𝟙_ _ :=
    let c := collapse x.torsor
    let θ := asIso c ≪≫ eUnit.iso
    ⟨θ, fun W q => by
      refine Eq.trans ?_ (QuotientObject.pushforwardToB_def φ₀ φ₁ comm x W q).symm
      apply (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm W q)).2
      intro Y g p ν hq
      have hφ₁ : φ₁.hom.app (op Y) (x.toB Y p) = 0 := by
        have h0 : φ₁.hom.app (op Y) = 0 := pull_zero (op Y)
        rw [h0]
        rfl
      rw [hφ₁, zero_add]
      change (ConcreteCategory.hom ((B'.over U).obj.map g.op))
          ((𝟙_ (sliceQuotientObjects J A' B' d' U)).toB W
            ((ConcreteCategory.hom (θ.hom.hom.hom.app (op W))) q)) = _
      rw [(𝟙_ (sliceQuotientObjects J A' B' d' U)).toB_natural g _]
      rw [← NatTrans.naturality_apply θ.hom.hom.hom g.op q, hq]
      have hsmul : (c.hom.hom.app (op Y))
          (abelianSheafToGrpSheafObjEquiv AU' (op Y) (Multiplicative.ofAdd ν) •
            (x.torsor.toMap φ).hom.app (op Y) p) =
          abelianSheafToGrpSheafObjEquiv AU' (op Y) (Multiplicative.ofAdd ν) •
            (c.hom.hom.app (op Y) ((x.torsor.toMap φ).hom.app (op Y) p)) :=
        c.map_smul (op Y) _ _
      have hone := hone' x.torsor (op Y) p
      have hθ : θ.hom.hom.hom.app (op Y)
          (abelianSheafToGrpSheafObjEquiv AU' (op Y) (Multiplicative.ofAdd ν) •
            (x.torsor.toMap φ).hom.app (op Y) p) =
          eUnit.iso.hom.hom.hom.app (op Y)
            (abelianSheafToGrpSheafObjEquiv AU' (op Y) (Multiplicative.ofAdd ν)) := by
        change (eUnit.iso.hom.hom.hom.app (op Y))
          ((c.hom.hom.app (op Y)) _) = _
        rw [hsmul, hone]
        exact congrArg _ (mul_one (abelianSheafToGrpSheafObjEquiv AU' (op Y) (Multiplicative.ofAdd ν)))
      rw [hθ, eUnit.toB_eq]
      simp
      rfl⟩
  let z : F ≅ (Functor.const _).obj (𝟙_ (sliceQuotientObjects J A' B' d' U)) :=
    NatIso.ofComponents (fun x => asIso (component x)) (by
      intro x y f
      dsimp only [Functor.const_obj_map]
      erw [Category.comp_id]
      apply QuotientIso.ext
      apply Iso.ext
      change (F.map f).toIso.hom ≫ (component y).toIso.hom = (component x).toIso.hom
      apply Sheaf.Torsor.map_hom_ext (φ := φ)
      ext W p
      have key : (f.pushforwardCarrierMap φ₀).hom.hom.app W ((x.torsor.toMap φ).hom.app W p) =
          (y.torsor.toMap φ).hom.app W (f.toIso.hom.hom.hom.app W p) :=
        congrArg (fun k => k.hom.app W p)
          (Sheaf.Torsor.toMap_mapLift _ _ :
            x.torsor.toMap φ ≫ (f.pushforwardCarrierMap φ₀).hom = _)
      change eUnit.iso.hom.hom.hom.app W ((collapse y.torsor).hom.hom.app W
          ((f.pushforwardCarrierMap φ₀).hom.hom.app W ((x.torsor.toMap φ).hom.app W p))) =
        eUnit.iso.hom.hom.hom.app W ((collapse x.torsor).hom.hom.app W
          ((x.torsor.toMap φ).hom.app W p))
      rw [key, hone', hone'])
  refine ⟨z, ?_⟩
  intro x W p ν
  dsimp [z, NatIso.ofComponents, component]
  have hcomp := ConcreteCategory.comp_apply
    ((collapse x.torsor).hom.hom.app (op W))
    (eUnit.iso.hom.hom.hom.app (op W))
    (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
      (x.torsor.toMap
        ((abelianSheafToGrpSheaf (J.over U)).map
          ((J.overPullback AddCommGrpCat U).map (0 : A ⟶ A')))).hom.app (op W) p)
  have hsmul : (collapse x.torsor).hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv AU' (op W) (Multiplicative.ofAdd ν) •
        (x.torsor.toMap φ).hom.app (op W) p) =
      abelianSheafToGrpSheafObjEquiv AU' (op W) (Multiplicative.ofAdd ν) •
        (collapse x.torsor).hom.hom.app (op W) ((x.torsor.toMap φ).hom.app (op W) p) :=
    (collapse x.torsor).map_smul (op W) _ _
  have hone := hone' x.torsor (op W) p
  calc
    _ = eUnit.iso.hom.hom.hom.app (op W)
        ((collapse x.torsor).hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv AU' (op W) (Multiplicative.ofAdd ν) •
            (x.torsor.toMap φ).hom.app (op W) p)) := hcomp
    _ = eUnit.iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv AU' (op W) (Multiplicative.ofAdd ν)) := by
      rw [hsmul, hone]
      exact congrArg _ (mul_one
        (abelianSheafToGrpSheafObjEquiv AU' (op W) (Multiplicative.ofAdd ν)))

end HodgeAtoms.Stack

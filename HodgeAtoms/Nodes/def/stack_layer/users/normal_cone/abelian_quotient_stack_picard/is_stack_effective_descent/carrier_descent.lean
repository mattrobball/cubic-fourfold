module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import Mathlib.Algebra.Category.Grp.Ulift
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack
import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom

/-!
# Carrier descent for quotient objects

Given a descent datum of quotient objects, the underlying torsor sheaves glue to a carrier sheaf of sets on the base slice site. This is the carrier step of effective descent for `[B/A]`.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The sheaf of groups underlying `A` lifted to the universe of the site and coefficients. -/
private def carrierLiftGroupSheaf : Sheaf J GrpCat.{max u v w} :=
  letI : J.HasSheafCompose GrpCat.uliftFunctor.{max u v, w} :=
    @hasSheafCompose_of_preservesLimitsOfSize _ _ _ _ _ _ J _
      GrpCat.uliftFunctor_preservesLimitsOfSize
  (sheafCompose J GrpCat.uliftFunctor.{max u v, w}).obj ((abelianSheafToGrpSheaf J).obj A)

/-- A torsor under the sheaf of groups underlying `A_U`, lifted to a torsor under the lifted
group sheaf: the sheaf is universe-lifted and the action is componentwise. -/
private def carrierLiftTorsor {U : C}
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))) :
    Sheaf.Torsor ((carrierLiftGroupSheaf J A).over U) :=
  { sheaf := (sheafCompose (J.over U) (uliftFunctor.{max u v, w})).obj P.sheaf
    mulAction := fun T =>
      { smul := fun g x => ULift.up ((P.mulAction T).toSMul.smul g.down x.down)
        one_smul := by
          intro x
          obtain ⟨x⟩ := x
          show ULift.up ((P.mulAction T).toSMul.smul
              (1 : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj T)
              (x : P.sheaf.obj.obj T)) = ULift.up x
          exact congrArg ULift.up (@one_smul _ _ _ (P.mulAction T) (x : P.sheaf.obj.obj T))
        mul_smul := by
          intro g h x
          obtain ⟨g⟩ := g
          obtain ⟨h⟩ := h
          obtain ⟨x⟩ := x
          show ULift.up ((P.mulAction T).toSMul.smul
              ((g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj T) *
                (h : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj T))
              (x : P.sheaf.obj.obj T)) = ULift.up ((P.mulAction T).toSMul.smul
              (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj T)
              ((P.mulAction T).toSMul.smul
                (h : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj T)
                (x : P.sheaf.obj.obj T)))
          exact congrArg ULift.up (@mul_smul _ _ _ (P.mulAction T).toSemigroupAction
            (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj T)
            (h : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj T)
            (x : P.sheaf.obj.obj T)) }
    map_smul := by
      intro T T' r g x
      obtain ⟨g⟩ := g
      obtain ⟨x⟩ := x
      show ULift.up (P.sheaf.obj.map r ((P.mulAction T).toSMul.smul
          (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj T)
          (x : P.sheaf.obj.obj T))) = ULift.up ((P.mulAction T').toSMul.smul
          (((carrierLiftGroupSheaf J A).over U).obj.map r ⟨g⟩).down
            (P.sheaf.obj.map r x))
      exact congrArg ULift.up (P.map_smul r
        (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj T)
        (x : P.sheaf.obj.obj T))
    coversTop := by
      intro X
      refine (J.over U).superset_covering ?_ (P.coversTop X)
      intro Z g hg
      simp only [Sieve.mem_ofObjects_iff] at hg ⊢
      obtain ⟨⟨W, ⟨p⟩⟩, h⟩ := hg
      exact ⟨⟨W, ⟨ULift.up p⟩⟩, h⟩
    bijective := by
      intro T
      constructor
      · rintro ⟨g, x⟩ ⟨g', x'⟩ h
        obtain ⟨g⟩ := g
        obtain ⟨x⟩ := x
        obtain ⟨g'⟩ := g'
        obtain ⟨x'⟩ := x'
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        have h3 : (g, x) = (g', x') :=
          (P.bijective T).1 (Prod.ext (ULift.ext_iff.1 h1) (ULift.ext_iff.1 h2))
        exact Prod.ext (ULift.ext (Prod.ext_iff.1 h3).1) (ULift.ext (Prod.ext_iff.1 h3).2)
      · rintro ⟨y, x⟩
        obtain ⟨y⟩ := y
        obtain ⟨x⟩ := x
        obtain ⟨⟨g, x'⟩, h⟩ := (P.bijective T).2 (y, x)
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact ⟨(⟨g⟩, ⟨x'⟩), Prod.ext (ULift.ext h1) (ULift.ext h2)⟩ }

/-- The lift of `φ`, a morphism on the slice over `Y` between the restrictions of torsors
`P₁` (over `X₁`, along `f₁ : Y ⟶ X₁`) and `P₂` (over `X₂`, along `f₂ : Y ⟶ X₂`) under the
group sheaf underlying `A`, to a morphism between the corresponding restrictions of the lifted
torsors under `carrierLiftGroupSheaf`: on sheaves it is the universe lift of the underlying
morphism of `φ`, and equivariance transports along that lift. -/
private def carrierLiftHom {Y X₁ X₂ : C} (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂)
    {P₁ : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over X₁)).obj (A.over X₁))}
    {P₂ : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over X₂)).obj (A.over X₂))}
    (φ : Torsor.pullback J A f₁ P₁ ⟶ Torsor.pullback J A f₂ P₂) :
    (Sheaf.Torsor.overMapPullback (G := carrierLiftGroupSheaf J A) f₁).obj
        (carrierLiftTorsor J A P₁) ⟶
      (Sheaf.Torsor.overMapPullback (G := carrierLiftGroupSheaf J A) f₂).obj
        (carrierLiftTorsor J A P₂) where
  hom := (sheafCompose (J.over Y) uliftFunctor.{max u v, w}).map φ.hom
  map_smul := by
    intro T g p
    obtain ⟨g₀⟩ := g
    obtain ⟨p₀⟩ := p
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over Y) T).surjective g₀
    show ULift.up (φ.hom.hom.app T
        (@HSMul.hSMul _ _ _ (@instHSMul _ _ (P₁.mulAction ((Over.map f₁).op.obj T)).toSMul)
          (abelianSheafToGrpSheafObjEquiv (A.over X₁) ((Over.map f₁).op.obj T) a) p₀)) =
      ULift.up (@HSMul.hSMul _ _ _ (@instHSMul _ _ (P₂.mulAction ((Over.map f₂).op.obj T)).toSMul)
        (abelianSheafToGrpSheafObjEquiv (A.over X₂) ((Over.map f₂).op.obj T) a)
        (φ.hom.hom.app T p₀))
    congr 1
    rw [← ofAdd_toAdd a]
    have h₁ := Torsor.pullback_smul J A f₁ P₁ T.unop a.toAdd p₀
    have h₂ := Torsor.pullback_smul J A f₂ P₂ T.unop a.toAdd (φ.hom.hom.app T p₀)
    have hφ := φ.map_smul T
      (abelianSheafToGrpSheafObjEquiv (A.over Y) T (Multiplicative.ofAdd a.toAdd)) p₀
    exact (congrArg _ h₁.symm).trans (hφ.trans h₂)

/-- For quotient objects `x` over `X₁` and `y` over `X₂`, morphisms `a : Y ⟶ X₁`,
`b : Y ⟶ X₂` and `g : Z ⟶ Y`, and an isomorphism `φ` between the restrictions of `x` along `a`
and of `y` along `b` in the abelian quotient stack pseudofunctor `[B/A]`: the underlying
sheaf-of-sets morphism of the restriction of `φ` along `g` is the inverse source composition
identification `(J.overMapPullbackComp (Type w) g a).inv` at `x.torsor.sheaf`, followed by
restriction along `g` of the underlying sheaf morphism of `φ`, followed by the target
composition identification `(J.overMapPullbackComp (Type w) g b).hom` at `y.torsor.sheaf`. -/
theorem QuotientIso.pullHom_sheaf {X₁ X₂ Y Z : C}
    {x : sliceQuotientObjects J A B d X₁} {y : sliceQuotientObjects J A B d X₂}
    (a : Y ⟶ X₁) (b : Y ⟶ X₂) (g : Z ⟶ Y)
    (φ : (QuotientObject.pullbackFunctor J A B d a).obj x ⟶
      (QuotientObject.pullbackFunctor J A B d b).obj y) :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := abelianQuotientStack J A B d) φ g (g ≫ a) (g ≫ b)).toIso.hom.hom =
      (J.overMapPullbackComp (Type w) g a).inv.app x.torsor.sheaf ≫
        (J.overMapPullback (Type w) g).map φ.toIso.hom.hom ≫
        (J.overMapPullbackComp (Type w) g b).hom.app y.torsor.sheaf := by
  have hInv : ((QuotientObject.pullbackCompIso J A B d g b).inv.app y).toIso.hom.hom =
      (J.overMapPullbackComp (Type w) g b).hom.app y.torsor.sheaf := by
    have h := congrArg (fun k => (QuotientIso.toIso k).hom.hom)
      ((QuotientObject.pullbackCompIso J A B d g b).hom_inv_id_app y)
    change ((QuotientObject.pullbackCompIso J A B d g b).hom.app y).toIso.hom.hom ≫
      _ = 𝟙 _ at h
    rw [QuotientObject.pullbackCompIso_hom_app_sheaf] at h
    let e := (J.overMapPullbackComp (Type w) g b).app y.torsor.sheaf
    exact (cancel_epi e.inv).1 (h.trans e.inv_hom_id.symm)
  unfold Pseudofunctor.LocallyDiscreteOpToCat.pullHom
  change ((QuotientObject.pullbackCompIso J A B d g a).hom.app x).toIso.hom.hom ≫
    (J.overMapPullback (Type w) g).map φ.toIso.hom.hom ≫
      ((QuotientObject.pullbackCompIso J A B d g b).inv.app y).toIso.hom.hom = _
  rw [QuotientObject.pullbackCompIso_hom_app_sheaf, hInv]
  rfl

/-- For an arbitrary sieve `R` on `S` (no covering hypothesis) and a descent datum `D` for the
abelian quotient stack pseudofunctor `[B/A]` indexed by the arrows of `R`: the descent datum for
TauCeti's torsor pseudofunctor of `carrierLiftGroupSheaf`, indexed by the same arrows, whose
objects are the lifted underlying torsors of `D` and whose common-refinement morphisms are the
lifts of the underlying equivariant transition isomorphisms of `D`; its compatibilities are
inherited from those of `D`. This is the descent datum to which TauCeti's gluing theorem
applies. -/
private def carrierLiftData {S : C} (R : Sieve S)
    (D : (abelianQuotientStack J A B d).DescentData
      (fun f : R.arrows.category => f.obj.hom)) :
    (Sheaf.torsorPseudofunctor (carrierLiftGroupSheaf J A)).DescentData
      (fun f : R.arrows.category => f.obj.hom) where
  obj i := carrierLiftTorsor J A (D.obj i).torsor
  hom _ q _ _ f₁ f₂ h₁ h₂ := carrierLiftHom J A f₁ f₂ (D.hom q f₁ f₂ h₁ h₂).toIso.hom
  hom_self Y q i f hf := by
    apply Sheaf.Torsor.hom_ext
    let L := sheafCompose (J.over Y) uliftFunctor.{max u v, w}
    have e := congrArg (fun k => L.map (QuotientIso.toIso k).hom.hom) (D.hom_self q f hf)
    exact e.trans (L.map_id _)
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ h₁ h₂ h₃ := by
    apply Sheaf.Torsor.hom_ext
    let L := sheafCompose (J.over Y) uliftFunctor.{max u v, w}
    let a := (D.hom q f₁ f₂ h₁ h₂).toIso.hom.hom
    let b := (D.hom q f₂ f₃ h₂ h₃).toIso.hom.hom
    have e := congrArg (fun k => L.map (QuotientIso.toIso k).hom.hom)
      (D.hom_comp q f₁ f₂ f₃ h₁ h₂ h₃)
    exact (L.map_comp a b).symm.trans e
  pullHom_hom Z Y g q q' hq i₁ i₂ f₁ f₂ h₁ h₂ gf₁ gf₂ hg₁ hg₂ := by
    subst hg₁ hg₂
    apply Sheaf.Torsor.hom_ext
    have h := congrArg (fun k => (QuotientIso.toIso k).hom.hom)
      (D.pullHom_hom g q q' hq f₁ f₂ h₁ h₂ _ _ rfl rfl)
    have h' := (QuotientIso.pullHom_sheaf J A B d f₁ f₂ g (D.hom q f₁ f₂ h₁ h₂)).symm.trans h
    let L := sheafCompose (J.over Z) uliftFunctor.{max u v, w}
    have e := congrArg L.map h'
    let G := carrierLiftGroupSheaf J A
    let P₁ := carrierLiftTorsor J A (D.obj i₁).torsor
    let P₂ := carrierLiftTorsor J A (D.obj i₂).torsor
    let φ := carrierLiftHom J A f₁ f₂ (D.hom q f₁ f₂ h₁ h₂).toIso.hom
    let c₁ := ((Sheaf.torsorPseudofunctor G).mapComp' f₁.op.toLoc g.op.toLoc
      (g ≫ f₁).op.toLoc rfl).hom.toNatTrans.app P₁
    let c₂ := ((Sheaf.torsorPseudofunctor G).mapComp' f₂.op.toLoc g.op.toLoc
      (g ≫ f₂).op.toLoc rfl).inv.toNatTrans.app P₂
    let φ' := ((Sheaf.torsorPseudofunctor G).map g.op.toLoc).toFunctor.map φ
    have h₁' : c₁.hom = L.map ((J.overMapPullbackComp (Type w) g f₁).inv.app
        (D.obj i₁).torsor.sheaf) := by
      refine (Sheaf.torsorPseudofunctor_mapComp'_hom_app_hom G f₁.op.toLoc g.op.toLoc
        (g ≫ f₁).op.toLoc rfl P₁).trans ?_
      erw [Pseudofunctor.mapComp'_eq_mapComp]
      rfl
    have h₂' : c₂.hom = L.map ((J.overMapPullbackComp (Type w) g f₂).hom.app
        (D.obj i₂).torsor.sheaf) := by
      refine (Sheaf.torsorPseudofunctor_mapComp'_inv_app_hom G f₂.op.toLoc g.op.toLoc
        (g ≫ f₂).op.toLoc rfl P₂).trans ?_
      erw [Pseudofunctor.mapComp'_eq_mapComp]
      rfl
    have hφ : φ'.hom = L.map
        ((J.overMapPullback (Type w) g).map (D.hom q f₁ f₂ h₁ h₂).toIso.hom.hom) :=
      Sheaf.torsorPseudofunctor_map_toFunctor_map_hom G g.op.toLoc φ
    change c₁.hom ≫ φ'.hom ≫ c₂.hom =
      L.map (D.hom q' (g ≫ f₁) (g ≫ f₂) _ _).toIso.hom.hom
    let a := (J.overMapPullbackComp (Type w) g f₁).inv.app (D.obj i₁).torsor.sheaf
    let b := (J.overMapPullback (Type w) g).map (D.hom q f₁ f₂ h₁ h₂).toIso.hom.hom
    let c := (J.overMapPullbackComp (Type w) g f₂).hom.app (D.obj i₂).torsor.sheaf
    have hMap : L.map (a ≫ b ≫ c) = L.map a ≫ L.map b ≫ L.map c :=
      (L.map_comp a (b ≫ c)).trans (congrArg (L.map a ≫ ·) (L.map_comp b c))
    exact (congrArg₂ (· ≫ ·) h₁' (congrArg₂ (· ≫ ·) hφ h₂')).trans (hMap.symm.trans e)

/-- The carrier of a descent datum of quotient objects: a sheaf of sets on the slice over `S`
with identifications to the local torsor sheaves, compatible with the descent transitions.
The proof uses TauCeti's `Sheaf.torsorPseudofunctor.glueTorsor` in the larger universe and
`Sheaf.essImage_sheafCompose_uliftFunctor_iff` to recover the original coefficient universe. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack.effective_descent.carrier_descent"]
theorem abelianQuotientStack_essSurj_carrierDescent
    {S : C} (R : Sieve S) (hR : R ∈ J S)
    (D : (abelianQuotientStack J A B d).DescentData
      (fun f : R.arrows.category => f.obj.hom)) :
    ∃ (carrier : Sheaf (J.over S) (Type w))
      (carrierIso : ∀ (f : R.arrows.category),
        (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (D.obj f).torsor.sheaf)
      (comparison : ∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
          (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
          (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
          (J.overMapPullback (Type w) f₁).obj (D.obj i₁).torsor.sheaf ≅
            (J.overMapPullback (Type w) f₂).obj (D.obj i₂).torsor.sheaf),
    (∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q)
        (W : Over Y) (a : (A.over Y).obj.obj (op W))
        (p : ((D.obj i₁).torsor.sheaf).obj.obj (op ((Over.map f₁).obj W))),
      (comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over i₁.obj.left) (op ((Over.map f₁).obj W))
            (Multiplicative.ofAdd a) • p) =
        @HSMul.hSMul _ (((D.obj i₂).torsor.sheaf).obj.obj (op ((Over.map f₂).obj W))) _ instHSMul
          (abelianSheafToGrpSheafObjEquiv (A.over i₂.obj.left) (op ((Over.map f₂).obj W))
            (Multiplicative.ofAdd a))
          ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W) p)) ∧
    (∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app carrier).inv ≫
          (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
          (comparison q f₁ f₂ hf₁ hf₂).hom ≫
          (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
          ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app carrier).hom =
        ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app carrier)) ∧
    (∀ {Y : C} (q : Y ⟶ S) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      (comparison q f₁ f₂ hf₁ hf₂).hom =
        (D.hom q f₁ f₂ hf₁ hf₂).toIso.hom.hom) := by
  classical
  let f (i : R.arrows.category) := i.obj.hom
  let L (U : C) := sheafCompose (J.over U) uliftFunctor.{max u v, w}
  let D' := carrierLiftData J A B d R D
  let E := (Sheaf.torsorPseudofunctor.toSheafDescentData f).obj D'
  have hf : Sieve.ofArrows (fun i : R.arrows.category => i.obj.left) f ∈ J S := by
    simpa only [f, Sieve.ofArrows_category] using hR
  let P := Sheaf.torsorPseudofunctor.glueTorsor D' hf
  have hP : ∀ W, Small.{w} (P.sheaf.obj.obj W) := by
    intro W
    by_cases h : Nonempty (P.sheaf.obj.obj W)
    · let p := h.some
      let e : ((carrierLiftGroupSheaf J A).over S).obj.obj W ≃ P.sheaf.obj.obj W :=
        Equiv.ofBijective (fun g => g • p)
          ⟨P.smul_left_injective p, fun q => ⟨P.sdiv q p, P.sdiv_smul q p⟩⟩
      let e₀ : ULift.{max u v} (((abelianSheafToGrpSheaf J).obj A).obj.obj (op W.unop.left)) ≃
          P.sheaf.obj.obj W := e
      exact small_of_injective (Equiv.ulift.injective.comp e₀.symm.injective)
    · letI : IsEmpty (P.sheaf.obj.obj W) := not_nonempty_iff.mp h
      infer_instance
  obtain ⟨carrier, ⟨j⟩⟩ := (Sheaf.essImage_sheafCompose_uliftFunctor_iff P.sheaf).2 hP
  let j' : ((J.pseudofunctorOver (Type (max u v w))).toDescentData f).obj
      ((L S).obj carrier) ≅ E :=
    ((J.pseudofunctorOver (Type (max u v w))).toDescentData f).mapIso j ≪≫
      GrothendieckTopology.pseudofunctorOver.toDescentDataGlueIso E
  let liftedIso (i : R.arrows.category) :
      (L i.obj.left).obj ((J.overMapPullback (Type w) (f i)).obj carrier) ≅
        (L i.obj.left).obj (D.obj i).torsor.sheaf :=
    { hom := j'.hom.hom i
      inv := j'.inv.hom i
      hom_inv_id := congrArg (fun k => k.hom i) j'.hom_inv_id
      inv_hom_id := congrArg (fun k => k.hom i) j'.inv_hom_id }
  let carrierIso (i : R.arrows.category) :
      (J.overMapPullback (Type w) (f i)).obj carrier ≅ (D.obj i).torsor.sheaf :=
    (L i.obj.left).preimageIso (liftedIso i)
  refine ⟨carrier, carrierIso, fun {Y} q {_ _} f₁ f₂ h₁ h₂ =>
    (Sheaf.Torsor.toSheaf ((abelianSheafToGrpSheaf (J.over Y)).obj (A.over Y))).mapIso
      (D.hom q f₁ f₂ h₁ h₂).toIso, ?_, ?_, ?_⟩
  · intro Y q i₁ i₂ f₁ f₂ h₁ h₂ W a p
    have h := (D.hom q f₁ f₂ h₁ h₂).toIso.hom.map_smul (op W)
      (abelianSheafToGrpSheafObjEquiv (A.over Y) (op W) (Multiplicative.ofAdd a)) p
    exact (congrArg _ (Torsor.pullback_smul J A f₁ (D.obj i₁).torsor W a p).symm).trans
      (h.trans (Torsor.pullback_smul J A f₂ (D.obj i₂).torsor W a _))
  · intro Y q i₁ i₂ f₁ f₂ h₁ h₂
    let τ := (((J.pseudofunctorOver (Type w)).toDescentData f).obj carrier).hom q f₁ f₂ h₁ h₂
    let α := (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom
    let β := (J.overMapPullback (Type w) f₂).map (carrierIso i₂).hom
    let θ := (D.hom q f₁ f₂ h₁ h₂).toIso.hom.hom
    have hIso (i : R.arrows.category) :
        (L i.obj.left).map (carrierIso i).hom = j'.hom.hom i := by
      change (L i.obj.left).map ((L i.obj.left).preimageIso (liftedIso i)).hom = _
      rw [Functor.preimageIso_hom, Functor.map_preimage]
    have hτ : (L Y).map τ =
        (((J.pseudofunctorOver (Type (max u v w))).toDescentData f).obj
          ((L S).obj carrier)).hom q f₁ f₂ h₁ h₂ := by
      apply ObjectProperty.hom_ext
      ext W p
      obtain ⟨W⟩ := W
      have h₀ := J.pseudofunctorOver_toDescentData_obj_hom_hom_app f carrier q f₁ f₂ h₁ h₂ W
      have h' := J.pseudofunctorOver_toDescentData_obj_hom_hom_app f
        ((L S).obj carrier) q f₁ f₂ h₁ h₂ W
      rw [h']
      change ULift.up (τ.hom.app (op W) p.down) = ULift.up _
      exact congrArg ULift.up (ConcreteCategory.congr_hom h₀ p.down)
    have hcomm : α ≫ θ = τ ≫ β := by
      apply (L Y).map_injective
      have h := j'.hom.comm q f₁ f₂ h₁ h₂
      rw [← hIso i₁, ← hIso i₂, Sheaf.torsorPseudofunctor.toSheafDescentData_obj_hom] at h
      exact ((L Y).map_comp α θ).trans
        (h.trans ((congrArg (· ≫ (L Y).map β) hτ).symm.trans ((L Y).map_comp τ β).symm))
    have hFactor : τ =
        ((J.overMapPullbackComp (Type w) f₁ (f i₁)).app carrier).hom ≫
          ((J.overMapPullbackCongr (A := Type w) (h₁.trans h₂.symm)).hom.app carrier) ≫
          ((J.overMapPullbackComp (Type w) f₂ (f i₂)).app carrier).inv := by
      apply ObjectProperty.hom_ext
      ext W p
      obtain ⟨W⟩ := W
      refine (ConcreteCategory.congr_hom
        (J.pseudofunctorOver_toDescentData_obj_hom_hom_app f carrier q f₁ f₂ h₁ h₂ W) p).trans ?_
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        Iso.app_hom, Iso.app_inv,
        GrothendieckTopology.overMapPullbackComp_hom_app_hom_app,
        GrothendieckTopology.overMapPullbackComp_inv_app_hom_app,
        GrothendieckTopology.overMapPullbackCongr_hom_app_hom_app]
      apply ConcreteCategory.congr_hom
      let a := (Over.mapComp f₁ (f i₁)).hom.app W
      let b := (Over.mapCongr (f₁ ≫ f i₁) (f₂ ≫ f i₂) (h₁.trans h₂.symm)).inv.app W
      let c := (Over.mapComp f₂ (f i₂)).inv.app W
      change carrier.obj.map _ = carrier.obj.map a.op ≫ carrier.obj.map b.op ≫ carrier.obj.map c.op
      have hmap : carrier.obj.map (a.op ≫ b.op ≫ c.op) =
          carrier.obj.map a.op ≫ carrier.obj.map b.op ≫ carrier.obj.map c.op :=
        (carrier.obj.map_comp a.op (b.op ≫ c.op)).trans
          (congrArg (carrier.obj.map a.op ≫ ·) (carrier.obj.map_comp b.op c.op))
      refine (congrArg carrier.obj.map (Quiver.Hom.unop_inj ?_)).trans hmap
      ext
      simp [a, b, c]
    change ((J.overMapPullbackComp (Type w) f₁ (f i₁)).app carrier).inv ≫
      α ≫ θ ≫ (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
        ((J.overMapPullbackComp (Type w) f₂ (f i₂)).app carrier).hom = _
    rw [← Category.assoc α θ, hcomm, hFactor]
    let c₁ := (J.overMapPullbackComp (Type w) f₁ (f i₁)).app carrier
    let c₂ := (J.overMapPullbackComp (Type w) f₂ (f i₂)).app carrier
    let e := (J.overMapPullback (Type w) f₂).mapIso (carrierIso i₂)
    let κ := (J.overMapPullbackCongr (A := Type w) (h₁.trans h₂.symm)).hom.app carrier
    change c₁.inv ≫ ((c₁.hom ≫ κ ≫ c₂.inv) ≫ e.hom) ≫ e.inv ≫ c₂.hom = κ
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  · intros
    rfl

end HodgeAtoms.Stack

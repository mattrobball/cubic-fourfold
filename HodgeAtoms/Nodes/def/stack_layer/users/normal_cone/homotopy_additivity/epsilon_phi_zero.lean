module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The unit comparison for `h(φ)` sends the zero section to the pushforward of the zero section. -/
@[blueprint "homotopy_additivity_epsilon_phi_zero"]
theorem QuotientObject.homotopy_additive_epsilon_phi_zero
    {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    {φ₀ : A.over U ⟶ A'.over U} {φ₁ : B.over U ⟶ B'.over U}
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d')) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    ∀ (F : (QuotientObject.pushforward φ₀ φ₁ comm).Braided),
    letI := F
    (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
        (ν ν' : (A'.over U).obj.obj (op W)),
        (Functor.LaxMonoidal.μ (QuotientObject.pushforward φ₀ φ₁ comm) x y).toIso.hom.hom.hom.app
            (op W)
            (quotientPicardSection J A' B' d' U _ _ W
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
                (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν') •
                (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) q)) =
          abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd (ν + ν')) •
            ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
              (quotientPicardSection J A B d U x y W p q)) →
    ∀ (e : QuotientObject.Trivialization J A B d U (𝟙_ (sliceQuotientObjects J A B d U)) 0)
      (e' : QuotientObject.Trivialization J A' B' d' U (𝟙_ (sliceQuotientObjects J A' B' d' U)) 0),
      (∀ (x : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)),
        (λ_ x).hom.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J A B d U _ x W
              (e.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) p) = p ∧
          (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J A B d U x _ W p
              (e.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)))) = p) →
      (∀ (x : sliceQuotientObjects J A' B' d' U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)),
        (λ_ x).hom.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J A' B' d' U _ x W
              (e'.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0))) p) = p ∧
          (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J A' B' d' U x _ W p
              (e'.iso.hom.hom.hom.app (op W)
                (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0)))) = p) →
      ∀ (W : Over U),
      (Functor.LaxMonoidal.ε (QuotientObject.pushforward φ₀ φ₁ comm)).toIso.hom.hom.hom.app
          (op W)
          (e'.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0))) =
        ((𝟙_ (sliceQuotientObjects J A B d U)).torsor.toMap
          ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
          (e.iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) := by
  classical
  letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
    quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
  letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
    quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
  letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
    quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
  letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
    quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
  refine fun F hFμ e e' helam helam' W => ?_
  letI := F
  let φG := (abelianSheafToGrpSheaf (J.over U)).map φ₀
  let ev {A₀ B₀ : Sheaf (J.over U) AddCommGrpCat.{w}} {d₀ : A₀ ⟶ B₀}
      {x y : QuotientObject (J.over U) A₀ B₀ d₀} (f : x ⟶ y)
      (p : x.torsor.sheaf.obj.obj (op W)) := f.toIso.hom.hom.hom.app (op W) p
  let s0 := e.iso.hom.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
  let z' := e'.iso.hom.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd 0))
  let t0 := ((𝟙_ (sliceQuotientObjects J A B d U)).torsor.toMap φG).hom.app (op W) s0
  let a := ev (Functor.LaxMonoidal.ε (QuotientObject.pushforward φ₀ φ₁ comm)) z'
  show a = t0
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj (op W)) t0 a
  obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)).surjective g
  let ν : (A'.over U).obj.obj (op W) := c.toAdd
  have ha : a = abelianSheafToGrpSheafObjEquiv (A'.over U) (op W)
      (Multiplicative.ofAdd ν) • t0 := by
    rw [← hg, show ν = c.toAdd from rfl, ofAdd_toAdd]
  have hpic' := quotientPicardSection_spec J A' B' d'
  obtain ⟨_, _, _, _, _, _, _, _, htensor'⟩ := hpic'.1 U
  have h1 : ev (Functor.LaxMonoidal.ε (QuotientObject.pushforward φ₀ φ₁ comm) ▷
        (QuotientObject.pushforward φ₀ φ₁ comm).obj (𝟙_ (sliceQuotientObjects J A B d U)))
      (quotientPicardSection J A' B' d' U _ _ W z' t0) =
      quotientPicardSection J A' B' d' U _ _ W a t0 := by
    have e1 : ev (Functor.LaxMonoidal.ε (QuotientObject.pushforward φ₀ φ₁ comm) ▷
          (QuotientObject.pushforward φ₀ φ₁ comm).obj (𝟙_ (sliceQuotientObjects J A B d U)))
        (quotientPicardSection J A' B' d' U _ _ W z' t0) =
        ev (Functor.LaxMonoidal.ε (QuotientObject.pushforward φ₀ φ₁ comm) ⊗ₘ
          𝟙 ((QuotientObject.pushforward φ₀ φ₁ comm).obj
            (𝟙_ (sliceQuotientObjects J A B d U))))
          (quotientPicardSection J A' B' d' U _ _ W z' t0) := by
      rw [tensorHom_id]
    rw [e1]
    exact htensor' (Functor.LaxMonoidal.ε (QuotientObject.pushforward φ₀ φ₁ comm))
      (𝟙 ((QuotientObject.pushforward φ₀ φ₁ comm).obj
        (𝟙_ (sliceQuotientObjects J A B d U)))) W z' t0
  have h2 : ev (Functor.LaxMonoidal.μ (QuotientObject.pushforward φ₀ φ₁ comm)
        (𝟙_ (sliceQuotientObjects J A B d U)) (𝟙_ (sliceQuotientObjects J A B d U)))
      (quotientPicardSection J A' B' d' U _ _ W a t0) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
        ((((𝟙_ (sliceQuotientObjects J A B d U)) ⊗
            (𝟙_ (sliceQuotientObjects J A B d U))).torsor.toMap φG).hom.app (op W)
          (quotientPicardSection J A B d U _ _ W s0 s0)) := by
    have h := hFμ (𝟙_ (sliceQuotientObjects J A B d U)) (𝟙_ (sliceQuotientObjects J A B d U))
      W s0 s0 ν 0
    simp only [add_zero, ofAdd_zero, map_one, one_smul] at h
    rw [ha]
    exact h
  have hcarrier : ∀ {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (f.pushforwardCarrierMap φ₀).hom.hom.app (op W)
          ((x.torsor.toMap φG).hom.app (op W) p) =
        ((y.torsor.toMap φG).hom.app (op W) (f.toIso.hom.hom.hom.app (op W) p)) :=
    fun {x y} f p => congrArg (fun k => k.hom.app (op W) p)
      (Sheaf.Torsor.toMap_mapLift _ _ :
        x.torsor.toMap φG ≫ (f.pushforwardCarrierMap φ₀).hom = _)
  have carrierSmul : ∀ {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y)
      (a : (A'.over U).obj.obj (op W))
      (q : (x.torsor.map φG).sheaf.obj.obj (op W)),
      (f.pushforwardCarrierMap φ₀).hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) • q) =
        abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd a) •
          ((f.pushforwardCarrierMap φ₀).hom.hom.app (op W) q) :=
    fun {x y} f a q => (f.pushforward_map_laws φ₀ φ₁ comm).1 W a q
  have h3 : ev ((QuotientObject.pushforward φ₀ φ₁ comm).map
        (λ_ (𝟙_ (sliceQuotientObjects J A B d U))).hom)
      (abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) •
        ((((𝟙_ (sliceQuotientObjects J A B d U)) ⊗
            (𝟙_ (sliceQuotientObjects J A B d U))).torsor.toMap φG).hom.app (op W)
          (quotientPicardSection J A B d U _ _ W s0 s0))) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) (op W) (Multiplicative.ofAdd ν) • t0 := by
    show ((λ_ (𝟙_ (sliceQuotientObjects J A B d U))).hom.pushforwardCarrierMap φ₀).hom.hom.app
        (op W) _ = _
    rw [carrierSmul, hcarrier]
    have hlam : (λ_ (𝟙_ (sliceQuotientObjects J A B d U))).hom.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J A B d U _ _ W s0 s0) = s0 :=
      (helam (𝟙_ (sliceQuotientObjects J A B d U)) W s0).1
    rw [hlam]
  have hlu := congrArg (fun k : (𝟙_ (sliceQuotientObjects J A' B' d' U) ⊗
        (QuotientObject.pushforward φ₀ φ₁ comm).obj (𝟙_ (sliceQuotientObjects J A B d U))) ⟶
        (QuotientObject.pushforward φ₀ φ₁ comm).obj (𝟙_ (sliceQuotientObjects J A B d U)) =>
      k.toIso.hom.hom.hom.app (op W) (quotientPicardSection J A' B' d' U _ _ W z' t0))
    (Functor.LaxMonoidal.left_unitality (QuotientObject.pushforward φ₀ φ₁ comm)
      (𝟙_ (sliceQuotientObjects J A B d U)))
  have hlam' : (λ_ ((QuotientObject.pushforward φ₀ φ₁ comm).obj
        (𝟙_ (sliceQuotientObjects J A B d U)))).hom.toIso.hom.hom.hom.app (op W)
      (quotientPicardSection J A' B' d' U _ _ W z' t0) = t0 :=
    (helam' ((QuotientObject.pushforward φ₀ φ₁ comm).obj
      (𝟙_ (sliceQuotientObjects J A B d U))) W t0).1
  have hlu' : t0 = ev ((QuotientObject.pushforward φ₀ φ₁ comm).map
        (λ_ (𝟙_ (sliceQuotientObjects J A B d U))).hom)
      (ev (Functor.LaxMonoidal.μ (QuotientObject.pushforward φ₀ φ₁ comm)
          (𝟙_ (sliceQuotientObjects J A B d U)) (𝟙_ (sliceQuotientObjects J A B d U)))
        (ev (Functor.LaxMonoidal.ε (QuotientObject.pushforward φ₀ φ₁ comm) ▷
            (QuotientObject.pushforward φ₀ φ₁ comm).obj
              (𝟙_ (sliceQuotientObjects J A B d U)))
          (quotientPicardSection J A' B' d' U _ _ W z' t0))) := by
    rw [hlam'] at hlu
    exact hlu
  rw [h1, h2, h3] at hlu'
  rw [← ha] at hlu'
  exact hlu'.symm

end HodgeAtoms.Stack

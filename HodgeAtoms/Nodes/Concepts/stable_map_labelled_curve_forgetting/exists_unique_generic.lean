module

public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.reassoc_lift_eval

/-!
# Generic existence-and-uniqueness lemma for lifted curve-forgetting transformations

Abstracts the existence/uniqueness argument of `stableMapLabelledCurveForgetting` over opaque
pseudofunctors so the kernel never unfolds the concrete stable-map or curve stacks.
-/

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Generic existence and uniqueness of the strong transformation whose lift after reassociation
and left whiskering agrees, on components and naturality components, with a fixed comparison. -/
theorem exists_unique_of_lift_eq
    {K K' : Type 1} [Bicategory.{0, 0} K] [Bicategory.{0, 0} K']
    (π : K' ⥤ᵖ K)
    (A : K' ⥤ᵖ Cat.{0, 1}) (A' : K ⥤ᵖ Cat.{0, 1}) (B : K ⥤ᵖ Cat.{0, 1})
    (F : K ⥤ᵖ Cat.{1, 1}) (W : B.comp catULift.{1} ⟶ F)
    (ord : (A'.comp catULift.{1}) ⟶ F)
    (ha : (π.comp B).comp catULift.{1} = π.comp (B.comp catULift.{1}))
    (d₀ : A ⟶ π.comp B)
    (baseObj : K' → K) (hbaseObj : ∀ a, baseObj a = π.obj a)
    (tr : ∀ a : K', (A.comp catULift.{1}).obj a → (A'.comp catULift.{1}).obj (π.obj a))
    (R : ∀ T : K, B.obj T ⥤ F.obj T)
    (hRobj : ∀ T : K, ∀ {X Y : B.obj T}, (R T).obj X = (R T).obj Y → X = Y)
    (hRmap : ∀ T : K, ∀ {X Y : B.obj T} (f g : X ⟶ Y),
      (R T).map f = (R T).map g → f = g)
    (hWapp : ∀ T : K, (W.app T).toFunctor =
      (ULiftHom.down : ULiftHom.{1} (B.obj T) ⥤ B.obj T) ⋙ R T)
    (hRnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (F.map g).toFunctor.obj ((R T₁).obj z) =
        (R T₂).obj ((B.map g).toFunctor.obj z))
    (hWnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
        𝟙 ((R T₂).obj ((B.map g).toFunctor.obj z)))
    (hApp₀ : ∀ a : K',
      ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
        (ULiftHom.up : B.obj (π.obj a) ⥤ ULiftHom.{1} (B.obj (π.obj a))) ⋙
        (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor)
    (hNat₀ : ∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((d₀.naturality f).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} ξ)) ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)) :
    (∀ a : K',
        ((liftStrongTrans.{1} d₀ ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor ≍
          (ord.app (baseObj a)).toFunctor) ∧
      (∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
        ((liftStrongTrans.{1} d₀ ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ ≍
          (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)) ∧
      ∀ d : A ⟶ π.comp B,
        (∀ a : K',
          ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor ≍
            (ord.app (baseObj a)).toFunctor) →
        (∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
          ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ ≍
            (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)) →
        d = d₀ := by
  have hmode := funext hbaseObj
  subst hmode
  have hnat_of : ∀ (d : A ⟶ π.comp B) {a b : K'} (f : a ⟶ b)
      (ξ : (A.comp catULift.{1}).obj a),
      ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ ≍
        (R (π.obj b)).map ((d.naturality f).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} ξ)) := by
    intro d a b f ξ
    let y : B.obj (π.obj a) := (d.app a).toFunctor.obj (ULiftHom.objDown.{1, 1} ξ)
    have hWval : (W.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} y) =
        (R (π.obj a)).obj y := by
      have hh := Functor.congr_obj (hWapp (π.obj a)) (ULiftHom.objUp.{1, 1} y)
      have hdown : (ULiftHom.down : ULiftHom.{1} (B.obj (π.obj a)) ⥤ B.obj (π.obj a)).obj
          (ULiftHom.objUp.{1, 1} y) = y :=
        (ULiftHom.down_obj (ULiftHom.objUp.{1, 1} y)).trans
          (objDown_objUp.{1, 1} y)
      have h1 : (ULiftHom.down ⋙ R (π.obj a)).obj (ULiftHom.objUp.{1, 1} y) =
          (R (π.obj a)).obj y :=
        (Functor.comp_obj (ULiftHom.down) (R (π.obj a)) (ULiftHom.objUp.{1, 1} y)).trans
          (congrArg (R (π.obj a)).obj hdown)
      exact hh.trans h1
    have hcod : (F.map (π.map f)).toFunctor.obj
        ((W.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} y)) =
        (R (π.obj b)).obj ((B.map (π.map f)).toFunctor.obj y) :=
      (congrArg (F.map (π.map f)).toFunctor.obj hWval).trans (hRnat (π.map f) y)
    exact liftStrongTrans_comp_eqToHom_comp_whiskerLeft_naturality_of_id
      π d ha W f ξ (R (π.obj b)) (hWapp (π.obj b)) hcod (hWnat (π.map f) y)
  have hexApp : ∀ a : K',
      ((liftStrongTrans.{1} d₀ ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor ≍
        (ord.app (π.obj a)).toFunctor := by
    intro a
    have h := liftStrongTrans_comp_eqToHom_comp_whiskerLeft_app π d₀ ha W a
    exact (heq_of_eq h).trans (hApp₀ a)
  have hexNat : ∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      ((liftStrongTrans.{1} d₀ ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ) := by
    intro a b f ξ
    exact (hnat_of d₀ f ξ).trans (hNat₀ f ξ)
  refine ⟨hexApp, hexNat, ?_⟩
  intro d hdapp hdnat
  have hfun_eq : ∀ {C D : Cat.{0, 1}} {E : Cat.{1, 1}} (F₁ F₂ : C ⟶ D)
      (r : D ⥤ E) (hr_obj : ∀ {X Y : D}, r.obj X = r.obj Y → X = Y)
      (hr_map : ∀ {X Y : D} (f g : X ⟶ Y), r.map f = r.map g → f = g)
      (h : (ULiftHom.down : ULiftHom.{1} (C : Type 1) ⥤ (C : Type 1)) ⋙
            F₁.toFunctor ⋙ r =
          (ULiftHom.down : ULiftHom.{1} (C : Type 1) ⥤ (C : Type 1)) ⋙
            F₂.toFunctor ⋙ r),
      F₁ = F₂ := by
    intro C D E F₁ F₂ r hr_obj hr_map h
    apply Cat.Hom.ext
    have hobj : ∀ X : (C : Type 1), F₁.toFunctor.obj X = F₂.toFunctor.obj X := by
      intro X
      have hx := congrArg (fun G => G.obj (ULiftHom.objUp X)) h
      have hx' : r.obj (F₁.toFunctor.obj X) = r.obj (F₂.toFunctor.obj X) := by
        simpa only [Functor.comp_obj, ULiftHom.down_obj, objDown_objUp] using hx
      exact hr_obj hx'
    refine CategoryTheory.Functor.ext hobj (fun X Y f => ?_)
    apply hr_map
    have hmap := Functor.congr_hom h (ULift.up f)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact hmap
  have happ : ∀ a : K', d.app a = d₀.app a := by
    intro a
    have h1 : ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor =
        ((liftStrongTrans.{1} d₀ ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor :=
      eq_of_heq ((hdapp a).trans (hexApp a).symm)
    rw [liftStrongTrans_comp_eqToHom_comp_whiskerLeft_app π d ha W a,
        liftStrongTrans_comp_eqToHom_comp_whiskerLeft_app π d₀ ha W a] at h1
    have h2 : (ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ (A.obj a : Type 1)) ⋙
          (d.app a).toFunctor ⋙ R (π.obj a) =
        (ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ (A.obj a : Type 1)) ⋙
          (d₀.app a).toFunctor ⋙ R (π.obj a) := by
      rw [hWapp (π.obj a)] at h1
      exact h1
    exact hfun_eq (d.app a) (d₀.app a) (R (π.obj a)) (hRobj (π.obj a))
      (fun f g hfg => hRmap (π.obj a) f g hfg) h2
  refine HodgeAtoms.strongTrans_ext_heq happ (fun {a b} f => ?_)
  have hiso : ∀ {C D : Cat.{0, 1}} {F₁ F₂ G₁ G₂ : C ⟶ D}
      (hF : F₁ = F₂) (hG : G₁ = G₂) (e₁ : F₁ ≅ G₁) (e₂ : F₂ ≅ G₂),
      (∀ x : (C : Type 1), e₁.hom.toNatTrans.app x ≍ e₂.hom.toNatTrans.app x) → e₁ ≍ e₂ := by
    intro C D F₁ F₂ G₁ G₂ hF hG e₁ e₂ hx
    subst hF hG
    apply heq_of_eq
    ext x
    exact eq_of_heq (hx x)
  refine hiso (congrArg (fun K => A.map f ≫ K) (happ b))
    (congrArg (fun K => K ≫ (π.comp B).map f) (happ a))
    (d.naturality f) (d₀.naturality f) (fun X => ?_)
  have hmorph_inj : ∀ {X₁ X₂ Y₁ Y₂ : B.obj (π.obj b)}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (m₁ : X₁ ⟶ Y₁) (m₂ : X₂ ⟶ Y₂),
      (R (π.obj b)).map m₁ ≍ (R (π.obj b)).map m₂ → m₁ ≍ m₂ := by
    intro X₁ X₂ Y₁ Y₂ hX hY m₁ m₂ hm
    subst hX hY
    exact heq_of_eq (hRmap (π.obj b) m₁ m₂ (eq_of_heq hm))
  refine hmorph_inj
    (congrArg (fun K : A.obj b ⟶ B.obj (π.obj b) =>
      K.toFunctor.obj ((A.map f).toFunctor.obj X)) (happ b))
    (congrArg (fun K : A.obj a ⟶ B.obj (π.obj a) =>
      ((B.map (π.map f)).toFunctor.obj (K.toFunctor.obj X))) (happ a))
    _ _ ?_
  let ξ : (A.comp catULift.{1}).obj a := ULiftHom.objUp.{1, 1} X
  have hmid :
      ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ ≍
      ((liftStrongTrans.{1} d₀ ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ :=
    (hdnat f ξ).trans (hexNat f ξ).symm
  exact (hnat_of d f ξ).symm.trans (hmid.trans (hnat_of d₀ f ξ))

/-- Component clause of `exists_unique_of_lift_eq` for the existence of the component functors. -/
theorem exists_app_of_lift_eq
    {K K' : Type 1} [Bicategory.{0, 0} K] [Bicategory.{0, 0} K']
    (π : K' ⥤ᵖ K)
    (A : K' ⥤ᵖ Cat.{0, 1}) (A' : K ⥤ᵖ Cat.{0, 1}) (B : K ⥤ᵖ Cat.{0, 1})
    (F : K ⥤ᵖ Cat.{1, 1}) (W : B.comp catULift.{1} ⟶ F)
    (ord : (A'.comp catULift.{1}) ⟶ F)
    (ha : (π.comp B).comp catULift.{1} = π.comp (B.comp catULift.{1}))
    (d₀ : A ⟶ π.comp B)
    (baseObj : K' → K) (hbaseObj : ∀ a, baseObj a = π.obj a)
    (tr : ∀ a : K', (A.comp catULift.{1}).obj a → (A'.comp catULift.{1}).obj (π.obj a))
    (R : ∀ T : K, B.obj T ⥤ F.obj T)
    (hRobj : ∀ T : K, ∀ {X Y : B.obj T}, (R T).obj X = (R T).obj Y → X = Y)
    (hRmap : ∀ T : K, ∀ {X Y : B.obj T} (f g : X ⟶ Y),
      (R T).map f = (R T).map g → f = g)
    (hWapp : ∀ T : K, (W.app T).toFunctor =
      (ULiftHom.down : ULiftHom.{1} (B.obj T) ⥤ B.obj T) ⋙ R T)
    (hRnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (F.map g).toFunctor.obj ((R T₁).obj z) =
        (R T₂).obj ((B.map g).toFunctor.obj z))
    (hWnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
        𝟙 ((R T₂).obj ((B.map g).toFunctor.obj z)))
    (hApp₀ : ∀ a : K',
      ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
        (ULiftHom.up : B.obj (π.obj a) ⥤ ULiftHom.{1} (B.obj (π.obj a))) ⋙
        (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor)
    (hNat₀ : ∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((d₀.naturality f).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} ξ)) ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)) :
    ∀ a : K',
      ((liftStrongTrans.{1} d₀ ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor ≍
        (ord.app (baseObj a)).toFunctor := by
  obtain ⟨happ, _⟩ := exists_unique_of_lift_eq π A A' B F W ord ha d₀ baseObj hbaseObj tr R hRobj hRmap
    hWapp hRnat hWnat hApp₀ hNat₀
  exact happ

/-- Component clause of `exists_unique_of_lift_eq` for the existence of the naturality components. -/
theorem exists_nat_of_lift_eq
    {K K' : Type 1} [Bicategory.{0, 0} K] [Bicategory.{0, 0} K']
    (π : K' ⥤ᵖ K)
    (A : K' ⥤ᵖ Cat.{0, 1}) (A' : K ⥤ᵖ Cat.{0, 1}) (B : K ⥤ᵖ Cat.{0, 1})
    (F : K ⥤ᵖ Cat.{1, 1}) (W : B.comp catULift.{1} ⟶ F)
    (ord : (A'.comp catULift.{1}) ⟶ F)
    (ha : (π.comp B).comp catULift.{1} = π.comp (B.comp catULift.{1}))
    (d₀ : A ⟶ π.comp B)
    (baseObj : K' → K) (hbaseObj : ∀ a, baseObj a = π.obj a)
    (tr : ∀ a : K', (A.comp catULift.{1}).obj a → (A'.comp catULift.{1}).obj (π.obj a))
    (R : ∀ T : K, B.obj T ⥤ F.obj T)
    (hRobj : ∀ T : K, ∀ {X Y : B.obj T}, (R T).obj X = (R T).obj Y → X = Y)
    (hRmap : ∀ T : K, ∀ {X Y : B.obj T} (f g : X ⟶ Y),
      (R T).map f = (R T).map g → f = g)
    (hWapp : ∀ T : K, (W.app T).toFunctor =
      (ULiftHom.down : ULiftHom.{1} (B.obj T) ⥤ B.obj T) ⋙ R T)
    (hRnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (F.map g).toFunctor.obj ((R T₁).obj z) =
        (R T₂).obj ((B.map g).toFunctor.obj z))
    (hWnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
        𝟙 ((R T₂).obj ((B.map g).toFunctor.obj z)))
    (hApp₀ : ∀ a : K',
      ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
        (ULiftHom.up : B.obj (π.obj a) ⥤ ULiftHom.{1} (B.obj (π.obj a))) ⋙
        (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor)
    (hNat₀ : ∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((d₀.naturality f).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} ξ)) ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)) :
    ∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      ((liftStrongTrans.{1} d₀ ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ) := by
  obtain ⟨_, hrest⟩ := exists_unique_of_lift_eq π A A' B F W ord ha d₀ baseObj hbaseObj tr R hRobj hRmap
    hWapp hRnat hWnat hApp₀ hNat₀
  exact hrest.1

/-- Component clause of `exists_unique_of_lift_eq` for uniqueness. -/
theorem unique_of_lift_eq
    {K K' : Type 1} [Bicategory.{0, 0} K] [Bicategory.{0, 0} K']
    (π : K' ⥤ᵖ K)
    (A : K' ⥤ᵖ Cat.{0, 1}) (A' : K ⥤ᵖ Cat.{0, 1}) (B : K ⥤ᵖ Cat.{0, 1})
    (F : K ⥤ᵖ Cat.{1, 1}) (W : B.comp catULift.{1} ⟶ F)
    (ord : (A'.comp catULift.{1}) ⟶ F)
    (ha : (π.comp B).comp catULift.{1} = π.comp (B.comp catULift.{1}))
    (d₀ : A ⟶ π.comp B)
    (baseObj : K' → K) (hbaseObj : ∀ a, baseObj a = π.obj a)
    (tr : ∀ a : K', (A.comp catULift.{1}).obj a → (A'.comp catULift.{1}).obj (π.obj a))
    (R : ∀ T : K, B.obj T ⥤ F.obj T)
    (hRobj : ∀ T : K, ∀ {X Y : B.obj T}, (R T).obj X = (R T).obj Y → X = Y)
    (hRmap : ∀ T : K, ∀ {X Y : B.obj T} (f g : X ⟶ Y),
      (R T).map f = (R T).map g → f = g)
    (hWapp : ∀ T : K, (W.app T).toFunctor =
      (ULiftHom.down : ULiftHom.{1} (B.obj T) ⥤ B.obj T) ⋙ R T)
    (hRnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (F.map g).toFunctor.obj ((R T₁).obj z) =
        (R T₂).obj ((B.map g).toFunctor.obj z))
    (hWnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
        𝟙 ((R T₂).obj ((B.map g).toFunctor.obj z)))
    (hApp₀ : ∀ a : K',
      ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
        (ULiftHom.up : B.obj (π.obj a) ⥤ ULiftHom.{1} (B.obj (π.obj a))) ⋙
        (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor)
    (hNat₀ : ∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((d₀.naturality f).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} ξ)) ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)) :
    ∀ d : A ⟶ π.comp B,
      (∀ a : K',
        ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor ≍
          (ord.app (baseObj a)).toFunctor) →
      (∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
        ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).naturality f).hom.toNatTrans.app ξ ≍
          (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)) →
      d = d₀ := by
  obtain ⟨_, hrest⟩ := exists_unique_of_lift_eq π A A' B F W ord ha d₀ baseObj hbaseObj tr R hRobj hRmap
    hWapp hRnat hWnat hApp₀ hNat₀
  exact hrest.2

end HodgeAtoms.Stack

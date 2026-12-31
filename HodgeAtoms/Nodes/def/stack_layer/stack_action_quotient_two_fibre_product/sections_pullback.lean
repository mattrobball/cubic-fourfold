module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Whiskering
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.eq_of_comp_fiberInclusion

public section

open CategoryTheory

namespace HodgeAtoms.Stack

variable {D B C : Type*} [Category* D] [Category* B] [Category* C]

/-- The components of a morphism of sections of `π` over `P` lie over identities. -/
private theorem section_app_vertical (π : C ⥤ B) (P : D ⥤ B)
    {Φ Φ' : ((Functor.whiskeringRight D C B).obj π).Fiber P} (φ : Φ ⟶ Φ') (d : D) :
    ∃ h, π.map (φ.1.app d) = eqToHom h := by
  have := φ.2
  have h := IsHomLift.fac' ((Functor.whiskeringRight D C B).obj π) (𝟙 P) φ.1
  have h' := congrArg (fun τ => τ.app d) h
  simp only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, NatTrans.comp_app,
    eqToHom_app, NatTrans.id_app] at h'
  refine ⟨?_, ?_⟩
  swap
  · refine h'.trans ?_
    erw [Category.id_comp, eqToHom_trans]

/-- A natural transformation with vertical components is a morphism of sections. -/
private theorem section_hom_exists (π : C ⥤ B) (P : D ⥤ B)
    (Φ Φ' : ((Functor.whiskeringRight D C B).obj π).Fiber P) (ψ : Φ.1 ⟶ Φ'.1)
    (hψ : ∀ d, ∃ h, π.map (ψ.app d) = eqToHom h) : ∃ φ : Φ ⟶ Φ', φ.1 = ψ := by
  refine ⟨⟨ψ, IsHomLift.of_fac' _ _ _ Φ.2 Φ'.2 ?_⟩, rfl⟩
  ext d
  obtain ⟨h, e⟩ := hψ d
  simp only [Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, NatTrans.comp_app,
    eqToHom_app, NatTrans.id_app, e]
  erw [Category.id_comp, eqToHom_trans]

/-- Componentwise isomorphisms with vertical components give an isomorphism of sections. -/
private theorem section_iso_exists (π : C ⥤ B) (P : D ⥤ B)
    (Φ Φ' : ((Functor.whiskeringRight D C B).obj π).Fiber P)
    (i : ∀ d, Φ.1.obj d ≅ Φ'.1.obj d)
    (nat : ∀ {a b : D} (f : a ⟶ b), Φ.1.map f ≫ (i b).hom = (i a).hom ≫ Φ'.1.map f)
    (vert : ∀ d, ∃ h, π.map (i d).hom = eqToHom h) :
    ∃ e : Φ ≅ Φ', ∀ d, e.hom.1.app d = (i d).hom := by
  let j : Φ.1 ≅ Φ'.1 := NatIso.ofComponents i nat
  obtain ⟨a, ha⟩ := section_hom_exists π P Φ Φ' j.hom vert
  obtain ⟨b, hb⟩ := section_hom_exists π P Φ' Φ j.inv (fun d => by
    obtain ⟨h, e⟩ := vert d
    exact ⟨h.symm, congrArg Iso.inv (show π.mapIso (i d) = eqToIso h from Iso.ext e)⟩)
  refine ⟨⟨a, b, ?_, ?_⟩, fun d => ?_⟩
  · apply Functor.Fiber.hom_ext
    change a.1 ≫ b.1 = 𝟙 _
    rw [ha, hb, j.hom_inv_id]
  · apply Functor.Fiber.hom_ext
    change b.1 ≫ a.1 = 𝟙 _
    rw [ha, hb, j.inv_hom_id]
  · change a.1.app d = _
    rw [ha]
    rfl

variable {V C₁ C₂ C₀ : Type*} [Category* V] [Category* C₁] [Category* C₂] [Category* C₀]

/-- Sections of a square of categories over a base which is a 2-pullback (on arrows, and on
objects for vertical isomorphisms) form a 2-pullback square of categories. -/
theorem exists_sections_pullback (π₀ : C₀ ⥤ B) (Q : C₁ ⥤ C₀) (t : C₂ ⥤ C₀) (K : V ⥤ C₁)
    (R : V ⥤ C₂) (ε : K ⋙ Q ≅ R ⋙ t) (hε : ∀ v, ∃ h, π₀.map (ε.hom.app v) = eqToHom h)
    (full : ∀ {x y : V} (n : K.obj x ⟶ K.obj y) (g : R.obj x ⟶ R.obj y),
      Q.map n ≫ ε.hom.app y = ε.hom.app x ≫ t.map g → ∃! h : x ⟶ y, K.map h = n ∧ R.map h = g)
    (ess : ∀ (y : C₁) (c : C₂) (ζ : Q.obj y ≅ t.obj c), (∃ h, π₀.map ζ.hom = eqToHom h) →
      ∃ (z : V) (k : y ≅ K.obj z) (l : c ≅ R.obj z),
        Q.map k.hom ≫ ε.hom.app z = ζ.hom ≫ t.map l.hom ∧ ∃ h, π₀.map (Q.map k.hom) = eqToHom h)
    (hR : R ⋙ t ⋙ π₀ = K ⋙ Q ⋙ π₀) (P : D ⥤ B)
    (K' : ((Functor.whiskeringRight D V B).obj (K ⋙ Q ⋙ π₀)).Fiber P ⥤
      ((Functor.whiskeringRight D C₁ B).obj (Q ⋙ π₀)).Fiber P)
    (R' : ((Functor.whiskeringRight D V B).obj (K ⋙ Q ⋙ π₀)).Fiber P ⥤
      ((Functor.whiskeringRight D C₂ B).obj (t ⋙ π₀)).Fiber P)
    (Q' : ((Functor.whiskeringRight D C₁ B).obj (Q ⋙ π₀)).Fiber P ⥤
      ((Functor.whiskeringRight D C₀ B).obj π₀).Fiber P)
    (t' : ((Functor.whiskeringRight D C₂ B).obj (t ⋙ π₀)).Fiber P ⥤
      ((Functor.whiskeringRight D C₀ B).obj π₀).Fiber P)
    (hK' : K' ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringRight D V C₁).obj K)
    (hR' : R' ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringRight D V C₂).obj R)
    (hQ' : Q' ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringRight D C₁ C₀).obj Q)
    (ht' : t' ⋙ Functor.Fiber.fiberInclusion =
      Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringRight D C₂ C₀).obj t) :
    ∃ ε' : K' ⋙ Q' ≅ R' ⋙ t',
      (∀ Φ d, ∃ h₁ h₂, ((ε'.hom.app Φ).1).app d =
        eqToHom h₁ ≫ ε.hom.app (Φ.1.obj d) ≫ eqToHom h₂) ∧
      (∀ {x y} (n : K'.obj x ⟶ K'.obj y) (g : R'.obj x ⟶ R'.obj y),
        Q'.map n ≫ ε'.hom.app y = ε'.hom.app x ≫ t'.map g →
          ∃! h : x ⟶ y, K'.map h = n ∧ R'.map h = g) ∧
      ∀ y c (ζ : Q'.obj y ≅ t'.obj c), ∃ (z : _) (k : y ≅ K'.obj z) (l : c ≅ R'.obj z),
        Q'.map k.hom ≫ ε'.hom.app z = ζ.hom ≫ t'.map l.hom := by
  have h1 : (Functor.Fiber.fiberInclusion (p := (Functor.whiskeringRight D V B).obj (K ⋙ Q ⋙ π₀))
        (S := P) ⋙ (Functor.whiskeringRight D V C₁).obj K) ⋙
      (Functor.whiskeringRight D C₁ B).obj (Q ⋙ π₀) = (Functor.const _).obj P :=
    Functor.Fiber.fiberInclusion_comp_eq_const
  have h2 : (Functor.Fiber.fiberInclusion (p := (Functor.whiskeringRight D V B).obj (K ⋙ Q ⋙ π₀))
        (S := P) ⋙ (Functor.whiskeringRight D V C₂).obj R) ⋙
      (Functor.whiskeringRight D C₂ B).obj (t ⋙ π₀) = (Functor.const _).obj P :=
    (congrArg (fun F => Functor.Fiber.fiberInclusion
      (p := (Functor.whiskeringRight D V B).obj (K ⋙ Q ⋙ π₀)) (S := P) ⋙
        (Functor.whiskeringRight D V B).obj F) hR).trans Functor.Fiber.fiberInclusion_comp_eq_const
  have h3 : (Functor.Fiber.fiberInclusion (p := (Functor.whiskeringRight D C₁ B).obj (Q ⋙ π₀))
        (S := P) ⋙ (Functor.whiskeringRight D C₁ C₀).obj Q) ⋙
      (Functor.whiskeringRight D C₀ B).obj π₀ = (Functor.const _).obj P :=
    Functor.Fiber.fiberInclusion_comp_eq_const
  have h4 : (Functor.Fiber.fiberInclusion (p := (Functor.whiskeringRight D C₂ B).obj (t ⋙ π₀))
        (S := P) ⋙ (Functor.whiskeringRight D C₂ C₀).obj t) ⋙
      (Functor.whiskeringRight D C₀ B).obj π₀ = (Functor.const _).obj P :=
    Functor.Fiber.fiberInclusion_comp_eq_const
  obtain rfl : K' = Functor.Fiber.inducedFunctor h1 :=
    eq_of_comp_fiberInclusion (hK'.trans (Functor.Fiber.inducedFunctor_comp h1).symm)
  obtain rfl : R' = Functor.Fiber.inducedFunctor h2 :=
    eq_of_comp_fiberInclusion (hR'.trans (Functor.Fiber.inducedFunctor_comp h2).symm)
  obtain rfl : Q' = Functor.Fiber.inducedFunctor h3 :=
    eq_of_comp_fiberInclusion (hQ'.trans (Functor.Fiber.inducedFunctor_comp h3).symm)
  obtain rfl : t' = Functor.Fiber.inducedFunctor h4 :=
    eq_of_comp_fiberInclusion (ht'.trans (Functor.Fiber.inducedFunctor_comp h4).symm)
  have faith : ∀ {a b : V} (m m' : a ⟶ b), K.map m = K.map m' → R.map m = R.map m' → m = m' :=
    fun m m' e₁ e₂ => (full (K.map m') (R.map m') (ε.hom.naturality m')).unique
      ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
  have hεinv : ∀ v, ∃ h, π₀.map (ε.inv.app v) = eqToHom h := fun v => by
    obtain ⟨h, e⟩ := hε v
    exact ⟨h.symm, congrArg Iso.inv (show π₀.mapIso (ε.app v) = eqToIso h from Iso.ext e)⟩
  have hom_ex : ∀ Φ : ((Functor.whiskeringRight D V B).obj (K ⋙ Q ⋙ π₀)).Fiber P,
      ∃ e : (Functor.Fiber.inducedFunctor h1 ⋙ Functor.Fiber.inducedFunctor h3).obj Φ ≅
          (Functor.Fiber.inducedFunctor h2 ⋙ Functor.Fiber.inducedFunctor h4).obj Φ,
        ∀ d, e.hom.1.app d = ε.hom.app (Φ.1.obj d) := fun Φ =>
    section_iso_exists π₀ P
      ((Functor.Fiber.inducedFunctor h1 ⋙ Functor.Fiber.inducedFunctor h3).obj Φ)
      ((Functor.Fiber.inducedFunctor h2 ⋙ Functor.Fiber.inducedFunctor h4).obj Φ)
      (fun d => ε.app (Φ.1.obj d))
      (fun f => ε.hom.naturality (Φ.1.map f)) (fun d => hε (Φ.1.obj d))
  choose e he using hom_ex
  let ε' : Functor.Fiber.inducedFunctor h1 ⋙ Functor.Fiber.inducedFunctor h3 ≅
      Functor.Fiber.inducedFunctor h2 ⋙ Functor.Fiber.inducedFunctor h4 :=
    NatIso.ofComponents e (fun {Φ Φ'} φ => by
      apply Functor.Fiber.hom_ext
      refine NatTrans.ext ?_
      funext d
      change Q.map (K.map (φ.1.app d)) ≫ (e Φ').hom.1.app d =
        (e Φ).hom.1.app d ≫ t.map (R.map (φ.1.app d))
      rw [he, he]
      exact ε.hom.naturality (φ.1.app d))
  refine ⟨ε', fun Φ d => ?_, fun {x y} n g hsq => ?_, fun y c ζ => ?_⟩
  · refine ⟨rfl, rfl, ?_⟩
    change (e Φ).hom.1.app d = 𝟙 _ ≫ ε.hom.app (Φ.1.obj d) ≫ 𝟙 _
    rw [he, Category.id_comp]
    exact (Category.comp_id _).symm
  · have sq : ∀ d, Q.map (n.1.app d) ≫ ε.hom.app (y.1.obj d) =
        ε.hom.app (x.1.obj d) ≫ t.map (g.1.app d) := fun d => by
      have := congrArg (fun φ => φ.1.app d) hsq
      change Q.map (n.1.app d) ≫ (e y).hom.1.app d = (e x).hom.1.app d ≫ t.map (g.1.app d) at this
      rwa [he, he] at this
    choose h hh huniq using fun d => full (n.1.app d) (g.1.app d) (sq d)
    let ψ : x.1 ⟶ y.1 :=
      { app := h
        naturality := fun a b f => faith _ _
          (by
            refine (K.map_comp _ _).trans (Eq.trans ?_ (K.map_comp _ _).symm)
            exact ((congrArg (K.map (x.1.map f) ≫ ·) (hh b).1).trans (n.1.naturality f)).trans
              (congrArg (· ≫ K.map (y.1.map f)) (hh a).1).symm)
          (by
            refine (R.map_comp _ _).trans (Eq.trans ?_ (R.map_comp _ _).symm)
            exact ((congrArg (R.map (x.1.map f) ≫ ·) (hh b).2).trans (g.1.naturality f)).trans
              (congrArg (· ≫ R.map (y.1.map f)) (hh a).2).symm) }
    obtain ⟨m, hm⟩ := section_hom_exists (K ⋙ Q ⋙ π₀) P x y ψ (fun d => by
      obtain ⟨p, hp⟩ := section_app_vertical (Q ⋙ π₀) P n d
      change ∃ p, (Q ⋙ π₀).map (K.map (h d)) = eqToHom p
      rw [(hh d).1]
      exact ⟨p, hp⟩)
    refine ⟨m, ⟨?_, ?_⟩, fun m' hm' => ?_⟩
    · apply Functor.Fiber.hom_ext
      refine NatTrans.ext ?_
      funext d
      change K.map (m.1.app d) = n.1.app d
      rw [hm]
      exact (hh d).1
    · apply Functor.Fiber.hom_ext
      refine NatTrans.ext ?_
      funext d
      change R.map (m.1.app d) = g.1.app d
      rw [hm]
      exact (hh d).2
    · apply Functor.Fiber.hom_ext
      rw [show Functor.Fiber.fiberInclusion.map m = ψ from hm]
      refine NatTrans.ext ?_
      funext d
      exact huniq d (m'.1.app d) ⟨congrArg (fun φ => φ.1.app d) hm'.1,
        congrArg (fun φ => φ.1.app d) hm'.2⟩
  · let ζd : ∀ d, Q.obj (y.1.obj d) ≅ t.obj (c.1.obj d) := fun d =>
      { hom := ζ.hom.1.app d
        inv := ζ.inv.1.app d
        hom_inv_id := congrArg (fun φ => φ.1.app d) ζ.hom_inv_id
        inv_hom_id := congrArg (fun φ => φ.1.app d) ζ.inv_hom_id }
    choose z k l sq hv using fun d => ess (y.1.obj d) (c.1.obj d) (ζd d)
      (section_app_vertical π₀ P ζ.hom d)
    let e₀ : ∀ d, Q.obj (K.obj (z d)) ⟶ t.obj (R.obj (z d)) := fun d => ε.hom.app (z d)
    let zd : ∀ d, Q.obj (y.1.obj d) ⟶ t.obj (c.1.obj d) := fun d => ζ.hom.1.app d
    have sqz : ∀ d, Q.map (k d).hom ≫ e₀ d = zd d ≫ t.map (l d).hom := sq
    have sq' : ∀ d, e₀ d = Q.map (k d).inv ≫ zd d ≫ t.map (l d).hom := fun d => by
      rw [← sqz d, ← Q.map_comp_assoc, (k d).inv_hom_id, Q.map_id, Category.id_comp]
    have znat : ∀ {a b : D} (f : a ⟶ b), Q.map (y.1.map f) ≫ zd b =
        zd a ≫ t.map (c.1.map f) := fun f => ζ.hom.1.naturality f
    have square : ∀ {a b : D} (f : a ⟶ b),
        Q.map ((k a).inv ≫ y.1.map f ≫ (k b).hom) ≫ e₀ b =
          e₀ a ≫ t.map ((l a).inv ≫ c.1.map f ≫ (l b).hom) := fun {a b} f => by
      have h₁ : Q.map ((k a).inv ≫ y.1.map f ≫ (k b).hom) ≫ e₀ b =
          Q.map (k a).inv ≫ zd a ≫ t.map (c.1.map f) ≫ t.map (l b).hom := by
        rw [Q.map_comp, Q.map_comp, Category.assoc, Category.assoc, sqz b,
          reassoc_of% (znat f)]
      have h₂ : e₀ a ≫ t.map ((l a).inv ≫ c.1.map f ≫ (l b).hom) =
          Q.map (k a).inv ≫ zd a ≫ t.map (c.1.map f) ≫ t.map (l b).hom := by
        rw [sq' a, Category.assoc, Category.assoc, ← t.map_comp (l a).hom,
          (l a).hom_inv_id_assoc, t.map_comp]
      exact h₁.trans h₂.symm
    choose m hm huniq using fun (a b : D) (f : a ⟶ b) => full _ _ (square f)
    let Z : D ⥤ V :=
      { obj := z
        map := fun {a b} f => m a b f
        map_id := fun a => faith _ _
          (by rw [(hm a a (𝟙 a)).1, y.1.map_id, Category.id_comp, (k a).inv_hom_id, K.map_id])
          (by rw [(hm a a (𝟙 a)).2, c.1.map_id, Category.id_comp, (l a).inv_hom_id, R.map_id])
        map_comp := fun {a b d} f g => faith _ _
          (by
            rw [K.map_comp, (hm _ _ (f ≫ g)).1, (hm _ _ f).1, (hm _ _ g).1, y.1.map_comp]
            simp only [Category.assoc, Iso.hom_inv_id_assoc])
          (by
            rw [R.map_comp, (hm _ _ (f ≫ g)).2, (hm _ _ f).2, (hm _ _ g).2, c.1.map_comp]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]) }
    have hy : y.1 ⋙ Q ⋙ π₀ = P := y.2
    have hc : c.1 ⋙ t ⋙ π₀ = P := c.2
    have hZ : Z ⋙ K ⋙ Q ⋙ π₀ = P := by
      refine CategoryTheory.Functor.ext
        (fun d => (hv d).choose.symm.trans (Functor.congr_obj hy d)) (fun a b f => ?_)
      obtain ⟨pa, ea⟩ := hv a
      obtain ⟨pb, eb⟩ := hv b
      have eainv : π₀.map (Q.map (k a).inv) = eqToHom pa.symm :=
        congrArg Iso.inv (show π₀.mapIso (Q.mapIso (k a)) = eqToIso pa from Iso.ext ea)
      have ey : π₀.map (Q.map (y.1.map f)) =
          eqToHom (Functor.congr_obj hy a) ≫ P.map f ≫
            eqToHom (Functor.congr_obj hy b).symm := Functor.congr_hom hy f
      change π₀.map (Q.map (K.map (m a b f))) = _
      rw [(hm a b f).1, Q.map_comp, Q.map_comp, π₀.map_comp, π₀.map_comp, eainv, ey]
      simp only [eb, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    let zs : ((Functor.whiskeringRight D V B).obj (K ⋙ Q ⋙ π₀)).Fiber P := ⟨Z, hZ⟩
    obtain ⟨kk, hkk⟩ := section_iso_exists (Q ⋙ π₀) P y
      ((Functor.Fiber.inducedFunctor h1).obj zs) (fun d => k d)
      (fun {a b} f => by
        change y.1.map f ≫ (k b).hom = (k a).hom ≫ K.map (m a b f)
        rw [(hm a b f).1, Iso.hom_inv_id_assoc]) hv
    obtain ⟨ll, hll⟩ := section_iso_exists (t ⋙ π₀) P c
      ((Functor.Fiber.inducedFunctor h2).obj zs) (fun d => l d)
      (fun {a b} f => by
        change c.1.map f ≫ (l b).hom = (l a).hom ≫ R.map (m a b f)
        rw [(hm a b f).2, Iso.hom_inv_id_assoc])
      (fun d => by
        obtain ⟨pk, ek⟩ := hv d
        obtain ⟨pε, eε⟩ := hε (z d)
        obtain ⟨pζ, eζ⟩ := section_app_vertical π₀ P ζ.hom d
        have el : t.map (l d).hom = (ζd d).inv ≫ Q.map (k d).hom ≫ e₀ d := by
          have hsq : Q.map (k d).hom ≫ e₀ d = (ζd d).hom ≫ t.map (l d).hom := sq d
          rw [hsq, (ζd d).inv_hom_id_assoc]
        have eζinv : π₀.map (ζd d).inv = eqToHom pζ.symm :=
          congrArg Iso.inv (show π₀.mapIso (ζd d) = eqToIso pζ from Iso.ext eζ)
        have eε' : π₀.map (e₀ d) = eqToHom pε := eε
        refine ⟨pζ.symm.trans (pk.trans pε), ?_⟩
        change π₀.map (t.map (l d).hom) = _
        rw [el]
        refine (π₀.map_comp _ _).trans ?_
        rw [eζinv]
        refine (congrArg (eqToHom pζ.symm ≫ ·) ((π₀.map_comp _ _).trans ?_)).trans
          (eqToHom_trans _ (pk.trans pε))
        exact (congr (congrArg CategoryStruct.comp ek) eε').trans (eqToHom_trans _ _))
    refine ⟨zs, kk, ll, ?_⟩
    apply Functor.Fiber.hom_ext
    refine NatTrans.ext ?_
    funext d
    change Q.map (kk.hom.1.app d) ≫ (e zs).hom.1.app d =
      ζ.hom.1.app d ≫ t.map (ll.hom.1.app d)
    rw [hkk, hll, he]
    exact sq d

end HodgeAtoms.Stack

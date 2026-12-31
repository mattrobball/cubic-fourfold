module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe w z

namespace HodgeAtoms.Stack

variable {C : Type*} [Category C] {𝒮 : Type*} [Category 𝒮]
  (P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}) (s : Cᵒᵖ ⥤ 𝒮)

/-- The composition isomorphisms of a pseudofunctor restricted along a functor are those of the
pseudofunctor. -/
private theorem restrictAlong_mapComp' {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (fg : a ⟶ c) (h : f ≫ g = fg)
    (h' : (s.map f.as).toLoc ≫ (s.map g.as).toLoc = (s.map fg.as).toLoc) :
    (s.toPseudofunctor.comp P).mapComp' f g fg h =
      P.mapComp' (s.map f.as).toLoc (s.map g.as).toLoc (s.map fg.as).toLoc h' := by
  subst h
  refine Iso.ext ?_
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- The second component of a composite in the Grothendieck construction, written with a chosen
composite of the base arrows. -/
private theorem groth_fiber_of_comp_eq {a b c : 𝒮} {u : P.obj ⟨a⟩} {v : P.obj ⟨b⟩}
    {w : P.obj ⟨c⟩} (f : a ⟶ b) (g : b ⟶ c) (φ : (P.map f.toLoc).toFunctor.obj u ⟶ v)
    (ψ : (P.map g.toLoc).toFunctor.obj v ⟶ w) (h : a ⟶ c) (hh : f ≫ g = h)
    (hh' : f.toLoc ≫ g.toLoc = h.toLoc) (k : (P.map h.toLoc).toFunctor.obj u ⟶ w)
    (e : (show (⟨a, u⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨b, v⟩ from ⟨f, φ⟩) ≫
        (show (⟨b, v⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨c, w⟩ from ⟨g, ψ⟩) =
      (show (⟨a, u⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨c, w⟩ from ⟨h, k⟩)) :
    k = (P.mapComp' f.toLoc g.toLoc h.toLoc hh').hom.toNatTrans.app u ≫
      (P.map g.toLoc).toFunctor.map φ ≫ ψ := by
  subst hh
  have e' := Pseudofunctor.Grothendieck.Hom.congr e
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, eqToHom_refl,
    Category.id_comp] at e'
  rw [show P.mapComp' f.toLoc g.toLoc (f ≫ g).toLoc hh' = P.mapComp f.toLoc g.toLoc from
    P.mapComp'_eq_mapComp _ _]
  exact e'.symm

/-- Morphisms of the Grothendieck construction of a prestack with groupoid fibres, prescribed by
their composites with compatible arrows over a covering sieve, exist. -/
@[blueprint "prestack_grothendieck_exists_hom"]
theorem prestack_grothendieck_exists_hom (J : GrothendieckTopology C)
    [CategoryTheory.Pseudofunctor.IsPrestack (s.toPseudofunctor.comp P) J] (hP : ∀ q : 𝒮, IsGroupoid (P.obj ⟨q⟩))
    {V : C} (R : Sieve V) (hR : R ∈ J V) {a b : Pseudofunctor.Grothendieck P}
    (hb : b.base = s.obj (op V)) (β : a.base ⟶ b.base)
    (c : ∀ ⦃W : C⦄ (π : W ⟶ V), R π → Pseudofunctor.Grothendieck P)
    (hc : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π), (c π h).base = s.obj (op W))
    (m : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π), b ⟶ c π h)
    (n : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π), a ⟶ c π h)
    (hm : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π),
      (m π h).base = eqToHom hb ≫ s.map π.op ≫ eqToHom (hc π h).symm)
    (hn : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π), (n π h).base = β ≫ (m π h).base)
    (comp : ∀ ⦃W W' : C⦄ (π : W ⟶ V) (ρ : W' ⟶ W) (h : R π),
      ∃ r : c π h ⟶ c (ρ ≫ π) (R.downward_closed h ρ),
        r.base = eqToHom (hc π h) ≫ s.map ρ.op ≫ eqToHom (hc (ρ ≫ π) _).symm ∧
          m π h ≫ r = m (ρ ≫ π) (R.downward_closed h ρ) ∧
          n π h ≫ r = n (ρ ≫ π) (R.downward_closed h ρ)) :
    ∃ α : a ⟶ b, α.base = β ∧ ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π), α ≫ m π h = n π h := by
  obtain ⟨bb, y⟩ := b
  change bb = _ at hb
  subst hb
  have hc' : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π), ∃ x : P.obj ⟨s.obj (op W)⟩,
      c π h = ⟨s.obj (op W), x⟩ := by
    intro W π h
    have e := hc π h
    generalize c π h = d at e ⊢
    obtain ⟨db, df⟩ := d
    change db = _ at e
    subst e
    exact ⟨df, rfl⟩
  choose x hx using hc'
  obtain rfl : c = fun W π h => ⟨s.obj (op W), x π h⟩ := by
    funext W π h
    exact hx π h
  replace hm : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π), (m π h).base = s.map π.op := fun W π h => by
    rw [hm π h]
    simp
  have hm' : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π),
      ∃ μ : (P.map (s.map π.op).toLoc).toFunctor.obj y ⟶ x π h, m π h = ⟨s.map π.op, μ⟩ := by
    intro W π h
    have e := hm π h
    generalize m π h = d at e ⊢
    obtain ⟨db, df⟩ := d
    change db = _ at e
    subst e
    exact ⟨df, rfl⟩
  have hn' : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π),
      ∃ ν : (P.map (β ≫ s.map π.op).toLoc).toFunctor.obj a.fiber ⟶ x π h,
        n π h = ⟨β ≫ s.map π.op, ν⟩ := by
    intro W π h
    have e : (n π h).base = β ≫ s.map π.op := by rw [hn π h, hm π h]
    generalize n π h = d at e ⊢
    obtain ⟨db, df⟩ := d
    change db = _ at e
    subst e
    exact ⟨df, rfl⟩
  choose μ hμ using hm'
  choose ν hν using hn'
  have hμiso : ∀ ⦃W : C⦄ (π : W ⟶ V) (h : R π), IsIso (μ π h) := by
    intro W π h
    have := hP (s.obj (op W))
    exact IsGroupoid.all_isIso (C := P.obj ⟨s.obj (op W)⟩) (μ π h)
  let X : (s.toPseudofunctor.comp P).obj ⟨op V⟩ := (P.map β.toLoc).toFunctor.obj a.fiber
  let Y : (s.toPseudofunctor.comp P).obj ⟨op V⟩ := y
  let ψ : ∀ ⦃W : C⦄ (π : W ⟶ V), R π →
      (((s.toPseudofunctor.comp P).map π.op.toLoc).toFunctor.obj X ⟶
        ((s.toPseudofunctor.comp P).map π.op.toLoc).toFunctor.obj Y) := fun W π h =>
    (P.mapComp' β.toLoc (s.map π.op).toLoc (β ≫ s.map π.op).toLoc rfl).inv.toNatTrans.app
      a.fiber ≫ ν π h ≫ @CategoryTheory.inv _ _ _ _ (μ π h) (hμiso π h)
  have hψ : ∀ ⦃W W' : C⦄ (π : W ⟶ V) (ρ : W' ⟶ W) (h : R π),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := s.toPseudofunctor.comp P) (ψ π h) ρ
        (ρ ≫ π) (ρ ≫ π) rfl rfl = ψ (ρ ≫ π) (R.downward_closed h ρ) := by
    intro W W' π ρ h
    have hs : (s.map π.op).toLoc ≫ (s.map ρ.op).toLoc = (s.map (ρ ≫ π).op).toLoc := by
      rw [op_comp, s.map_comp]
      rfl
    obtain ⟨r, hr, hrm, hrn⟩ := comp π ρ h
    replace hr : r.base = s.map ρ.op := by rw [hr]; simp
    obtain ⟨r', rfl⟩ : ∃ r' : (P.map (s.map ρ.op).toLoc).toFunctor.obj (x π h) ⟶
        x (ρ ≫ π) (R.downward_closed h ρ), r = ⟨s.map ρ.op, r'⟩ := by
      obtain ⟨db, df⟩ := r
      change db = _ at hr
      subst hr
      exact ⟨df, rfl⟩
    have hβs : (β ≫ s.map π.op).toLoc ≫ (s.map ρ.op).toLoc =
        (β ≫ s.map (ρ ≫ π).op).toLoc := by
      rw [op_comp, s.map_comp, ← Category.assoc]
      rfl
    have em : μ (ρ ≫ π) (R.downward_closed h ρ) =
        (P.mapComp' (s.map π.op).toLoc (s.map ρ.op).toLoc (s.map (ρ ≫ π).op).toLoc
          hs).hom.toNatTrans.app y ≫ (P.map (s.map ρ.op).toLoc).toFunctor.map (μ π h) ≫ r' := by
      rw [hμ, hμ] at hrm
      exact groth_fiber_of_comp_eq P (s.map π.op) (s.map ρ.op) (μ π h) r' (s.map (ρ ≫ π).op)
        (by rw [op_comp, s.map_comp]) hs _ hrm
    have en : ν (ρ ≫ π) (R.downward_closed h ρ) =
        (P.mapComp' (β ≫ s.map π.op).toLoc (s.map ρ.op).toLoc (β ≫ s.map (ρ ≫ π).op).toLoc
          hβs).hom.toNatTrans.app a.fiber ≫
          (P.map (s.map ρ.op).toLoc).toFunctor.map (ν π h) ≫ r' := by
      rw [hν, hν] at hrn
      exact groth_fiber_of_comp_eq P (β ≫ s.map π.op) (s.map ρ.op) (ν π h) r'
        (β ≫ s.map (ρ ≫ π).op) (by rw [op_comp, s.map_comp, Category.assoc]) hβs _ hrn
    have coh := Pseudofunctor.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app P β.toLoc
      (s.map π.op).toLoc (s.map ρ.op).toLoc (β ≫ s.map π.op).toLoc (s.map (ρ ≫ π).op).toLoc
      (β ≫ s.map (ρ ≫ π).op).toLoc rfl hs rfl a.fiber
    have : IsIso (μ (ρ ≫ π) (R.downward_closed h ρ)) := hμiso _ _
    have : IsIso (μ π h) := hμiso _ _
    rw [Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
      restrictAlong_mapComp' P s π.op.toLoc ρ.op.toLoc (ρ ≫ π).op.toLoc _ hs]
    simp only [ψ]
    set A := Cat.Hom.toNatIso (P.mapComp' (s.map π.op).toLoc (s.map ρ.op).toLoc
      (s.map (ρ ≫ π).op).toLoc hs) with hA
    change A.hom.app X ≫ (P.map (s.map ρ.op).toLoc).toFunctor.map
        ((P.mapComp' β.toLoc (s.map π.op).toLoc (β ≫ s.map π.op).toLoc rfl).inv.toNatTrans.app
          a.fiber ≫ ν π h ≫ CategoryTheory.inv (μ π h)) ≫ A.inv.app Y = _
    have em' : μ (ρ ≫ π) (R.downward_closed h ρ) =
        A.hom.app y ≫ (P.map (s.map ρ.op).toLoc).toFunctor.map (μ π h) ≫ r' := em
    have key : A.hom.app X ≫ (P.map (s.map ρ.op).toLoc).toFunctor.map
        ((P.mapComp' β.toLoc (s.map π.op).toLoc (β ≫ s.map π.op).toLoc rfl).inv.toNatTrans.app
          a.fiber) =
        (P.mapComp' β.toLoc (s.map (ρ ≫ π).op).toLoc (β ≫ s.map (ρ ≫ π).op).toLoc
          rfl).inv.toNatTrans.app a.fiber ≫
          (P.mapComp' (β ≫ s.map π.op).toLoc (s.map ρ.op).toLoc (β ≫ s.map (ρ ≫ π).op).toLoc
            hβs).hom.toNatTrans.app a.fiber := by
      let B := Cat.Hom.toNatIso (P.mapComp' β.toLoc (s.map π.op).toLoc
        (β ≫ s.map π.op).toLoc rfl)
      let D := Cat.Hom.toNatIso (P.mapComp' β.toLoc (s.map (ρ ≫ π).op).toLoc
        (β ≫ s.map (ρ ≫ π).op).toLoc rfl)
      have coh' : D.hom.app a.fiber ≫ A.hom.app X =
          (P.mapComp' (β ≫ s.map π.op).toLoc (s.map ρ.op).toLoc (β ≫ s.map (ρ ≫ π).op).toLoc
            hβs).hom.toNatTrans.app a.fiber ≫
            (P.map (s.map ρ.op).toLoc).toFunctor.map (B.hom.app a.fiber) := by
        refine coh.trans ?_
        first
          | rfl
          | exact congrArg (_ ≫ ·) (Category.comp_id _)
      apply (cancel_epi (D.hom.app a.fiber)).1
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ (P.map (s.map ρ.op).toLoc).toFunctor.map (B.inv.app a.fiber))
        coh').trans ?_
      refine (Category.assoc _ _ _).trans ?_
      rw [← Functor.map_comp, B.hom_inv_id_app]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact (D.hom_inv_id_app_assoc a.fiber _).symm
    have := hμiso (ρ ≫ π) (R.downward_closed h ρ)
    have := hμiso π h
    have main : (A.hom.app X ≫ (P.map (s.map ρ.op).toLoc).toFunctor.map
        ((P.mapComp' β.toLoc (s.map π.op).toLoc (β ≫ s.map π.op).toLoc rfl).inv.toNatTrans.app
          a.fiber ≫ ν π h ≫ CategoryTheory.inv (μ π h)) ≫ A.inv.app Y) ≫
          μ (ρ ≫ π) (R.downward_closed h ρ) =
        (P.mapComp' β.toLoc (s.map (ρ ≫ π).op).toLoc (β ≫ s.map (ρ ≫ π).op).toLoc
          rfl).inv.toNatTrans.app a.fiber ≫ ν (ρ ≫ π) (R.downward_closed h ρ) := by
      have cancel : (P.map (s.map ρ.op).toLoc).toFunctor.map (CategoryTheory.inv (μ π h)) ≫
          (P.map (s.map ρ.op).toLoc).toFunctor.map (μ π h) ≫ r' = r' := by
        rw [← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
          Category.id_comp]
      refine (congrArg (_ ≫ ·) em').trans ?_
      refine Eq.trans ?_ (congrArg (_ ≫ ·) en).symm
      simp only [Category.assoc]
      erw [A.inv_hom_id_app_assoc]
      simp only [Functor.map_comp, Category.assoc]
      erw [cancel]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) key).trans (Category.assoc _ _ _))
    refine (cancel_mono (μ (ρ ≫ π) (R.downward_closed h ρ))).1 (main.trans ?_)
    refine Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (IsIso.inv_hom_id (μ (ρ ≫ π) (R.downward_closed h ρ)))).trans
      (Category.comp_id _)
  obtain ⟨φ, hφ⟩ := exists_hom_of_prestack J (s.toPseudofunctor.comp P) X Y R hR ψ
    (fun _ _ π ρ h => hψ π ρ h)
  refine ⟨⟨β, φ⟩, rfl, fun W π h => ?_⟩
  rw [hμ, hν]
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
  have e : (P.map (s.map π.op).toLoc).toFunctor.map φ = ψ π h := hφ π h
  rw [e]
  have := hμiso π h
  have hc : CategoryTheory.inv (μ π h) ≫ μ π h = 𝟙 _ := IsIso.inv_hom_id _
  change (P.mapComp β.toLoc (s.map π.op).toLoc).hom.toNatTrans.app a.fiber ≫
    ((P.mapComp' β.toLoc (s.map π.op).toLoc (β ≫ s.map π.op).toLoc rfl).inv.toNatTrans.app
      a.fiber ≫ ν π h ≫ CategoryTheory.inv (μ π h)) ≫ μ π h = ν π h
  rw [Category.assoc, Category.assoc, hc, Category.comp_id,
    show P.mapComp' β.toLoc (s.map π.op).toLoc (β ≫ s.map π.op).toLoc rfl =
      P.mapComp β.toLoc (s.map π.op).toLoc from P.mapComp'_eq_mapComp _ _]
  exact Iso.hom_inv_id_assoc
    ((Cat.Hom.toNatIso (P.mapComp β.toLoc (s.map π.op).toLoc)).app a.fiber) _

end HodgeAtoms.Stack

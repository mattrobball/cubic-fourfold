module

public import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit_exists.common_stage_ops
import HodgeAtoms.Nodes.«def».stack_layer.filtered_bicolimit_of_stacks.objectwise_common_stage_bicolimit.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.AlgebraicGeometry.Quot.ComplexesStackLifts

/-!
# Agreement of common-stage representatives

Facts about the agreement relation `ObjectwiseBicolimitHomRep.Agree` (two representatives agree
after passing to a common later stage) used to build the objectwise filtered bicolimit category
of a filtered diagram of stacks in groupoids: it is an equivalence relation, a representative
agrees with each of its later-stage transports, composition at a common stage respects it and is
associative and unital up to it, the comparison representatives are mutually inverse and
coherent, restriction along a map of the site respects it, and every representative has an
inverse up to it.
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms.ObjectwiseBicolimitHomRep

variable {C : Type u} [Category.{v} C] {I : Type z} [Category.{w} I]
variable {J : GrothendieckTopology C}
variable {D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn (C := C) J}

/-- Agreement is reflexive. -/
theorem agree_refl {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) : r.Agree r :=
  (agree_iff r r).2 ⟨r.k, 𝟙 r.k, 𝟙 r.k, rfl, rfl, HEq.rfl⟩

/-- Agreement is symmetric. -/
theorem agree_symm {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {r s : ObjectwiseBicolimitHomRep J D U i j x y} (h : r.Agree s) : s.Agree r := by
  obtain ⟨m, p, q, h₁, h₂, h₃⟩ := (agree_iff r s).1 h
  exact (agree_iff s r).2 ⟨m, q, p, h₁.symm, h₂.symm, h₃.symm⟩

/-- Conjugating a morphism by a commuting square whose second pair cancels leaves it
unchanged, up to the outer arrows. -/
private theorem pastId_conj_aux {E : Type*} [Category E] {a b c d e f : E}
    (e1 : a ⟶ b) (η : b ⟶ c) (m : c ⟶ d) (θ : d ⟶ e) (e2 : e ⟶ f)
    (φ : b ⟶ e) (η' : e ⟶ d) (hnat : η ≫ m = φ ≫ η') (hcancel : η' ≫ θ = 𝟙 e) :
    e1 ≫ η ≫ m ≫ θ ≫ e2 = e1 ≫ φ ≫ e2 := by
  rw [← Category.assoc η m (θ ≫ e2), hnat, Category.assoc φ η' (θ ≫ e2),
    ← Category.assoc η' θ e2, hcancel, Category.id_comp]

/-- Transporting a morphism along an identity arrow of the index category changes it only
by equality transports at the two ends, hence not at all heterogeneously. -/
private theorem past_id_heq {U : C} {i j k : I} (f : i ⟶ k) (g : j ⟶ k)
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (φ : ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) :
    HEq (past f g (𝟙 k) φ) φ := by
  have hpast : past f g (𝟙 k) φ =
      ((D.mapComp ⟨f⟩ ⟨𝟙 k⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
      ((D.map ⟨𝟙 k⟩).hom.app ⟨op U⟩).toFunctor.map φ ≫
      ((D.mapComp ⟨g⟩ ⟨𝟙 k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y := by
    rw [past_def]
    change _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = _
    erw [Category.id_comp, Category.id_comp]
    rfl
  have hgen : ∀ {a b : LocallyDiscrete I} {f' g' : a ⟶ b} (η : f' ⟶ g'),
      D.map₂ η = eqToHom (congrArg D.map (LocallyDiscrete.eq_of_hom η)) := by
    intro a b f' g' η
    have h := LocallyDiscrete.eq_of_hom η
    subst h
    rw [Subsingleton.elim η (𝟙 f')]
    rw [CategoryTheory.PrelaxFunctor.map₂_id]
    exact (eqToHom_refl _ _).symm
  have hhom : ((D.mapComp ⟨f⟩ ⟨𝟙 k⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x =
      eqToHom (congrArg (fun e : i ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj x)
        (Category.comp_id f)) ≫
      ((D.mapId ⟨k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) := by
    have hv : ∀ {F G H : (D.obj ⟨i⟩) ⟶ (D.obj ⟨k⟩)} (α : F ⟶ G) (β : G ⟶ H),
        ((α ≫ β).hom.as.app ⟨op U⟩).toNatTrans.app x =
          ((α.hom.as.app ⟨op U⟩).toNatTrans.app x) ≫
            ((β.hom.as.app ⟨op U⟩).toNatTrans.app x) :=
      fun α β => rfl
    have hmap2 : ((D.map₂ (ρ_ (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).hom).hom.as.app
        ⟨op U⟩).toNatTrans.app x =
        eqToHom (congrArg (fun e : i ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj x)
          (Category.comp_id f)) := by
      have hm := hgen (ρ_ (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).hom
      have hc := congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) hm
      have heq : ∀ (F G : (D.obj ⟨i⟩) ⟶ (D.obj ⟨k⟩)) (h : F = G),
          ((eqToHom h).hom.as.app ⟨op U⟩).toNatTrans.app x =
            eqToHom (congrArg (fun F' => ((F'.hom.app ⟨op U⟩).toFunctor.obj x)) h) := by
        intro F G h; subst h; rfl
      rw [heq] at hc
      exact hc
    have h := congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x)
      (D.mapComp_id_right_hom ⟨f⟩)
    rw [hv, hv, hmap2] at h
    have hρ : (((ρ_ (D.map ⟨f⟩)).inv).hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ := rfl
    have hw : (((D.map ⟨f⟩) ◁ (D.mapId ⟨k⟩).inv).hom.as.app ⟨op U⟩).toNatTrans.app x =
        ((D.mapId ⟨k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
          (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) := rfl
    rw [hρ, hw] at h
    erw [Category.id_comp] at h
    exact h
  have hinv : ((D.mapComp ⟨g⟩ ⟨𝟙 k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y =
      ((D.mapId ⟨k⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) ≫
      eqToHom (congrArg (fun e : j ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y)
        (Category.comp_id g)).symm := by
    have hv : ∀ {F G H : (D.obj ⟨j⟩) ⟶ (D.obj ⟨k⟩)} (α : F ⟶ G) (β : G ⟶ H),
        ((α ≫ β).hom.as.app ⟨op U⟩).toNatTrans.app y =
          ((α.hom.as.app ⟨op U⟩).toNatTrans.app y) ≫
            ((β.hom.as.app ⟨op U⟩).toNatTrans.app y) :=
      fun α β => rfl
    have hmap2 : ((D.map₂ (ρ_ (⟨g⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).inv).hom.as.app
        ⟨op U⟩).toNatTrans.app y =
        eqToHom (congrArg (fun e : j ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y)
          (Category.comp_id g)).symm := by
      have hm := hgen (ρ_ (⟨g⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).inv
      have hc := congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y) hm
      have heq : ∀ (F G : (D.obj ⟨j⟩) ⟶ (D.obj ⟨k⟩)) (h : F = G),
          ((eqToHom h).hom.as.app ⟨op U⟩).toNatTrans.app y =
            eqToHom (congrArg (fun F' => ((F'.hom.app ⟨op U⟩).toFunctor.obj y)) h) := by
        intro F G h; subst h; rfl
      rw [heq] at hc
      exact hc
    have h := congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y)
      (D.mapComp_id_right_inv ⟨g⟩)
    rw [hv, hv, hmap2] at h
    have hρ : (((ρ_ (D.map ⟨g⟩)).hom).hom.as.app ⟨op U⟩).toNatTrans.app y = 𝟙 _ := rfl
    have hw : (((D.map ⟨g⟩) ◁ (D.mapId ⟨k⟩).hom).hom.as.app ⟨op U⟩).toNatTrans.app y =
        ((D.mapId ⟨k⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
          (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) := rfl
    rw [hρ, hw] at h
    erw [Category.id_comp] at h
    exact h
  have hnat : ((D.mapId ⟨k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫
      ((D.map ⟨𝟙 k⟩).hom.app ⟨op U⟩).toFunctor.map φ =
    φ ≫ ((D.mapId ⟨k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) :=
    (((D.mapId ⟨k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.naturality φ).symm
  have hcancel : ((D.mapId ⟨k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) ≫
      ((D.mapId ⟨k⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app
      (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y)) (D.mapId ⟨k⟩).inv_hom_id
  have hpast_eq : past f g (𝟙 k) φ =
      eqToHom (congrArg (fun e : i ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj x)
        (Category.comp_id f)) ≫ φ ≫
      eqToHom (congrArg (fun e : j ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y)
        (Category.comp_id g)).symm := by
    rw [hpast, hhom, hinv]
    exact (Category.assoc _ _ _).trans (pastId_conj_aux _ _ _ _ _ φ _ hnat hcancel)
  rw [hpast_eq]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Splitting a conjugated composite into two conjugates when the middle pair cancels. -/
private theorem pastComp_aux {E : Type*} [Category E] {o1 o2 o3 o4 o5 o6 : E}
    (a : o1 ⟶ o2) (P : o2 ⟶ o3) (u : o3 ⟶ o4) (v : o4 ⟶ o3) (Q : o3 ⟶ o5) (c : o5 ⟶ o6)
    {PQ : o2 ⟶ o5} (hPQ : PQ = P ≫ Q) (huv : u ≫ v = 𝟙 o3) :
    a ≫ PQ ≫ c = (a ≫ P ≫ u) ≫ (v ≫ Q ≫ c) := by
  subst hPQ
  simp only [Category.assoc, reassoc_of% huv, Category.id_comp]

/-- Transport along `p` respects composition of morphisms. -/
private theorem past_comp {U : C} {i j l k m : I} (f : i ⟶ k) (g : j ⟶ k) (h : l ⟶ k)
    (p : k ⟶ m) {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (φ : ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y)
    (ψ : ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y ⟶
      ((D.map ⟨h⟩).hom.app ⟨op U⟩).toFunctor.obj z) :
    past f h p (φ ≫ ψ) = past f g p φ ≫ past g h p ψ := by
  have huv : ((D.mapComp ⟨g⟩ ⟨p⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y ≫
      ((D.mapComp ⟨g⟩ ⟨p⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y) (D.mapComp ⟨g⟩ ⟨p⟩).inv_hom_id
  rw [HodgeAtoms.commonStage_past_eq U, HodgeAtoms.commonStage_past_eq U,
    HodgeAtoms.commonStage_past_eq U]
  exact pastComp_aux _ _ _ _ _ _ (Functor.map_comp _ _ _) huv

/-- The associativity square of transports, in any category. -/
private theorem pastPast_aux {E : Type*} [Category E]
    {X0 X1 X2 X0' X1' Y0 Y1 Y2 Y0' Y1' : E}
    {a1 : X0 ⟶ X1} {b1 : X1 ⟶ X2} {e : X0 ⟶ X0'} {c1 : X0' ⟶ X1'} {n : X1' ⟶ X2}
    {DDφ : X2 ⟶ Y2} {Dφ : X1' ⟶ Y1'} {m : Y1' ⟶ Y2}
    {b3 : Y2 ⟶ Y1} {a3 : Y1 ⟶ Y0} {n' : Y2 ⟶ Y1'} {c3 : Y1' ⟶ Y0'} {e' : Y0' ⟶ Y0}
    {M : X1 ⟶ Y1}
    (hx : a1 ≫ b1 = e ≫ c1 ≫ n ≫ 𝟙 X2) (hnat : n ≫ DDφ = Dφ ≫ m)
    (hy : b3 ≫ a3 = 𝟙 Y2 ≫ n' ≫ c3 ≫ e') (hmn : m ≫ n' = 𝟙 Y1')
    (hM : M = b1 ≫ DDφ ≫ b3) :
    a1 ≫ M ≫ a3 = e ≫ (c1 ≫ Dφ ≫ c3) ≫ e' := by
  subst hM
  calc a1 ≫ (b1 ≫ DDφ ≫ b3) ≫ a3 = (a1 ≫ b1) ≫ DDφ ≫ (b3 ≫ a3) := by
        simp only [Category.assoc]
    _ = e ≫ c1 ≫ (n ≫ DDφ) ≫ n' ≫ c3 ≫ e' := by
        rw [hx, hy]; simp only [Category.assoc, Category.id_comp, Category.comp_id]
    _ = e ≫ (c1 ≫ Dφ ≫ c3) ≫ e' := by
        rw [hnat]; simp only [Category.assoc, reassoc_of% hmn, Category.id_comp]

/-- Transporting along `p` and then along `q` is transporting along `p ≫ q`, up to the
equality transports of the arrows. -/
private theorem past_past_heq {U : C} {i j k m n : I} (f : i ⟶ k) (g : j ⟶ k) (p : k ⟶ m)
    (q : m ⟶ n) {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (φ : ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) :
    HEq (past (f ≫ p) (g ≫ p) q (past f g p φ)) (past f g (p ≫ q) φ) := by
  have hgen : ∀ {a b : LocallyDiscrete I} {f' g' : a ⟶ b} (η : f' ⟶ g'),
      D.map₂ η = eqToHom (congrArg D.map (LocallyDiscrete.eq_of_hom η)) := by
    intro a b f' g' η
    have h := LocallyDiscrete.eq_of_hom η
    subst h
    rw [Subsingleton.elim η (𝟙 f')]
    rw [CategoryTheory.PrelaxFunctor.map₂_id]
    exact (eqToHom_refl _ _).symm
  have heqc : ∀ {a : I} {b : LocallyDiscrete I} (F G : (D.obj ⟨a⟩) ⟶ (D.obj b)) (h : F = G)
      (w : (D.obj ⟨a⟩).val.obj ⟨op U⟩),
      ((eqToHom h).hom.as.app ⟨op U⟩).toNatTrans.app w =
        eqToHom (congrArg (fun F' => ((F'.hom.app ⟨op U⟩).toFunctor.obj w)) h) := by
    intro a b F G h w; subst h; rfl
  have hx : ((D.mapComp ⟨f ≫ p⟩ ⟨q⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
      ((D.map ⟨q⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapComp ⟨f⟩ ⟨p⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) =
      ((D.map₂ (α_ (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨k⟩) (⟨p⟩ : (⟨k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)
        (⟨q⟩ : (⟨m⟩ : LocallyDiscrete I) ⟶ ⟨n⟩)).hom).hom.as.app
          ⟨op U⟩).toNatTrans.app x ≫
        ((D.mapComp ⟨f⟩ ⟨p ≫ q⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
        ((D.mapComp ⟨p⟩ ⟨q⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
          (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫ 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x)
      (D.mapComp_assoc_left_hom ⟨f⟩ ⟨p⟩ ⟨q⟩)
  have hy : ((D.map ⟨q⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapComp ⟨g⟩ ⟨p⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y) ≫
      ((D.mapComp ⟨g ≫ p⟩ ⟨q⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y =
      𝟙 _ ≫ ((D.mapComp ⟨p⟩ ⟨q⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
          (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) ≫
        ((D.mapComp ⟨g⟩ ⟨p ≫ q⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y ≫
        ((D.map₂ (α_ (⟨g⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨k⟩) (⟨p⟩ : (⟨k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)
        (⟨q⟩ : (⟨m⟩ : LocallyDiscrete I) ⟶ ⟨n⟩)).inv).hom.as.app
          ⟨op U⟩).toNatTrans.app y :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y)
      (D.mapComp_assoc_left_inv ⟨g⟩ ⟨p⟩ ⟨q⟩)
  have hnat : ((D.mapComp ⟨p⟩ ⟨q⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫
      ((D.map ⟨q⟩).hom.app ⟨op U⟩).toFunctor.map (((D.map ⟨p⟩).hom.app ⟨op U⟩).toFunctor.map φ) =
      ((D.map ⟨p ≫ q⟩).hom.app ⟨op U⟩).toFunctor.map φ ≫
        ((D.mapComp ⟨p⟩ ⟨q⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
          (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) :=
    (((D.mapComp ⟨p⟩ ⟨q⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.naturality φ).symm
  have hmn : ((D.mapComp ⟨p⟩ ⟨q⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) ≫
      ((D.mapComp ⟨p⟩ ⟨q⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app
      (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y)) (D.mapComp ⟨p⟩ ⟨q⟩).hom_inv_id
  have hM : ((D.map ⟨q⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapComp ⟨f⟩ ⟨p⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
          ((D.map ⟨p⟩).hom.app ⟨op U⟩).toFunctor.map φ ≫
          ((D.mapComp ⟨g⟩ ⟨p⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y) =
      ((D.map ⟨q⟩).hom.app ⟨op U⟩).toFunctor.map
          (((D.mapComp ⟨f⟩ ⟨p⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) ≫
        ((D.map ⟨q⟩).hom.app ⟨op U⟩).toFunctor.map
          (((D.map ⟨p⟩).hom.app ⟨op U⟩).toFunctor.map φ) ≫
        ((D.map ⟨q⟩).hom.app ⟨op U⟩).toFunctor.map
          (((D.mapComp ⟨g⟩ ⟨p⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y) :=
    (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))
  have hE := congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x)
    (hgen (α_ (⟨f⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨k⟩) (⟨p⟩ : (⟨k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)
        (⟨q⟩ : (⟨m⟩ : LocallyDiscrete I) ⟶ ⟨n⟩)).hom)
  have hE' := congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y)
    (hgen (α_ (⟨g⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨k⟩) (⟨p⟩ : (⟨k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)
        (⟨q⟩ : (⟨m⟩ : LocallyDiscrete I) ⟶ ⟨n⟩)).inv)
  simp only [heqc] at hE hE'
  rw [HodgeAtoms.commonStage_past_eq U (f ≫ p) (g ≫ p) q,
    HodgeAtoms.commonStage_past_eq U f g p φ, HodgeAtoms.commonStage_past_eq U f g (p ≫ q) φ]
  refine HEq.trans (heq_of_eq (pastPast_aux hx hnat hy hmn hM)) ?_
  rw [hE, hE']
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Transport along `u` respects equal arrows and heterogeneously equal morphisms. -/
private theorem past_congr_heq {U : C} {i j m n : I} {f₁ f₂ : i ⟶ m} {g₁ g₂ : j ⟶ m}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {φ₁ : ((D.map ⟨f₁⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨g₁⟩).hom.app ⟨op U⟩).toFunctor.obj y}
    {φ₂ : ((D.map ⟨f₂⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨g₂⟩).hom.app ⟨op U⟩).toFunctor.obj y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hφ : HEq φ₁ φ₂) (u : m ⟶ n) :
    HEq (past f₁ g₁ u φ₁) (past f₂ g₂ u φ₂) := by
  subst hf
  subst hg
  obtain rfl := eq_of_heq hφ
  rfl

/-- Transport along equal arrows gives heterogeneously equal morphisms. -/
private theorem past_arrow_heq {U : C} {i j k n : I} (f : i ⟶ k) (g : j ⟶ k) {p₁ p₂ : k ⟶ n}
    (hp : p₁ = p₂) {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (φ : ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y) :
    HEq (past f g p₁ φ) (past f g p₂ φ) := by
  subst hp
  rfl

/-- Every representative agrees with its transport to any later stage. -/
theorem agree_pastRep {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) {m : I} (p : r.k ⟶ m) :
    r.Agree (r.pastRep p) := by
  rw [pastRep_eq]
  refine (agree_iff r ⟨m, r.fi ≫ p, r.fj ≫ p, past r.fi r.fj p r.mor⟩).2
    ⟨m, p, 𝟙 m, ?_, ?_, ?_⟩
  · show r.fi ≫ p = (r.fi ≫ p) ≫ 𝟙 m
    exact (Category.comp_id _).symm
  · show r.fj ≫ p = (r.fj ≫ p) ≫ 𝟙 m
    exact (Category.comp_id _).symm
  · show HEq (past r.fi r.fj p r.mor)
      (past (r.fi ≫ p) (r.fj ≫ p) (𝟙 m) (past r.fi r.fj p r.mor))
    exact (past_id_heq (r.fi ≫ p) (r.fj ≫ p) (past r.fi r.fj p r.mor)).symm

/-- Conjugating by two inverse pairs and a commuting middle square rewrites one composite
of conjugates as another. -/
private theorem pastRestrict_aux {E₀ E₃ : Type*} [Category E₀] [Category E₃]
    (G₁ G₂ : E₀ ⥤ E₃) {x y : E₀} {φ : x ⟶ y}
    {a b e a₂ b₂ e₂ : E₃}
    {s₁ : a ⟶ b} {t₁ : b ⟶ G₁.obj x} {u₁ : G₁.obj x ⟶ G₂.obj x} {u₁i : G₂.obj x ⟶ G₁.obj x}
    {v₁ : a ⟶ e} {w₁ : e ⟶ G₂.obj x}
    {s₂ : b₂ ⟶ a₂} {t₂ : G₁.obj y ⟶ b₂} {u₂ : G₁.obj y ⟶ G₂.obj y}
    {u₂i : G₂.obj y ⟶ G₁.obj y}
    {w₂ : G₂.obj y ⟶ e₂} {v₂i : e₂ ⟶ a₂}
    (h₁ : s₁ ≫ t₁ ≫ u₁ = v₁ ≫ w₁)
    (h₂ : u₂ ≫ w₂ ≫ v₂i = t₂ ≫ s₂)
    (hmid : G₁.map φ ≫ u₂ = u₁ ≫ G₂.map φ)
    (hu₁ : u₁i ≫ u₁ = 𝟙 (G₂.obj x)) (hu₁inv : u₁ ≫ u₁i = 𝟙 (G₁.obj x))
    (hu₂ : u₂i ≫ u₂ = 𝟙 (G₂.obj y)) (hu₂inv : u₂ ≫ u₂i = 𝟙 (G₁.obj y)) :
    s₁ ≫ t₁ ≫ G₁.map φ ≫ t₂ ≫ s₂ = v₁ ≫ w₁ ≫ G₂.map φ ≫ w₂ ≫ v₂i := by
  have hm : u₁i ≫ G₁.map φ ≫ u₂ = G₂.map φ := by
    calc u₁i ≫ G₁.map φ ≫ u₂ = u₁i ≫ (u₁ ≫ G₂.map φ) := by rw [hmid]
      _ = (u₁i ≫ u₁) ≫ G₂.map φ := by rw [Category.assoc]
      _ = G₂.map φ := by rw [hu₁, Category.id_comp]
  have hr : u₂i ≫ t₂ ≫ s₂ = w₂ ≫ v₂i := by
    calc u₂i ≫ t₂ ≫ s₂ = u₂i ≫ (u₂ ≫ w₂ ≫ v₂i) := by rw [h₂]
      _ = (u₂i ≫ u₂) ≫ w₂ ≫ v₂i := by simp only [Category.assoc]
      _ = w₂ ≫ v₂i := by rw [hu₂, Category.id_comp]
  calc s₁ ≫ t₁ ≫ G₁.map φ ≫ t₂ ≫ s₂
      = (s₁ ≫ t₁ ≫ u₁) ≫ (u₁i ≫ G₁.map φ ≫ u₂) ≫ (u₂i ≫ t₂ ≫ s₂) := by
        simp only [Category.assoc]
        rw [reassoc_of% hu₁inv, reassoc_of% hu₂inv]
    _ = (s₁ ≫ t₁ ≫ u₁) ≫ G₂.map φ ≫ (w₂ ≫ v₂i) := by rw [hm, hr]
    _ = v₁ ≫ w₁ ≫ G₂.map φ ≫ w₂ ≫ v₂i := by
        simp only [Category.assoc]
        rw [reassoc_of% h₁]

/-- The naturality square of the composition comparison for the first arrow of a
representative, at the restricted object. -/
private theorem pastRestrict_fi_hom {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) {m : I} (p : r.k ⟶ m) :
      ((D.mapComp (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
          (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.hom.as.app ⟨op V⟩).toNatTrans.app
          (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj x) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op V⟩).toFunctor.map
          (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
            ⟨f.op⟩).hom.toNatTrans.app x) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj x) =
      ((D.map (⟨r.fi ≫ p⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).hom.toNatTrans.app x ≫
        (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
          (((D.mapComp (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
            (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.hom.as.app
            ⟨op U⟩).toNatTrans.app x)) := by
    have h := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom
      (D.mapComp (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
        (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.hom ⟨f.op⟩ x
    simp only [Bicategory.InducedBicategory.bicategory_comp_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom] at h
    erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
    exact h
/-- Naturality of the second diagram arrow of a representative at its morphism. -/
private theorem pastRestrict_p_nat {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) {m : I} (p : r.k ⟶ m) :
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op V⟩).toFunctor.map
          ((((D.obj ⟨r.k⟩).val.map ⟨f.op⟩).toFunctor.map r.mor)) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj y) =
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj x) ≫
        (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
          (((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app
            ⟨op U⟩).toFunctor.map r.mor)) := by
    have h := Pseudofunctor.StrongTrans.naturalityObjIso_hom_naturality
      (D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom ⟨f.op⟩ r.mor
    simpa only [Pseudofunctor.StrongTrans.naturalityObjIso_hom] using h
/-- The naturality square of the composition comparison for the second arrow of a
representative, inverted and conjugated to the form needed for restriction. -/
private theorem pastRestrict_fj_inv {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) {m : I} (p : r.k ⟶ m) :
    ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj y) ≫
        (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
          (((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
            (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
            ⟨op U⟩).toNatTrans.app y)) ≫
        ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).inv.toNatTrans.app y =
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op V⟩).toFunctor.map
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
            ⟨f.op⟩).inv.toNatTrans.app y) ≫
        ((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
          (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
          ⟨op V⟩).toNatTrans.app
          (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) := by
  have hE2mod :
      ((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
          (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app ⟨op V⟩).toNatTrans.app
          (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) ≫
        ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app y =
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op V⟩).toFunctor.map
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
            ⟨f.op⟩).hom.toNatTrans.app y) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj y) ≫
        (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
          (((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
            (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
            ⟨op U⟩).toNatTrans.app y)) := by
    have h := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom
      (D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
        (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom ⟨f.op⟩ y
    simp only [Bicategory.InducedBicategory.bicategory_comp_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom] at h
    erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
    rw [← Category.assoc]
    exact h
  have hτcfj :
      ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).hom.toNatTrans.app y ≫
        ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).inv.toNatTrans.app y = 𝟙 _ := by
    have h := ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturalityObjIso
      ⟨f.op⟩ y).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have hγ :
      ((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
          (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app ⟨op V⟩).toNatTrans.app
          (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) =
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op V⟩).toFunctor.map
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
            ⟨f.op⟩).hom.toNatTrans.app y) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj y) ≫
        (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
          (((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
            (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
            ⟨op U⟩).toNatTrans.app y)) ≫
        ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).inv.toNatTrans.app y := by
    have step1 :
        ((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
            (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
            ⟨op V⟩).toNatTrans.app
            (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) =
          (((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
              (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
              ⟨op V⟩).toNatTrans.app
            (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) ≫
          ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
            ⟨f.op⟩).hom.toNatTrans.app y) ≫
          ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
            ⟨f.op⟩).inv.toNatTrans.app y := by
      rw [Category.assoc, hτcfj]
      erw [Category.comp_id]
    rw [step1, hE2mod]
    erw [Category.assoc, Category.assoc]
    rfl
  have hτfj :
      ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
        ⟨f.op⟩).inv.toNatTrans.app y ≫
        ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app y = 𝟙 _ := by
    have h := ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturalityObjIso
      ⟨f.op⟩ y).inv_hom_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have hE2 :
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj y) ≫
        (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
          (((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
            (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
            ⟨op U⟩).toNatTrans.app y)) ≫
        ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).inv.toNatTrans.app y =
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op V⟩).toFunctor.map
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
            ⟨f.op⟩).inv.toNatTrans.app y) ≫
        ((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
          (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
          ⟨op V⟩).toNatTrans.app
          (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) := by
    calc ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
            ⟨f.op⟩).hom.toNatTrans.app
            (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
              ⟨op U⟩).toFunctor.obj y) ≫
          (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
            (((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
              (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
              ⟨op U⟩).toNatTrans.app y)) ≫
          ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
            ⟨f.op⟩).inv.toNatTrans.app y
        = ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app
              ⟨op V⟩).toFunctor.map
            (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
                ⟨f.op⟩).inv.toNatTrans.app y ≫
              ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
                ⟨f.op⟩).hom.toNatTrans.app y) ≫
          ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
            ⟨f.op⟩).hom.toNatTrans.app
            (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
              ⟨op U⟩).toFunctor.obj y) ≫
          (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
            (((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
              (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
              ⟨op U⟩).toNatTrans.app y)) ≫
          ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
            ⟨f.op⟩).inv.toNatTrans.app y := by
          rw [hτfj, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app
              ⟨op V⟩).toFunctor.map
            (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
              ⟨f.op⟩).inv.toNatTrans.app y) ≫
          ((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
            (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
            ⟨op V⟩).toNatTrans.app
            (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) := by
          rw [hγ]
          simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp]
  exact hE2

/-- Passing a restricted morphism to a later stage is the restriction of the morphism
passed to that stage. -/
private theorem past_restrictMor_eq {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) {m : I} (p : r.k ⟶ m) :
    past r.fi r.fj p (r.restrictMor f) =
      (⟨m, r.fi ≫ p, r.fj ≫ p, past r.fi r.fj p r.mor⟩ :
        ObjectwiseBicolimitHomRep J D U i j x y).restrictMor f := by
  have hE1 := pastRestrict_fi_hom f r p
  have hE3 := pastRestrict_p_nat f r p
  have hE2 := pastRestrict_fj_inv f r p
  have hu1 :
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).inv.toNatTrans.app
          (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj x) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj x) = 𝟙 _ := by
    have h := ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturalityObjIso
      ⟨f.op⟩
      (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
        ⟨op U⟩).toFunctor.obj x)).inv_hom_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have hu1inv :
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj x) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).inv.toNatTrans.app
          (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj x) = 𝟙 _ := by
    have h := ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturalityObjIso
      ⟨f.op⟩
      (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
        ⟨op U⟩).toFunctor.obj x)).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have hu2 :
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).inv.toNatTrans.app
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj y) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj y) = 𝟙 _ := by
    have h := ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturalityObjIso
      ⟨f.op⟩
      (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
        ⟨op U⟩).toFunctor.obj y)).inv_hom_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have hu2inv :
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).hom.toNatTrans.app
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj y) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).inv.toNatTrans.app
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
            ⟨op U⟩).toFunctor.obj y) = 𝟙 _ := by
    have h := ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturalityObjIso
      ⟨f.op⟩
      (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.app
        ⟨op U⟩).toFunctor.obj y)).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have hL : past r.fi r.fj p (r.restrictMor f) =
      ((D.mapComp (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
          (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.hom.as.app
          ⟨op V⟩).toNatTrans.app
          (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj x) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app
          ⟨op V⟩).toFunctor.map
          (((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
            ⟨f.op⟩).hom.toNatTrans.app x) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app
          ⟨op V⟩).toFunctor.map
          ((((D.obj ⟨r.k⟩).val.map ⟨f.op⟩).toFunctor.map r.mor)) ≫
        ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app
          ⟨op V⟩).toFunctor.map
          (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
            ⟨f.op⟩).inv.toNatTrans.app y) ≫
        ((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
          (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
          ⟨op V⟩).toNatTrans.app
          (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) := by
    simp only [past_def, restrictMor_def, eqToHom_refl, CategoryTheory.Functor.map_comp,
      Category.id_comp, Category.comp_id, Category.assoc]
    erw [eqToHom_refl _ _, eqToHom_refl _ _]
    erw [Category.id_comp, Category.id_comp]
    rfl
  have hR : (⟨m, r.fi ≫ p, r.fj ≫ p, past r.fi r.fj p r.mor⟩ :
        ObjectwiseBicolimitHomRep J D U i j x y).restrictMor f =
      ((D.map (⟨r.fi ≫ p⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
        ⟨f.op⟩).hom.toNatTrans.app x ≫
        (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
          (((D.mapComp (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
            (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.hom.as.app
            ⟨op U⟩).toNatTrans.app x)) ≫
        (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
          (((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app
            ⟨op U⟩).toFunctor.map r.mor)) ≫
        (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor.map
          (((D.mapComp (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)
            (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).inv.hom.as.app
            ⟨op U⟩).toNatTrans.app y)) ≫
        ((D.map (⟨r.fj ≫ p⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturality
          ⟨f.op⟩).inv.toNatTrans.app y := by
    simp only [restrictMor_def, past_def, eqToHom_refl, CategoryTheory.Functor.map_comp,
      Category.id_comp, Category.comp_id, Category.assoc]
    erw [eqToHom_refl _ _, eqToHom_refl _ _]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.id_comp]
    rfl
  rw [hL, hR]
  exact pastRestrict_aux
    (((D.obj ⟨r.k⟩).val.map ⟨f.op⟩).toFunctor ⋙
      ((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op V⟩).toFunctor)
    (((D.map (⟨p⟩ : (⟨r.k⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app
      ⟨op U⟩).toFunctor ⋙
      (((D.obj ⟨m⟩).val.map ⟨f.op⟩).toFunctor))
    hE1 hE2 hE3 hu1 hu1inv hu2 hu2inv

/-- Restriction along a map of the site respects agreement. -/
theorem restrict_agree {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {r s : ObjectwiseBicolimitHomRep J D U i j x y} (h : r.Agree s) :
    (r.restrict f).Agree (s.restrict f) := by
  obtain ⟨m, p, q, hfi, hfj, hmor⟩ := (agree_iff r s).1 h
  have ht : (⟨m, r.fi ≫ p, r.fj ≫ p, past r.fi r.fj p r.mor⟩ :
        ObjectwiseBicolimitHomRep J D U i j x y)
      = ⟨m, s.fi ≫ q, s.fj ≫ q, past s.fi s.fj q s.mor⟩ := by
    have hrep_congr : ∀ {f₁ f₂ : i ⟶ m} {g₁ g₂ : j ⟶ m}
        {α₁ : ((D.map (⟨f₁⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.obj x ⟶
          ((D.map (⟨g₁⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.obj y}
        {α₂ : ((D.map (⟨f₂⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.obj x ⟶
          ((D.map (⟨g₂⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.app ⟨op U⟩).toFunctor.obj y},
        f₁ = f₂ → g₁ = g₂ → HEq α₁ α₂ →
        (⟨m, f₁, g₁, α₁⟩ : ObjectwiseBicolimitHomRep J D U i j x y) = ⟨m, f₂, g₂, α₂⟩ := by
      rintro f₁ _ g₁ _ α₁ α₂ rfl rfl h'
      cases eq_of_heq h'
      rfl
    exact hrep_congr hfi hfj hmor
  simp only [agree_iff, restrict_eq]
  refine ⟨m, p, q, hfi, hfj, ?_⟩
  rw [past_restrictMor_eq f r p, past_restrictMor_eq f s q]
  have hcong : ∀ {t₁ t₂ : ObjectwiseBicolimitHomRep J D U i j x y}, t₁ = t₂ →
      HEq (t₁.restrictMor f) (t₂.restrictMor f) := by
    intro t₁ t₂ h12
    cases h12
    exact HEq.rfl
  exact hcong ht

/-- Equal arrows of `I` give equal images of an object. -/
private theorem obj_congr {U : C} {i k : I} {e₁ e₂ : i ⟶ k} (h : e₁ = e₂)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ((D.map ⟨e₁⟩).hom.app ⟨op U⟩).toFunctor.obj x =
      ((D.map ⟨e₂⟩).hom.app ⟨op U⟩).toFunctor.obj x := by
  subst h
  rfl

/-- Two conjugated morphisms whose inner conjugations cancel compose to the conjugate of the
composite. -/
private theorem restrictComp_aux {E : Type*} [Category E]
    {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 : E}
    (e1 : o1 ⟶ o2) (n : o2 ⟶ o3) (e2 : o3 ⟶ o4) (ra : o4 ⟶ o5) (e3 : o5 ⟶ o6) (ni : o6 ⟶ o7)
    (e4 : o7 ⟶ o8) (e1' : o8 ⟶ o7) (n' : o7 ⟶ o6) (e2' : o6 ⟶ o5) (rb : o5 ⟶ o9)
    (rest : o9 ⟶ o10) (h1 : e4 ≫ e1' = 𝟙 _) (h2 : ni ≫ n' = 𝟙 _) (h3 : e3 ≫ e2' = 𝟙 _) :
    e1 ≫ n ≫ e2 ≫ (ra ≫ rb) ≫ rest =
      (e1 ≫ n ≫ e2 ≫ ra ≫ e3 ≫ ni ≫ e4) ≫ 𝟙 _ ≫ (e1' ≫ n' ≫ e2' ≫ rb ≫ rest) := by
  simp only [Category.assoc, Category.id_comp, reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]

/-- Restricting a representative whose morphism is a composite through an equality transport
gives the composite of the restricted morphisms. -/
private theorem restrictMor_lit_comp {V U : C} (f : V ⟶ U) {i j l m : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩} (a : i ⟶ m) (b b' : j ⟶ m) (c : l ⟶ m) (hb : b = b')
    (α : ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
      ((D.map ⟨b⟩).hom.app ⟨op U⟩).toFunctor.obj y)
    (β : ((D.map ⟨b'⟩).hom.app ⟨op U⟩).toFunctor.obj y ⟶
      ((D.map ⟨c⟩).hom.app ⟨op U⟩).toFunctor.obj z') :
    (⟨m, a, c, α ≫ eqToHom (obj_congr hb y) ≫ β⟩ :
        ObjectwiseBicolimitHomRep J D U i l x z').restrictMor f =
      (⟨m, a, b, α⟩ : ObjectwiseBicolimitHomRep J D U i j x y).restrictMor f ≫
        eqToHom (obj_congr hb (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y)) ≫
        (⟨m, b', c, β⟩ : ObjectwiseBicolimitHomRep J D U j l y z').restrictMor f := by
  subst hb
  have hn := ((D.map (⟨b⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨m⟩)).hom.naturalityObjIso
    ⟨f.op⟩ y).inv_hom_id
  simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
    Pseudofunctor.StrongTrans.naturalityObjIso_inv] at hn
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp β, restrictMor_def, restrictMor_def,
    restrictMor_def, CategoryTheory.Functor.map_comp]
  exact restrictComp_aux _ _ _ _ _ _ _ _ _ _ _ _ (by simp) hn (by simp)

/-- Restricting a composite at a common stage agrees with composing the restrictions there
(the restriction of a representative keeps its stage and arrows and restricts its morphism). -/
theorem restrict_compAt {V U : C} (f : V ⟶ U) {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q) :
    ((compAt r s m p q h).restrict f).Agree
      (compAt (⟨r.k, r.fi, r.fj, r.restrictMor f⟩ : ObjectwiseBicolimitHomRep J D V i j _ _)
        (⟨s.k, s.fi, s.fj, s.restrictMor f⟩ : ObjectwiseBicolimitHomRep J D V j l _ _)
        m p q h) := by
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree (t.restrict f) _)
    (compAt_eq r s m p q h)).mpr ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _) (restrict_eq f _)).mpr ?_
  refine (congrArg (ObjectwiseBicolimitHomRep.Agree _) (compAt_eq
    (⟨r.k, r.fi, r.fj, r.restrictMor f⟩ : ObjectwiseBicolimitHomRep J D V i j _ _)
    (⟨s.k, s.fi, s.fj, s.restrictMor f⟩ : ObjectwiseBicolimitHomRep J D V j l _ _)
    m p q h)).mpr ?_
  have hmor : (⟨m, r.fi ≫ p, s.fj ≫ q, past r.fi r.fj p r.mor ≫ eqToHom (obj_congr h y) ≫
        past s.fi s.fj q s.mor⟩ : ObjectwiseBicolimitHomRep J D U i l x z').restrictMor f =
      past r.fi r.fj p (r.restrictMor f) ≫
        eqToHom (obj_congr h (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y)) ≫
        past s.fi s.fj q (s.restrictMor f) := by
    rw [past_restrictMor_eq f r p, past_restrictMor_eq f s q]
    exact restrictMor_lit_comp f _ _ _ _ h _ _
  exact (agree_iff _ _).2 ⟨m, 𝟙 m, 𝟙 m, rfl, rfl, heq_of_eq (congrArg (past _ _ (𝟙 m)) hmor)⟩

/-- The restricted morphism of a representative: the naturality cell of its first arrow, the
restriction of its morphism, and the inverse naturality cell of its second arrow. -/
private theorem restrictMor_clean {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    r.restrictMor f =
      ((D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
          ⟨f.op⟩).hom.toNatTrans.app x ≫
        ((D.obj ⟨r.k⟩).val.map ⟨f.op⟩).toFunctor.map r.mor ≫
        ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
          ⟨f.op⟩).inv.toNatTrans.app y := by
  rw [restrictMor_def]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The naturality cell of the identity transformation of a stack is the identity. -/
private theorem idNat_app {V U : C} (f : V ⟶ U) (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ((Bicategory.InducedBicategory.Hom.hom (𝟙 (D.obj ⟨i⟩))).naturality
      (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app x = 𝟙 _ := by
  first
  | rfl
  | (simp; done)
  | (simp; exact rfl)

/-- Unit cancellation: two conjugations by the unit comparison around a restricted morphism. -/
private theorem unitRestrict_aux {E : Type*} [Category E] {P Q Rx Ry Q' P' : E}
    (Nx : P ⟶ Q) (RHx : Q ⟶ Rx) (Hx : P ⟶ Rx) (Rφ : Rx ⟶ Ry) (RVy : Ry ⟶ Q') (Niy : Q' ⟶ P')
    (Vy : Ry ⟶ P') (Ny : P' ⟶ Q') (RHy : Q' ⟶ Ry) (Hy : P' ⟶ Ry) (RM : Q ⟶ Q')
    (hx : Nx ≫ RHx = Hx) (hy : Ny ≫ RHy = Hy) (h1 : RHy ≫ RVy = 𝟙 Q') (h2 : Ny ≫ Niy = 𝟙 P')
    (h3 : Vy ≫ Hy = 𝟙 Ry) (hM : RM = RHx ≫ Rφ ≫ RVy) :
    Nx ≫ RM ≫ Niy = Hx ≫ Rφ ≫ Vy := by
  subst hM
  have hv : RVy ≫ Niy = Vy := by
    have e : RVy ≫ Niy = (Vy ≫ Hy) ≫ RVy ≫ Niy := by rw [h3, Category.id_comp]
    rw [e, ← hy]
    simp only [Category.assoc, reassoc_of% h1, h2, Category.comp_id]
  rw [← hx, ← hv]
  simp only [Category.assoc]

/-- Restricting the identity-stage representative of `φ` agrees with the identity-stage
representative of the restriction of `φ`. -/
theorem restrict_ofHom {V U : C} (f : V ⟶ U) (i : I)
    {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y) :
    ((ofHom (J := J) (D := D) i φ).restrict f).Agree
      (ofHom i (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.map φ)) := by
  have hx : ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj x) ≫ ((Bicategory.InducedBicategory.Hom.hom (𝟙 (D.obj ⟨i⟩))).naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app x =
      ((D.map (𝟙 (⟨i⟩ : LocallyDiscrete I))).hom.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app x ≫ ((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) :=
    congrArg (fun τ => τ.toNatTrans.app x)
      ((D.mapId ⟨i⟩).hom.hom.as.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩))
  have hy : ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj y) ≫ ((Bicategory.InducedBicategory.Hom.hom (𝟙 (D.obj ⟨i⟩))).naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app y =
      ((D.map (𝟙 (⟨i⟩ : LocallyDiscrete I))).hom.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app y ≫ ((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y) :=
    congrArg (fun τ => τ.toNatTrans.app y)
      ((D.mapId ⟨i⟩).hom.hom.as.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩))
  have hUx := idNat_app (J := J) (D := D) f i x
  have hUy := idNat_app (J := J) (D := D) f i y
  have hx' := hx.symm.trans ((congrArg (_ ≫ ·) hUx).trans (Category.comp_id _))
  have hy' := hy.symm.trans ((congrArg (_ ≫ ·) hUy).trans (Category.comp_id _))
  have hinvy : ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫ ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y) (D.mapId ⟨i⟩).hom_inv_id
  have h1 : ((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y) ≫ ((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.map (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y) = 𝟙 _ :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ hinvy).trans (CategoryTheory.Functor.map_id _ _))
  have h2 : ((D.map (𝟙 (⟨i⟩ : LocallyDiscrete I))).hom.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app y ≫ ((D.map (𝟙 (⟨i⟩ : LocallyDiscrete I))).hom.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).inv.toNatTrans.app y = 𝟙 _ := by
    have h := ((D.map (𝟙 (⟨i⟩ : LocallyDiscrete I))).hom.naturalityObjIso
      (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩) y).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have h3 : ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj y) ≫ ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj y) = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj y)) (D.mapId ⟨i⟩).inv_hom_id
  have key : (⟨i, 𝟙 i, 𝟙 i, ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ φ ≫ ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y⟩ :
      ObjectwiseBicolimitHomRep J D U i i x y).restrictMor f =
      ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj x) ≫ ((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.map φ ≫ ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj y) := by
    rw [restrictMor_clean]
    dsimp only
    exact unitRestrict_aux _ _ _ _ _ _ _ _ _ _ _ hx' hy' h1 h2 h3
      (Eq.trans (CategoryTheory.Functor.map_comp _ _ _)
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ _ _)))
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree (t.restrict f) _)
    (ofHom_eq (J := J) (D := D) i φ)).mpr ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _) (restrict_eq f _)).mpr ?_
  refine (congrArg (ObjectwiseBicolimitHomRep.Agree _)
    (ofHom_eq (J := J) (D := D) i (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.map φ))).mpr ?_
  exact (agree_iff _ _).2 ⟨i, 𝟙 i, 𝟙 i, rfl, rfl, heq_of_eq (congrArg (past _ _ (𝟙 i)) key)⟩

/-- Composing with an arrow and a right inverse of it changes nothing. -/
private theorem compId_aux {E : Type*} [Category E] {a b c : E} (A : a ⟶ b) (h : b ⟶ c)
    (k : c ⟶ b) (hk : h ≫ k = 𝟙 b) : A = A ≫ h ≫ k := by
  rw [hk, Category.comp_id]

/-- The comparison representative along an identity is the identity-stage representative of
the unit comparison of `D`. -/
theorem compareHom_id {U : C} (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (compareHomRep (J := J) (D := D) (𝟙 i) x).Agree
      (ofHom i (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x)) := by
  have hinv : ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
      ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) (D.mapId ⟨i⟩).hom_inv_id
  rw [compareHomRep_eq]
  refine (congrArg (ObjectwiseBicolimitHomRep.Agree _) (ofHom_eq (J := J) (D := D) i
    (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x))).mpr ?_
  exact (agree_iff _ _).2 ⟨i, 𝟙 i, 𝟙 i, rfl, rfl,
    heq_of_eq (congrArg (past (𝟙 i) (𝟙 i) (𝟙 i)) (compId_aux _ _ _ hinv))⟩

/-- Two equality transports with equal sources are heterogeneously equal. -/
private theorem eqToHom_heq_eqToHom {E : Type*} [Category E] {X Y X' Y' : E} (h : X = Y)
    (h' : X' = Y') (hx : X = X') : HEq (eqToHom h) (eqToHom h') := by
  subst h h' hx
  rfl

/-- Conjugating an identity by an arrow and its inverse gives the identity. -/
private theorem conjId_aux {E : Type*} [Category E] {a b : E} (u : a ⟶ b) (m : b ⟶ b)
    (v : b ⟶ a) (hm : m = 𝟙 b) (huv : u ≫ v = 𝟙 a) : u ≫ m ≫ v = 𝟙 a := by
  rw [hm, Category.id_comp, huv]

/-- Transport of an identity is an identity. -/
private theorem past_id_mor {U : C} {j k n : I} (g : j ⟶ k) (u : k ⟶ n)
    (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩) :
    past g g u (𝟙 (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj y)) = 𝟙 _ := by
  rw [HodgeAtoms.commonStage_past_eq U]
  exact conjId_aux _ _ _ (CategoryTheory.Functor.map_id _ _)
    (congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y) (D.mapComp ⟨g⟩ ⟨u⟩).hom_inv_id)

/-- Transport of an equality transport between images along equal arrows is an identity, up
to heterogeneous equality. -/
private theorem past_eqToHom_heq {U : C} {j k n : I} {g₁ g₂ : j ⟶ k} (hg : g₁ = g₂) (u : k ⟶ n)
    (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩) :
    HEq (past g₁ g₂ u (eqToHom (obj_congr hg y)))
      (𝟙 (((D.map ⟨g₁ ≫ u⟩).hom.app ⟨op U⟩).toFunctor.obj y)) := by
  subst hg
  rw [eqToHom_refl, past_id_mor]

/-- Transporting the morphism of a composite at a common stage along `u` gives the morphism of
the composite at the later stage, up to heterogeneous equality. -/
private theorem pastMor_heq {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) (s : ObjectwiseBicolimitHomRep J D U j l y z')
    {m : I} (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q) {n : I} (u : m ⟶ n)
    (h' : r.fj ≫ (p ≫ u) = s.fi ≫ (q ≫ u)) :
    HEq (past (r.fi ≫ p) (s.fj ≫ q) u
        (past r.fi r.fj p r.mor ≫ eqToHom (obj_congr h y) ≫ past s.fi s.fj q s.mor))
      (past r.fi r.fj (p ≫ u) r.mor ≫ eqToHom (obj_congr h' y) ≫
        past s.fi s.fj (q ≫ u) s.mor) := by
  rw [past_comp, past_comp]
  refine heq_comp (obj_congr (Category.assoc _ _ _) x) (obj_congr (Category.assoc _ _ _) y)
    (obj_congr (Category.assoc _ _ _) z') (past_past_heq _ _ _ _ _) ?_
  refine heq_comp (obj_congr (Category.assoc _ _ _) y) (obj_congr (Category.assoc _ _ _) y)
    (obj_congr (Category.assoc _ _ _) z') ?_ (past_past_heq _ _ _ _ _)
  exact (past_eqToHom_heq h u y).trans
    ((Stacks.CategoryTheory.Functor.heq_id_of_eq (obj_congr (Category.assoc _ _ _) y)).trans (eqToHom_heq_id_dom _ _ _).symm)

/-- The morphism of a composite at a common stage depends on the arrows to that stage only
through their values. -/
private theorem mor_congr_heq {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) (s : ObjectwiseBicolimitHomRep J D U j l y z')
    {N : I} {P₁ P₂ : r.k ⟶ N} {Q₁ Q₂ : s.k ⟶ N} (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
    (h₁ : r.fj ≫ P₁ = s.fi ≫ Q₁) (h₂ : r.fj ≫ P₂ = s.fi ≫ Q₂) :
    HEq (past r.fi r.fj P₁ r.mor ≫ eqToHom (obj_congr h₁ y) ≫ past s.fi s.fj Q₁ s.mor)
      (past r.fi r.fj P₂ r.mor ≫ eqToHom (obj_congr h₂ y) ≫ past s.fi s.fj Q₂ s.mor) := by
  subst hP hQ
  rfl

section Filtered

variable [IsFiltered I]

/-- Agreement is transitive (the index category is filtered). -/
theorem agree_trans {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {r s t : ObjectwiseBicolimitHomRep J D U i j x y} (h₁ : r.Agree s) (h₂ : s.Agree t) :
    r.Agree t := by
  obtain ⟨m, p, q, e1, e2, e3⟩ := (agree_iff r s).1 h₁
  obtain ⟨m', p', q', e1', e2', e3'⟩ := (agree_iff s t).1 h₂
  let u : m ⟶ IsFiltered.coeq (q ≫ IsFiltered.leftToMax m m') (p' ≫ IsFiltered.rightToMax m m') :=
    IsFiltered.leftToMax m m' ≫ IsFiltered.coeqHom _ _
  let u' : m' ⟶ IsFiltered.coeq (q ≫ IsFiltered.leftToMax m m') (p' ≫ IsFiltered.rightToMax m m') :=
    IsFiltered.rightToMax m m' ≫ IsFiltered.coeqHom _ _
  have hu : q ≫ u = p' ≫ u' := by
    simp only [u, u', ← Category.assoc]
    exact IsFiltered.coeq_condition _ _
  refine (agree_iff r t).2 ⟨_, p ≫ u, q' ≫ u', ?_, ?_, ?_⟩
  · rw [← Category.assoc, e1, Category.assoc, hu, ← Category.assoc, e1', Category.assoc]
  · rw [← Category.assoc, e2, Category.assoc, hu, ← Category.assoc, e2', Category.assoc]
  · refine (past_past_heq r.fi r.fj p u r.mor).symm.trans ?_
    refine (past_congr_heq e1 e2 e3 u).trans ?_
    refine (past_past_heq s.fi s.fj q u s.mor).trans ?_
    refine (past_arrow_heq s.fi s.fj hu s.mor).trans ?_
    refine (past_past_heq s.fi s.fj p' u' s.mor).symm.trans ?_
    refine (past_congr_heq e1' e2' e3' u').trans ?_
    exact past_past_heq t.fi t.fj q' u' t.mor

/-- The composite at a common stage does not depend on the stage chosen, up to agreement. -/
private theorem compAt_stage_agree {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q)
    (m' : I) (p' : r.k ⟶ m') (q' : s.k ⟶ m') (h' : r.fj ≫ p' = s.fi ≫ q') :
    (compAt r s m p q h).Agree (compAt r s m' p' q' h') := by
  obtain ⟨N, α, β, h1, h2⟩ := IsFiltered.bowtie p p' q q'
  have hα : r.fj ≫ (p ≫ α) = s.fi ≫ (q ≫ α) := by
    rw [← Category.assoc, h, Category.assoc]
  have hβ : r.fj ≫ (p' ≫ β) = s.fi ≫ (q' ≫ β) := by
    rw [← Category.assoc, h', Category.assoc]
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _) (compAt_eq r s m p q h)).mpr ?_
  refine (congrArg (ObjectwiseBicolimitHomRep.Agree _) (compAt_eq r s m' p' q' h')).mpr ?_
  refine (agree_iff _ _).2 ⟨N, α, β, ?_, ?_, ?_⟩
  · show (r.fi ≫ p) ≫ α = (r.fi ≫ p') ≫ β
    rw [Category.assoc, Category.assoc, h1]
  · show (s.fj ≫ q) ≫ α = (s.fj ≫ q') ≫ β
    rw [Category.assoc, Category.assoc, h2]
  · show HEq (past (r.fi ≫ p) (s.fj ≫ q) α
        (past r.fi r.fj p r.mor ≫ eqToHom (obj_congr h y) ≫ past s.fi s.fj q s.mor))
      (past (r.fi ≫ p') (s.fj ≫ q') β
        (past r.fi r.fj p' r.mor ≫ eqToHom (obj_congr h' y) ≫ past s.fi s.fj q' s.mor))
    refine (pastMor_heq r s p q h α hα).trans ?_
    refine HEq.trans ?_ (pastMor_heq r s p' q' h' β hβ).symm
    exact mor_congr_heq r s h1 h2 hα hβ

/-- Agreeing representatives have composites at a common stage that agree. -/
private theorem compAt_congr_agree {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    {r r' : ObjectwiseBicolimitHomRep J D U i j x y}
    {s s' : ObjectwiseBicolimitHomRep J D U j l y z'}
    (hr : r.Agree r') (hs : s.Agree s') :
    ∃ (N : I) (P : r.k ⟶ N) (Q : s.k ⟶ N) (P' : r'.k ⟶ N) (Q' : s'.k ⟶ N)
      (h : r.fj ≫ P = s.fi ≫ Q) (h' : r'.fj ≫ P' = s'.fi ≫ Q'),
      (compAt r s N P Q h).Agree (compAt r' s' N P' Q' h') := by
  obtain ⟨m₁, a, a', ea1, ea2, ea3⟩ := (agree_iff r r').1 hr
  obtain ⟨m₂, b, b', eb1, eb2, eb3⟩ := (agree_iff s s').1 hs
  obtain ⟨N, c₁, c₂, hc, -⟩ := IsFiltered.bowtie (r.fj ≫ a) (s.fi ≫ b) (r.fj ≫ a) (s.fi ≫ b)
  have h : r.fj ≫ (a ≫ c₁) = s.fi ≫ (b ≫ c₂) := by
    rw [← Category.assoc, hc, Category.assoc]
  have h' : r'.fj ≫ (a' ≫ c₁) = s'.fi ≫ (b' ≫ c₂) := by
    rw [← Category.assoc, ← ea2, hc, eb1, Category.assoc]
  have A1 : r.fi ≫ (a ≫ c₁) = r'.fi ≫ (a' ≫ c₁) := by
    rw [← Category.assoc, ea1, Category.assoc]
  have A2 : r.fj ≫ (a ≫ c₁) = r'.fj ≫ (a' ≫ c₁) := by
    rw [← Category.assoc, ea2, Category.assoc]
  have A3 : s.fi ≫ (b ≫ c₂) = s'.fi ≫ (b' ≫ c₂) := by
    rw [← Category.assoc, eb1, Category.assoc]
  have A4 : s.fj ≫ (b ≫ c₂) = s'.fj ≫ (b' ≫ c₂) := by
    rw [← Category.assoc, eb2, Category.assoc]
  refine ⟨N, a ≫ c₁, b ≫ c₂, a' ≫ c₁, b' ≫ c₂, h, h', ?_⟩
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _) (compAt_eq r s N _ _ h)).mpr ?_
  refine (congrArg (ObjectwiseBicolimitHomRep.Agree _) (compAt_eq r' s' N _ _ h')).mpr ?_
  refine (agree_iff _ _).2 ⟨N, 𝟙 N, 𝟙 N, ?_, ?_, ?_⟩
  · show (r.fi ≫ (a ≫ c₁)) ≫ 𝟙 N = (r'.fi ≫ (a' ≫ c₁)) ≫ 𝟙 N
    rw [A1]
  · show (s.fj ≫ (b ≫ c₂)) ≫ 𝟙 N = (s'.fj ≫ (b' ≫ c₂)) ≫ 𝟙 N
    rw [A4]
  · show HEq (past (r.fi ≫ (a ≫ c₁)) (s.fj ≫ (b ≫ c₂)) (𝟙 N)
        (past r.fi r.fj (a ≫ c₁) r.mor ≫ eqToHom (obj_congr h y) ≫
          past s.fi s.fj (b ≫ c₂) s.mor))
      (past (r'.fi ≫ (a' ≫ c₁)) (s'.fj ≫ (b' ≫ c₂)) (𝟙 N)
        (past r'.fi r'.fj (a' ≫ c₁) r'.mor ≫ eqToHom (obj_congr h' y) ≫
          past s'.fi s'.fj (b' ≫ c₂) s'.mor))
    refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    have H1 : HEq (past r.fi r.fj (a ≫ c₁) r.mor) (past r'.fi r'.fj (a' ≫ c₁) r'.mor) :=
      (past_past_heq r.fi r.fj a c₁ r.mor).symm.trans
        ((past_congr_heq ea1 ea2 ea3 c₁).trans (past_past_heq r'.fi r'.fj a' c₁ r'.mor))
    have H3 : HEq (past s.fi s.fj (b ≫ c₂) s.mor) (past s'.fi s'.fj (b' ≫ c₂) s'.mor) :=
      (past_past_heq s.fi s.fj b c₂ s.mor).symm.trans
        ((past_congr_heq eb1 eb2 eb3 c₂).trans (past_past_heq s'.fi s'.fj b' c₂ s'.mor))
    exact heq_comp (obj_congr A1 x) (obj_congr A2 y) (obj_congr A4 z') H1
      (heq_comp (obj_congr A2 y) (obj_congr A3 y) (obj_congr A4 z')
        (eqToHom_heq_eqToHom _ _ (obj_congr A2 y)) H3)

/-- The composite at the chosen stage agrees with the composite at any common stage. -/
private theorem compRep_agree_compAt {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q) :
    (compRep r s).Agree (compAt r s m p q h) :=
  (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _) (compRep_eq r s)).mpr
    (compAt_stage_agree r s _ _ _ _ m p q h)

/-- `compRep_agree_compAt` with the representatives and the stage read off the goal. -/
private theorem compRep_agree_compAt' {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    {r : ObjectwiseBicolimitHomRep J D U i j x y} {s : ObjectwiseBicolimitHomRep J D U j l y z'}
    {m : I} {p : r.k ⟶ m} {q : s.k ⟶ m} (h : r.fj ≫ p = s.fi ≫ q) :
    (compRep r s).Agree (compAt r s m p q h) :=
  compRep_agree_compAt r s m p q h

/-- Conjugates by a cancelling pair compose to the conjugate of the composite. -/
private theorem conjComp_aux {E : Type*} [Category E] {a b c d e f : E} (u : a ⟶ b) (φ : b ⟶ c)
    (v : c ⟶ d) (u' : d ⟶ c) (ψ : c ⟶ e) (v' : e ⟶ f) (hvu : v ≫ u' = 𝟙 c) :
    (u ≫ φ ≫ v) ≫ (u' ≫ ψ ≫ v') = u ≫ (φ ≫ ψ) ≫ v' := by
  simp only [Category.assoc, reassoc_of% hvu]

/-- Composition at common stages respects agreement and does not depend on the stage chosen. -/
theorem compAt_agree {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    {r r' : ObjectwiseBicolimitHomRep J D U i j x y}
    {s s' : ObjectwiseBicolimitHomRep J D U j l y z'}
    (hr : r.Agree r') (hs : s.Agree s')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q)
    (m' : I) (p' : r'.k ⟶ m') (q' : s'.k ⟶ m') (h' : r'.fj ≫ p' = s'.fi ≫ q') :
    (compAt r s m p q h).Agree (compAt r' s' m' p' q' h') := by
  obtain ⟨N, P, Q, P', Q', hPQ, hPQ', hN⟩ := compAt_congr_agree hr hs
  exact agree_trans (compAt_stage_agree r s m p q h N P Q hPQ)
    (agree_trans hN (compAt_stage_agree r' s' N P' Q' hPQ' m' p' q' h'))

/-- The identity-stage representative of an identity is a left unit up to agreement. -/
theorem ofHom_id_compRep {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    (compRep (ofHom i (𝟙 x)) r).Agree r := by
  have hinv : ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
      ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) (D.mapId ⟨i⟩).hom_inv_id
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree (compRep t r) r)
    (ofHom_eq (J := J) (D := D) i (𝟙 x))).mpr ?_
  have h0 : 𝟙 i ≫ r.fi = r.fi ≫ 𝟙 r.k := (Category.id_comp _).trans (Category.comp_id _).symm
  refine agree_trans (compRep_agree_compAt _ r r.k r.fi (𝟙 r.k) h0) ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t r)
    (compAt_eq (⟨i, 𝟙 i, 𝟙 i, ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ 𝟙 x ≫ ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x⟩ : ObjectwiseBicolimitHomRep J D U i i x x) r r.k r.fi (𝟙 r.k) h0)).mpr ?_
  refine (agree_iff _ _).2 ⟨r.k, 𝟙 r.k, 𝟙 r.k, ?_, ?_, ?_⟩
  · show (𝟙 i ≫ r.fi) ≫ 𝟙 r.k = r.fi ≫ 𝟙 r.k
    rw [Category.id_comp]
  · show (r.fj ≫ 𝟙 r.k) ≫ 𝟙 r.k = r.fj ≫ 𝟙 r.k
    rw [Category.comp_id]
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    have hM : ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ 𝟙 x ≫
        ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
      (congrArg (_ ≫ ·) (Category.id_comp _)).trans hinv
    have hP : past (𝟙 i) (𝟙 i) r.fi (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
        𝟙 x ≫ ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x) = 𝟙 _ :=
      (congrArg (past (𝟙 i) (𝟙 i) r.fi) hM).trans (past_id_mor _ _ _)
    show HEq (past (𝟙 i) (𝟙 i) r.fi (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
        𝟙 x ≫ ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x) ≫
        eqToHom (obj_congr h0 x) ≫ past r.fi r.fj (𝟙 r.k) r.mor) r.mor
    rw [hP, Category.id_comp (eqToHom (obj_congr h0 x) ≫ past r.fi r.fj (𝟙 r.k) r.mor)]
    exact (eqToHom_comp_heq _ _).trans (past_id_heq _ _ _)

/-- The identity-stage representative of an identity is a right unit up to agreement. -/
theorem compRep_ofHom_id {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    (compRep r (ofHom j (𝟙 y))).Agree r := by
  have hinv : ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫
      ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y) (D.mapId ⟨j⟩).hom_inv_id
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree (compRep r t) r)
    (ofHom_eq (J := J) (D := D) j (𝟙 y))).mpr ?_
  have h0 : r.fj ≫ 𝟙 r.k = 𝟙 j ≫ r.fj := (Category.comp_id _).trans (Category.id_comp _).symm
  refine agree_trans (compRep_agree_compAt r _ r.k (𝟙 r.k) r.fj h0) ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t r)
    (compAt_eq r (⟨j, 𝟙 j, 𝟙 j, ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫ 𝟙 y ≫ ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y⟩ : ObjectwiseBicolimitHomRep J D U j j y y) r.k (𝟙 r.k) r.fj h0)).mpr ?_
  refine (agree_iff _ _).2 ⟨r.k, 𝟙 r.k, 𝟙 r.k, ?_, ?_, ?_⟩
  · show (r.fi ≫ 𝟙 r.k) ≫ 𝟙 r.k = r.fi ≫ 𝟙 r.k
    rw [Category.comp_id]
  · show (𝟙 j ≫ r.fj) ≫ 𝟙 r.k = r.fj ≫ 𝟙 r.k
    rw [Category.id_comp]
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    have hM : ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫ 𝟙 y ≫
        ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y = 𝟙 _ :=
      (congrArg (_ ≫ ·) (Category.id_comp _)).trans hinv
    have hP : past (𝟙 j) (𝟙 j) r.fj (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫
        𝟙 y ≫ ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y) = 𝟙 _ :=
      (congrArg (past (𝟙 j) (𝟙 j) r.fj) hM).trans (past_id_mor _ _ _)
    show HEq (past r.fi r.fj (𝟙 r.k) r.mor ≫ eqToHom (obj_congr h0 y) ≫
        past (𝟙 j) (𝟙 j) r.fj (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫
        𝟙 y ≫ ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y)) r.mor
    rw [hP, Category.comp_id (eqToHom (obj_congr h0 y))]
    exact (comp_eqToHom_heq _ _).trans (past_id_heq _ _ _)

/-- Identity-stage representatives are compatible with composition. -/
theorem ofHom_comp {U : C} (i : I)
    {x y z' : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y) (ψ : y ⟶ z') :
    (ofHom (J := J) (D := D) i (φ ≫ ψ)).Agree (compRep (ofHom i φ) (ofHom i ψ)) := by
  have hvu : ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y ≫
      ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y) (D.mapId ⟨i⟩).inv_hom_id
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _)
    (ofHom_eq (J := J) (D := D) i (φ ≫ ψ))).mpr ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree _ (compRep t _))
    (ofHom_eq (J := J) (D := D) i φ)).mpr ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree _ (compRep _ t))
    (ofHom_eq (J := J) (D := D) i ψ)).mpr ?_
  have h0 : 𝟙 i ≫ 𝟙 i = 𝟙 i ≫ 𝟙 i := rfl
  refine agree_trans ?_ (agree_symm (compRep_agree_compAt _ _ i (𝟙 i) (𝟙 i) h0))
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree _ t)
    (compAt_eq (⟨i, 𝟙 i, 𝟙 i, ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ φ ≫ ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y⟩ : ObjectwiseBicolimitHomRep J D U i i x y) (⟨i, 𝟙 i, 𝟙 i, ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫ ψ ≫ ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app z'⟩ : ObjectwiseBicolimitHomRep J D U i i y z') i (𝟙 i) (𝟙 i) h0)).mpr ?_
  refine (agree_iff _ _).2 ⟨i, 𝟙 i, 𝟙 i, ?_, ?_, ?_⟩
  · exact (Category.comp_id _).symm
  · exact (Category.comp_id _).symm
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    show HEq (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ (φ ≫ ψ) ≫
        ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app z')
      (past (𝟙 i) (𝟙 i) (𝟙 i) (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ φ ≫
          ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y) ≫
        eqToHom (obj_congr h0 y) ≫
        past (𝟙 i) (𝟙 i) (𝟙 i) (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫ ψ ≫
          ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app z'))
    rw [eqToHom_refl, Category.id_comp (past (𝟙 i) (𝟙 i) (𝟙 i) (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫ ψ ≫ ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app z')),
      ← past_comp]
    refine HEq.symm ?_
    exact HEq.trans (heq_of_eq (congrArg (past (𝟙 i) (𝟙 i) (𝟙 i)) (conjComp_aux _ _ _ _ _ _ hvu)))
      (past_id_heq _ _ _)

/-- The two comparison representatives along `f` are inverse up to agreement (first order). -/
theorem compareInv_compareHom {U : C} {i j : I} (f : i ⟶ j)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (compRep (compareInvRep (J := J) (D := D) f x) (compareHomRep f x)).Agree
      (ofHom i (𝟙 x)) := by
  have hvu : ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫
      ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x))
      (D.mapId ⟨j⟩).inv_hom_id
  have hinv : ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ 𝟙 x ≫
      ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
    (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) (D.mapId ⟨i⟩).hom_inv_id)
  rw [compareInvRep_eq, compareHomRep_eq]
  refine (congrArg (ObjectwiseBicolimitHomRep.Agree _)
    (ofHom_eq (J := J) (D := D) i (𝟙 x))).mpr ?_
  have h0 : 𝟙 j ≫ 𝟙 j = 𝟙 j ≫ 𝟙 j := rfl
  refine agree_trans (compRep_agree_compAt _ _ j (𝟙 j) (𝟙 j) h0) ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _)
    (compAt_eq (⟨j, f, 𝟙 j, ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)⟩ : ObjectwiseBicolimitHomRep J D U i j x (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x))
      (⟨j, 𝟙 j, f, ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)⟩ : ObjectwiseBicolimitHomRep J D U j i (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) x) j (𝟙 j) (𝟙 j) h0)).mpr ?_
  refine (agree_iff _ _).2 ⟨j, 𝟙 j, f, ?_, ?_, ?_⟩
  · exact (Category.comp_id _).trans ((Category.comp_id f).trans (Category.id_comp f).symm)
  · exact (Category.comp_id _).trans ((Category.comp_id f).trans (Category.id_comp f).symm)
  · have hc : past f (𝟙 j) (𝟙 j) (((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) ≫
        eqToHom (obj_congr h0 (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) ≫
        past (𝟙 j) f (𝟙 j) (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) = 𝟙 _ := by
      rw [eqToHom_refl, Category.id_comp (past (𝟙 j) f (𝟙 j) (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)))]
      exact Eq.trans (past_comp f (𝟙 j) f (𝟙 j) _ _).symm
        (Eq.trans (congrArg (past f f (𝟙 j)) hvu) (past_id_mor f (𝟙 j) x))
    have hR : past (𝟙 i) (𝟙 i) f (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ 𝟙 x ≫
        ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x) = 𝟙 _ :=
      (congrArg (past (𝟙 i) (𝟙 i) f) hinv).trans (past_id_mor _ _ _)
    refine (past_id_heq _ _ _).trans ?_
    refine (heq_of_eq hc).trans ?_
    refine HEq.trans ?_ (heq_of_eq hR).symm
    exact Stacks.CategoryTheory.Functor.heq_id_of_eq (obj_congr ((Category.comp_id f).trans (Category.id_comp f).symm) x)

/-- The two comparison representatives along `f` are inverse up to agreement (second order). -/
theorem compareHom_compareInv {U : C} {i j : I} (f : i ⟶ j)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (compRep (compareHomRep (J := J) (D := D) f x) (compareInvRep f x)).Agree
      (ofHom j (𝟙 _)) := by
  have hvu : ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫
      ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x))
      (D.mapId ⟨j⟩).hom_inv_id
  have hinv : ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫ 𝟙 _ ≫
      ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) = 𝟙 _ :=
    (congrArg (_ ≫ ·) (Category.id_comp _)).trans hvu
  rw [compareInvRep_eq, compareHomRep_eq]
  refine (congrArg (ObjectwiseBicolimitHomRep.Agree _)
    (ofHom_eq (J := J) (D := D) j (𝟙 (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)))).mpr ?_
  have h0 : f ≫ 𝟙 j = f ≫ 𝟙 j := rfl
  refine agree_trans (compRep_agree_compAt _ _ j (𝟙 j) (𝟙 j) h0) ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _)
    (compAt_eq (⟨j, 𝟙 j, f, ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)⟩ : ObjectwiseBicolimitHomRep J D U j i (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) x)
      (⟨j, f, 𝟙 j, ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)⟩ : ObjectwiseBicolimitHomRep J D U i j x (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) j (𝟙 j) (𝟙 j) h0)).mpr ?_
  refine (agree_iff _ _).2 ⟨j, 𝟙 j, 𝟙 j, Category.comp_id _, Category.comp_id _, ?_⟩
  have hc : past (𝟙 j) f (𝟙 j) (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) ≫
      eqToHom (obj_congr h0 x) ≫
      past f (𝟙 j) (𝟙 j) (((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) = 𝟙 _ := by
    rw [eqToHom_refl, Category.id_comp (past f (𝟙 j) (𝟙 j) (((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)))]
    exact Eq.trans (past_comp (𝟙 j) f (𝟙 j) (𝟙 j) _ _).symm
      (Eq.trans (congrArg (past (𝟙 j) (𝟙 j) (𝟙 j)) hvu) (past_id_mor (𝟙 j) (𝟙 j) _))
  have hR : past (𝟙 j) (𝟙 j) (𝟙 j) (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫ 𝟙 _ ≫
      ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) = 𝟙 _ :=
    (congrArg (past (𝟙 j) (𝟙 j) (𝟙 j)) hinv).trans (past_id_mor _ _ _)
  refine (past_id_heq _ _ _).trans ?_
  refine (heq_of_eq hc).trans ?_
  exact (heq_of_eq hR).symm

/-- Composition of representatives respects agreement in both arguments. -/
private theorem compRep_congr {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    {r r' : ObjectwiseBicolimitHomRep J D U i j x y}
    {s s' : ObjectwiseBicolimitHomRep J D U j l y z'}
    (hr : r.Agree r') (hs : s.Agree s') : (compRep r s).Agree (compRep r' s') :=
  (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _) (compRep_eq r s)).mpr
    ((congrArg (fun t => ObjectwiseBicolimitHomRep.Agree _ t) (compRep_eq r' s')).mpr
      (compAt_agree hr hs _ _ _ _ _ _ _ _))

/-- The composite at a common stage agrees with its structure. -/
private theorem compAt_agree_lit {U : C} {i j l : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q) :
    (compAt r s m p q h).Agree ⟨m, r.fi ≫ p, s.fj ≫ q, past r.fi r.fj p r.mor ≫
      eqToHom (congrArg (fun e : j ⟶ m => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) h) ≫
      past s.fi s.fj q s.mor⟩ :=
  (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree t _) (compAt_eq r s m p q h)).mpr
    (agree_refl _)

/-- Composing with a composite at a common stage agrees with composing with its structure. -/
private theorem compRep_agree_right_lit {U : C} {i j l n : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩} {w' : (D.obj ⟨n⟩).val.obj ⟨op U⟩}
    {a : ObjectwiseBicolimitHomRep J D U i j x y} {b : ObjectwiseBicolimitHomRep J D U j l y z'}
    {c : ObjectwiseBicolimitHomRep J D U l n z' w'}
    {m : I} {p : b.k ⟶ m} {q : c.k ⟶ m} (h : b.fj ≫ p = c.fi ≫ q) :
    (compRep a (compRep b c)).Agree (compRep a ⟨m, b.fi ≫ p, c.fj ≫ q,
      past b.fi b.fj p b.mor ≫
      eqToHom (congrArg (fun e : l ⟶ m => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj z') h) ≫
      past c.fi c.fj q c.mor⟩) :=
  compRep_congr (agree_refl a)
    (agree_trans (compRep_agree_compAt b c m p q h) (compAt_agree_lit b c m p q h))

/-- Composing the chosen composite of a and b with c agrees with composing the structure of
their composite at a given common stage with c. -/
private theorem compRep_agree_left_lit {U : C} {i j l n : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩} {w' : (D.obj ⟨n⟩).val.obj ⟨op U⟩}
    {a : ObjectwiseBicolimitHomRep J D U i j x y} {b : ObjectwiseBicolimitHomRep J D U j l y z'}
    {c : ObjectwiseBicolimitHomRep J D U l n z' w'}
    {m : I} {p : a.k ⟶ m} {q : b.k ⟶ m} (h : a.fj ≫ p = b.fi ≫ q) :
    (compRep (compRep a b) c).Agree (compRep ⟨m, a.fi ≫ p, b.fj ≫ q,
      past a.fi a.fj p a.mor ≫
      eqToHom (congrArg (fun e : j ⟶ m => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) h) ≫
      past b.fi b.fj q b.mor⟩ c) :=
  compRep_congr (agree_trans (compRep_agree_compAt a b m p q h) (compAt_agree_lit a b m p q h))
    (agree_refl c)

/-- Composites through equality transports with a common first factor and heterogeneously
equal last factors are heterogeneously equal. -/
private theorem heq_comp_eqToHom_aux {E : Type*} [Category E] {a b c c' d d' : E} (A : a ⟶ b)
    (h : b = c) (h' : b = c') (X : c ⟶ d) (X' : c' ⟶ d') (hd : d = d') (H : HEq X X') :
    HEq (A ≫ eqToHom h ≫ X) (A ≫ eqToHom h' ≫ X') := by
  subst h h' hd
  obtain rfl := eq_of_heq H
  rfl

/-- Reassociating a composite of five morphisms. -/
private theorem assoc4_aux {E : Type*} [Category E] {a b c d e f : E} (A : a ⟶ b) (E₁ : b ⟶ c)
    (B : c ⟶ d) (E₂ : d ⟶ e) (T : e ⟶ f) :
    (A ≫ E₁ ≫ B) ≫ E₂ ≫ T = A ≫ E₁ ≫ B ≫ E₂ ≫ T := by
  simp only [Category.assoc]

/-- Composition of representatives is associative up to agreement. -/
theorem compRep_assoc {U : C} {i j l n : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩} {t' : (D.obj ⟨n⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (t : ObjectwiseBicolimitHomRep J D U l n z' t') :
    (compRep (compRep r s) t).Agree (compRep r (compRep s t)) := by
  obtain ⟨m1, p1, q1, h1⟩ := IsFiltered.span r.fj s.fi
  obtain ⟨m2, P, Q, h2⟩ := IsFiltered.span (s.fj ≫ q1) t.fi
  have h1' : r.fj ≫ (p1 ≫ P) = s.fi ≫ (q1 ≫ P) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) h1)).trans (Category.assoc _ _ _)
  have h2' : s.fj ≫ (q1 ≫ P) = t.fi ≫ Q := (Category.assoc _ _ _).symm.trans h2
  have h3 : r.fj ≫ (p1 ≫ P) = (s.fi ≫ (q1 ≫ P)) ≫ 𝟙 m2 := h1'.trans (Category.comp_id _).symm
  refine agree_trans (compRep_agree_left_lit (a := r) (b := s) (c := t) h1) ?_
  refine agree_trans (compRep_agree_compAt' (by exact h2)) ?_
  refine agree_trans (compAt_agree_lit _ _ _ _ _ _) ?_
  refine agree_symm ?_
  refine agree_trans (compRep_agree_right_lit (a := r) (b := s) (c := t) h2') ?_
  refine agree_trans (compRep_agree_compAt' (by exact h3)) ?_
  refine agree_trans (compAt_agree_lit _ _ _ _ _ _) ?_
  refine (agree_iff _ _).2 ⟨m2, 𝟙 m2, 𝟙 m2, ?_, ?_, ?_⟩
  · show (r.fi ≫ (p1 ≫ P)) ≫ 𝟙 m2 = ((r.fi ≫ p1) ≫ P) ≫ 𝟙 m2
    simp
  · show ((t.fj ≫ Q) ≫ 𝟙 m2) ≫ 𝟙 m2 = (t.fj ≫ Q) ≫ 𝟙 m2
    simp
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    refine HEq.trans ?_ (heq_comp ?_ ?_ ?_ (pastMor_heq r s p1 q1 h1 P h1').symm
      (heq_comp ?_ ?_ ?_ (eqToHom_heq_eqToHom (obj_congr h2' z') _ ?_) HEq.rfl))
    refine HEq.trans ?_ (HEq.symm (heq_of_eq (assoc4_aux _ _ _ _ _)))
    refine heq_comp_eqToHom_aux _ _ _ _ _ (by exact obj_congr (by simp) _) (past_id_heq _ _ _)
    all_goals first
      | rfl
      | exact obj_congr (by simp) _

/-- Two cancelling pairs around a morphism cancel. -/
private theorem cancel_aux {E : Type*} [Category E] {a b c d : E} (u : a ⟶ b) (u' : b ⟶ a)
    (m : a ⟶ c) (v : c ⟶ d) (v' : d ⟶ c) (h1 : u ≫ u' = 𝟙 a) (h2 : v ≫ v' = 𝟙 c) :
    u ≫ (u' ≫ m ≫ v) ≫ v' = m := by
  simp only [Category.assoc, reassoc_of% h1, h2, Category.comp_id]

/-- The unit comparison of `D` at stage `i` commutes with restriction along `f : V ⟶ U`. -/
private theorem mapId_restrict {V U : C} (f : V ⟶ U) (i : I) (z : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ((D.map (𝟙 (⟨i⟩ : LocallyDiscrete I))).hom.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app z ≫
        ((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app z) =
      ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj z) := by
  have hz : ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj z) ≫ ((Bicategory.InducedBicategory.Hom.hom (𝟙 (D.obj ⟨i⟩))).naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app z =
      ((D.map (𝟙 (⟨i⟩ : LocallyDiscrete I))).hom.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app z ≫ ((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app z) :=
    congrArg (fun τ => τ.toNatTrans.app z)
      ((D.mapId ⟨i⟩).hom.hom.as.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩))
  exact hz.symm.trans ((congrArg (_ ≫ ·) (idNat_app (J := J) (D := D) f i z)).trans
    (Category.comp_id _))

/-- Cancellation used for the comparison representative under restriction. -/
private theorem restrictCompare_aux {E : Type*} [Category E] {a b c d e : E} (A : a ⟶ b)
    (N : b ⟶ c) (Hinv : c ⟶ d) (Nat : d ⟶ e) (RH : e ⟶ c) (Ninv : c ⟶ b) (H : d ⟶ c)
    (h1 : Nat ≫ RH = H) (h2 : Hinv ≫ H = 𝟙 c) (h3 : N ≫ Ninv = 𝟙 b) :
    (A ≫ N ≫ Hinv) ≫ Nat ≫ RH ≫ Ninv = A := by
  simp only [Category.assoc, reassoc_of% h1, reassoc_of% h2, Category.id_comp, h3,
    Category.comp_id]

/-- The comparison representative along `a` is natural for restriction along `f : V ⟶ U`:
the identity-stage representative of the pseudonaturality cell of `D` along `a`, followed by the
restriction of the comparison representative at `x`, agrees with the comparison representative
at the restriction of `x`. -/
theorem restrict_compareHom {V U : C} (f : V ⟶ U) {i j : I} (a : i ⟶ j)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (compRep (ofHom j (((D.map ⟨a⟩).hom.naturality ⟨f.op⟩).hom.toNatTrans.app x))
        ((compareHomRep (J := J) (D := D) a x).restrict f)).Agree
      (compareHomRep a (((D.obj ⟨i⟩).val.map ⟨f.op⟩).toFunctor.obj x)) := by
  have hN : ((D.map ⟨a⟩).hom.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app x ≫
      ((D.map ⟨a⟩).hom.naturality (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).inv.toNatTrans.app x = 𝟙 _ := by
    have h := ((D.map ⟨a⟩).hom.naturalityObjIso
      (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩) x).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have hvu : ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj (((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x)) ≫
      ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj (((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x)) = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op V⟩).toNatTrans.app (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj (((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x))) (D.mapId ⟨j⟩).inv_hom_id
  have h1 := mapId_restrict (J := J) (D := D) f j (((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x)
  rw [compareHomRep_eq, compareHomRep_eq, restrict_eq]
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree (compRep t _) _)
    (ofHom_eq (J := J) (D := D) j (((D.map ⟨a⟩).hom.naturality ⟨f.op⟩).hom.toNatTrans.app x))).mpr ?_
  have h0 : 𝟙 j ≫ 𝟙 j = 𝟙 j ≫ 𝟙 j := rfl
  refine agree_trans (compRep_agree_compAt' (by exact h0)) ?_
  refine agree_trans (compAt_agree_lit _ _ _ _ _ _) ?_
  refine (agree_iff _ _).2 ⟨j, 𝟙 j, 𝟙 j, ?_, ?_, ?_⟩
  · show ((𝟙 j ≫ 𝟙 j) ≫ 𝟙 j) = 𝟙 j ≫ 𝟙 j
    exact Category.comp_id _
  · show ((a ≫ 𝟙 j) ≫ 𝟙 j) = a ≫ 𝟙 j
    exact Category.comp_id _
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    refine HEq.trans (heq_comp ?_ ?_ ?_ (past_id_heq _ _ _)
      ((eqToHom_comp_heq _ _).trans (past_id_heq _ _ _))) (heq_of_eq ?key)
    case key =>
      rw [restrictMor_clean]
      exact restrictCompare_aux _ _ _ _ _ _ _ h1 hvu hN
    all_goals first
      | rfl
      | exact obj_congr (Category.comp_id _) _
      | exact obj_congr (by simp) _
      | exact (obj_congr (by simp) _).trans rfl

/-- The equality transport between images under `D` of two equal arrows of `I`, as the
component of an equality of 1-morphisms of stacks. -/
private theorem map₂_app_eq {U : C} {i j : I} (z : (D.obj ⟨i⟩).val.obj ⟨op U⟩)
    {e₁ e₂ : i ⟶ j} (η : (⟨e₁⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨j⟩) ⟶ ⟨e₂⟩) (he : e₁ = e₂) :
    ((D.map₂ η).hom.as.app ⟨op U⟩).toNatTrans.app z =
      eqToHom (congrArg (fun e : i ⟶ j => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj z) he) := by
  subst he
  rw [Subsingleton.elim η (𝟙 _), CategoryTheory.PrelaxFunctor.map₂_id]
  rfl

/-- The composition comparison of `D` for `(𝟙 j, g)` at `z`: an equality transport, then the
image under `D g` of the inverse unit comparison. -/
private theorem mapComp_idLeft_hom_app {U : C} {j k : I} (g : j ⟶ k)
    (z : (D.obj ⟨j⟩).val.obj ⟨op U⟩) :
    ((D.mapComp ⟨𝟙 j⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app z =
      eqToHom (congrArg (fun e : j ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj z)
        (Category.id_comp g)) ≫
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app z) := by
  have h := congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app z)
    (D.mapComp_id_left_hom ⟨g⟩)
  have hv : ∀ {F G H : (D.obj ⟨j⟩) ⟶ (D.obj ⟨k⟩)} (α : F ⟶ G) (β : G ⟶ H),
      ((α ≫ β).hom.as.app ⟨op U⟩).toNatTrans.app z =
        ((α.hom.as.app ⟨op U⟩).toNatTrans.app z) ≫ ((β.hom.as.app ⟨op U⟩).toNatTrans.app z) := by
    intro F G H α β; rfl
  have hmap2 : ((D.map₂ (λ_ (⟨g⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).hom).hom.as.app
      ⟨op U⟩).toNatTrans.app z =
      eqToHom (congrArg (fun e : j ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj z)
        (Category.id_comp g)) :=
    map₂_app_eq z _ (Category.id_comp g)
  rw [hv, hv, hmap2] at h
  have hlu : (((λ_ (D.map ⟨g⟩)).inv).hom.as.app ⟨op U⟩).toNatTrans.app z = 𝟙 _ := rfl
  have hw : (((D.mapId ⟨j⟩).inv ▷ (D.map ⟨g⟩)).hom.as.app ⟨op U⟩).toNatTrans.app z =
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app z) := rfl
  rw [hlu, hw] at h
  exact h.trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The inverse composition comparison of `D` for `(𝟙 j, g)` at `z`: the image under `D g` of
the unit comparison, then an equality transport. -/
private theorem mapComp_idLeft_inv_app {U : C} {j k : I} (g : j ⟶ k)
    (z : (D.obj ⟨j⟩).val.obj ⟨op U⟩) :
    ((D.mapComp ⟨𝟙 j⟩ ⟨g⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app z =
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app z) ≫
      eqToHom (congrArg (fun e : j ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj z)
        (Category.id_comp g)).symm := by
  have h := congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app z)
    (D.mapComp_id_left_inv ⟨g⟩)
  have hv : ∀ {F G H : (D.obj ⟨j⟩) ⟶ (D.obj ⟨k⟩)} (α : F ⟶ G) (β : G ⟶ H),
      ((α ≫ β).hom.as.app ⟨op U⟩).toNatTrans.app z =
        ((α.hom.as.app ⟨op U⟩).toNatTrans.app z) ≫ ((β.hom.as.app ⟨op U⟩).toNatTrans.app z) := by
    intro F G H α β; rfl
  have hmap2 : ((D.map₂ (λ_ (⟨g⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨k⟩)).inv).hom.as.app
      ⟨op U⟩).toNatTrans.app z =
      eqToHom (congrArg (fun e : j ⟶ k => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj z)
        (Category.id_comp g)).symm :=
    map₂_app_eq z _ (Category.id_comp g).symm
  rw [hv, hv, hmap2] at h
  have hlu : (((λ_ (D.map ⟨g⟩)).hom).hom.as.app ⟨op U⟩).toNatTrans.app z = 𝟙 _ := rfl
  have hw : (((D.mapId ⟨j⟩).hom ▷ (D.map ⟨g⟩)).hom.as.app ⟨op U⟩).toNatTrans.app z =
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app z) := rfl
  rw [hlu, hw] at h
  exact h.trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- Cancellation of two inverse pairs around the image of a composite. -/
private theorem ofHomPast_aux {E : Type*} [Category E] {X0 X1 X2 Y1 Y2 Y0 : E}
    (e1 : X0 ⟶ X1) (a : X1 ⟶ X2) (b : X2 ⟶ X1) (M : X1 ⟶ Y1) (c : Y1 ⟶ Y2) (d : Y2 ⟶ Y1)
    (e2 : Y1 ⟶ Y0) (DM : X2 ⟶ Y2) (hab : a ≫ b = 𝟙 X1) (hcd : c ≫ d = 𝟙 Y1)
    (hM : DM = b ≫ M ≫ c) :
    (e1 ≫ a) ≫ DM ≫ (d ≫ e2) = e1 ≫ M ≫ e2 := by
  subst hM
  simp only [Category.assoc, reassoc_of% hab, reassoc_of% hcd, Category.id_comp]

/-- Transporting an identity-stage representative's morphism along `f` gives, up to
heterogeneous equality, the image of the underlying morphism under `D f`. -/
private theorem past_ofHom_heq {U : C} {i j : I} (f : i ⟶ j)
    {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y) :
    HEq (past (𝟙 i) (𝟙 i) f (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ φ ≫
        ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y))
      (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.map φ) := by
  have hcx : ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x) ≫
      ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) = 𝟙 _ :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x)
        (D.mapId ⟨i⟩).inv_hom_id)).trans (CategoryTheory.Functor.map_id _ _))
  have hcy : ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y) ≫
      ((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y) = 𝟙 _ :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y)
        (D.mapId ⟨i⟩).inv_hom_id)).trans (CategoryTheory.Functor.map_id _ _))
  rw [HodgeAtoms.commonStage_past_eq U, mapComp_idLeft_hom_app, mapComp_idLeft_inv_app]
  refine HEq.trans (heq_of_eq (ofHomPast_aux _ _ _ _ _ _ _ _ hcx hcy
    (Eq.trans (CategoryTheory.Functor.map_comp _ _ _)
      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ _ _))))) ?_
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Cancelling an inverse pair at the end of a composite. -/
private theorem natKey_aux {E : Type*} [Category E] {a b c d : E} (A : a ⟶ b) (B : b ⟶ c)
    (Hi : c ⟶ d) (H : d ⟶ c) (h : Hi ≫ H = 𝟙 c) : (A ≫ B ≫ Hi) ≫ H = A ≫ B := by
  simp only [Category.assoc, h, Category.comp_id]

/-- The comparison representatives along `f` are natural in the object. -/
theorem compareHom_natural {U : C} {i j : I} (f : i ⟶ j)
    {x x' : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ x') :
    (compRep (ofHom j (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.map φ))
        (compareHomRep (J := J) (D := D) f x')).Agree
      (compRep (compareHomRep f x) (ofHom i φ)) := by
  have hvu : ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x') ≫
      ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x') = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app
      (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x')) (D.mapId ⟨j⟩).inv_hom_id
  rw [compareHomRep_eq, compareHomRep_eq]
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree (compRep t _) _)
    (ofHom_eq (J := J) (D := D) j (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.map φ))).mpr ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree _ (compRep _ t))
    (ofHom_eq (J := J) (D := D) i φ)).mpr ?_
  have h0 : 𝟙 j ≫ 𝟙 j = 𝟙 j ≫ 𝟙 j := rfl
  have h1 : f ≫ 𝟙 j = 𝟙 i ≫ f := by rw [Category.comp_id, Category.id_comp]
  refine agree_trans (compRep_agree_compAt' (by exact h0)) ?_
  refine agree_trans (compAt_agree_lit _ _ _ _ _ _) ?_
  refine agree_trans ?_ (agree_symm (compRep_agree_compAt' (by exact h1)))
  refine agree_trans ?_ (agree_symm (compAt_agree_lit _ _ _ _ _ _))
  refine (agree_iff _ _).2 ⟨j, 𝟙 j, 𝟙 j, rfl, ?_, ?_⟩
  · show (f ≫ 𝟙 j) ≫ 𝟙 j = (𝟙 i ≫ f) ≫ 𝟙 j
    rw [h1]
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    refine HEq.trans (heq_comp ?_ ?_ ?_ (past_id_heq _ _ _)
      ((eqToHom_comp_heq _ _).trans (past_id_heq _ _ _)))
      (HEq.trans (heq_of_eq ?key) (HEq.symm (heq_comp ?_ ?_ ?_ (past_id_heq _ _ _)
        ((eqToHom_comp_heq _ _).trans (past_ofHom_heq _ _)))))
    case key =>
      exact natKey_aux _ _ _ _ hvu
    all_goals first
      | rfl
      | exact obj_congr (Category.comp_id _) _
      | exact obj_congr (Category.id_comp _) _
      | exact obj_congr (by simp) _
      | exact (obj_congr (by simp) _).trans rfl

/-- Cancelling an inverse pair after an equality transport. -/
private theorem idLeftPast_aux {E : Type*} [Category E] {X0 X1 X2 Y : E}
    (e : X0 ⟶ X1) (a : X1 ⟶ X2) (b : X2 ⟶ X1) (c : X1 ⟶ Y) (hab : a ≫ b = 𝟙 X1) :
    (e ≫ a) ≫ b ≫ c = e ≫ c := by
  simp only [Category.assoc, reassoc_of% hab]

/-- Cancelling two inverse pairs after a composite. -/
private theorem compKey_aux {E : Type*} [Category E] {a b c d : E} (H : a ⟶ b) (M : b ⟶ c)
    (Hi : c ⟶ d) (H2 : d ⟶ c) (Mi : c ⟶ b) (h1 : Hi ≫ H2 = 𝟙 c) (h2 : M ≫ Mi = 𝟙 b) :
    ((H ≫ M ≫ Hi) ≫ H2) ≫ Mi = H := by
  simp only [Category.assoc, reassoc_of% h1, Category.id_comp, h2, Category.comp_id]

/-- Transporting the unit comparison at `D f x` along `g` gives the inverse composition
comparison of `D` for `(f, g)`, up to heterogeneous equality. -/
private theorem past_mapId_heq {U : C} {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    HEq (past (𝟙 j) f g (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)))
      (((D.mapComp ⟨f⟩ ⟨g⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x) := by
  have hcz : ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
          (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) ≫
      ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.map
        (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
          (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) = 𝟙 _ :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app
          (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x))
        (D.mapId ⟨j⟩).inv_hom_id)).trans (CategoryTheory.Functor.map_id _ _))
  exact (heq_of_eq (((HodgeAtoms.commonStage_past_eq U (𝟙 j) f g _).trans (congrArg (· ≫ _)
    (mapComp_idLeft_hom_app g (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)))).trans
      (idLeftPast_aux _ _ _ _ hcz))).trans (eqToHom_comp_heq _ _)

/-- The comparison representative along a composite is the composite of the comparison
representatives with the composition comparison of `D`. -/
theorem compareHom_comp {U : C} {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (compareHomRep (J := J) (D := D) (f ≫ g) x).Agree
      (compRep
        (compRep (ofHom k (((D.mapComp ⟨f⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x))
          (compareHomRep g (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)))
        (compareHomRep f x)) := by
  have hMM : ((D.mapComp ⟨f⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
      ((D.mapComp ⟨f⟩ ⟨g⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) (D.mapComp ⟨f⟩ ⟨g⟩).hom_inv_id
  have hvu : ((D.mapId ⟨k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj
          (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) ≫
      ((D.mapId ⟨k⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app
        (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj
          (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app
      (((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj
        (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x))) (D.mapId ⟨k⟩).inv_hom_id
  have hpast := past_mapId_heq (J := J) (D := D) f g x
  rw [compareHomRep_eq, compareHomRep_eq, compareHomRep_eq]
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree _ (compRep (compRep t _) _))
    (ofHom_eq (J := J) (D := D) k
      (((D.mapComp ⟨f⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x))).mpr ?_
  have h0 : 𝟙 k ≫ 𝟙 k = 𝟙 k ≫ 𝟙 k := rfl
  have h1 : (g ≫ 𝟙 k) ≫ 𝟙 k = 𝟙 j ≫ g := by
    rw [Category.comp_id, Category.comp_id, Category.id_comp]
  refine agree_trans ?_ (agree_symm (compRep_agree_left_lit (by exact h0)))
  refine agree_trans ?_ (agree_symm (compRep_agree_compAt' (by exact h1)))
  refine agree_trans ?_ (agree_symm (compAt_agree_lit _ _ _ _ _ _))
  refine (agree_iff _ _).2 ⟨k, 𝟙 k, 𝟙 k, ?_, rfl, ?_⟩
  · show 𝟙 k ≫ 𝟙 k = ((𝟙 k ≫ 𝟙 k) ≫ 𝟙 k) ≫ 𝟙 k
    simp only [Category.comp_id]
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    refine HEq.symm (HEq.trans
      (heq_comp ?_ ?_ ?_
        ((past_id_heq _ _ _).trans (heq_comp ?_ ?_ ?_ (past_id_heq _ _ _)
          ((eqToHom_comp_heq _ _).trans (past_id_heq _ _ _))))
        ((eqToHom_comp_heq _ _).trans hpast))
      (heq_of_eq ?key))
    case key =>
      exact compKey_aux _ _ _ _ _ hvu hMM
    all_goals first
      | rfl
      | exact obj_congr (Category.comp_id _) _
      | exact obj_congr (Category.id_comp _) _
      | exact obj_congr (by simp) _
      | exact (obj_congr (by simp) _).trans rfl

/-- Every representative factors through its own stage: the inverse comparison
representative along its first arrow, the identity-stage representative of its morphism and
the comparison representative along its second arrow compose to it up to agreement. -/
theorem compare_factor_agree {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    (compRep (compareInvRep r.fi x) (compRep (ofHom r.k r.mor) (compareHomRep r.fj y))).Agree
      r := by
  have hx : ((D.mapId ⟨r.k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨r.fi⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫
      ((D.mapId ⟨r.k⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨r.fi⟩).hom.app ⟨op U⟩).toFunctor.obj x) = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨r.fi⟩).hom.app ⟨op U⟩).toFunctor.obj x)) (D.mapId ⟨r.k⟩).inv_hom_id
  have hy : ((D.mapId ⟨r.k⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨r.fj⟩).hom.app ⟨op U⟩).toFunctor.obj y) ≫
      ((D.mapId ⟨r.k⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨r.fj⟩).hom.app ⟨op U⟩).toFunctor.obj y) = 𝟙 _ :=
    congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app (((D.map ⟨r.fj⟩).hom.app ⟨op U⟩).toFunctor.obj y)) (D.mapId ⟨r.k⟩).inv_hom_id
  rw [compareInvRep_eq, compareHomRep_eq]
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree (compRep _ (compRep t _)) r)
    (ofHom_eq (J := J) (D := D) r.k r.mor)).mpr ?_
  have h0 : 𝟙 r.k ≫ 𝟙 r.k = 𝟙 r.k ≫ 𝟙 r.k := rfl
  refine agree_trans (compRep_agree_right_lit (by exact h0)) ?_
  have h1 : 𝟙 r.k ≫ 𝟙 r.k = (𝟙 r.k ≫ 𝟙 r.k) ≫ 𝟙 r.k := (Category.comp_id _).symm
  refine agree_trans (compRep_agree_compAt' (by exact h1)) ?_
  refine agree_trans (compAt_agree_lit _ _ _ _ _ _) ?_
  refine (agree_iff _ _).2 ⟨r.k, 𝟙 r.k, 𝟙 r.k, ?_, ?_, ?_⟩
  · show (r.fi ≫ 𝟙 r.k) ≫ 𝟙 r.k = r.fi ≫ 𝟙 r.k
    exact Category.comp_id _
  · show ((r.fj ≫ 𝟙 r.k) ≫ 𝟙 r.k) ≫ 𝟙 r.k = r.fj ≫ 𝟙 r.k
    exact (Category.comp_id _).trans (Category.comp_id _)
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    refine HEq.trans (heq_comp ?_ ?_ ?_ (past_id_heq _ _ _)
      ((eqToHom_comp_heq _ _).trans ((past_id_heq _ _ _).trans
        (heq_comp ?_ ?_ ?_ (past_id_heq _ _ _)
          ((eqToHom_comp_heq _ _).trans (past_id_heq _ _ _))))))
      (heq_of_eq (cancel_aux _ _ r.mor _ _ hx hy))
    all_goals first
      | rfl
      | exact obj_congr (Category.comp_id _) _
      | exact obj_congr (by simp) _
      | exact (obj_congr (by simp) _).trans rfl

/-- The cancellation behind naturality of restriction along an identity. -/
private theorem idNat_aux {E : Type*} [Category E] {a0 a1 a2 b0 b1 b2 : E}
    (Na : a0 ⟶ a1) (Rφ : a1 ⟶ b1) (Ninv : b1 ⟶ b0) (Db : b0 ⟶ b2) (Nb : b0 ⟶ b1)
    (eb : b1 ⟶ b2) (ea : a1 ⟶ a2) (φ : a2 ⟶ b2) (Dae : a0 ⟶ a2)
    (hy : Nb ≫ eb = Db) (hNN : Ninv ≫ Nb = 𝟙 b1) (hnat : Rφ ≫ eb = ea ≫ φ)
    (hx : Na ≫ ea = Dae) :
    (Na ≫ Rφ ≫ Ninv) ≫ Db = Dae ≫ φ := by
  rw [← hy, ← hx]
  simp only [Category.assoc, reassoc_of% hNN, Category.id_comp, hnat]

/-- Restriction along the identity of `U` is identified with the identity by the unit
comparisons of the stacks, naturally in the representative. -/
theorem restrict_id_natural {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    (compRep (r.restrict (𝟙 U))
        (ofHom j (((D.obj ⟨j⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app y))).Agree
      (compRep (ofHom i (((D.obj ⟨i⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app x)) r) := by
  have hx := Pseudofunctor.StrongTrans.whiskerLeft_naturality_id_app
    (D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom (a := ⟨op U⟩) (𝟙 _) x
  have hy := Pseudofunctor.StrongTrans.whiskerLeft_naturality_id_app
    (D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom (a := ⟨op U⟩) (𝟙 _) y
  have hnat := ((D.obj ⟨r.k⟩).val.mapId ⟨op U⟩).hom.toNatTrans.naturality r.mor
  have hNN : ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
        (⟨(𝟙 U).op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op U⟩)).inv.toNatTrans.app y ≫
      ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
        (⟨(𝟙 U).op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op U⟩)).hom.toNatTrans.app y = 𝟙 _ := by
    have h := ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturalityObjIso
      (⟨(𝟙 U).op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op U⟩) y).inv_hom_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  rw [restrict_eq]
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree (compRep _ t) _)
    (ofHom_eq (J := J) (D := D) j (((D.obj ⟨j⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app y))).mpr ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree _ (compRep t _))
    (ofHom_eq (J := J) (D := D) i (((D.obj ⟨i⟩).val.mapId ⟨op U⟩).hom.toNatTrans.app x))).mpr ?_
  have h0 : r.fj ≫ 𝟙 r.k = 𝟙 j ≫ r.fj := by rw [Category.comp_id, Category.id_comp]
  have h1 : 𝟙 i ≫ r.fi = r.fi ≫ 𝟙 r.k := by rw [Category.comp_id, Category.id_comp]
  refine agree_trans (compRep_agree_compAt' (by exact h0)) ?_
  refine agree_trans (compAt_agree_lit _ _ _ _ _ _) ?_
  refine agree_trans ?_ (agree_symm (compRep_agree_compAt' (by exact h1)))
  refine agree_trans ?_ (agree_symm (compAt_agree_lit _ _ _ _ _ _))
  refine (agree_iff _ _).2 ⟨r.k, 𝟙 r.k, 𝟙 r.k, ?_, ?_, ?_⟩
  · show (r.fi ≫ 𝟙 r.k) ≫ 𝟙 r.k = (𝟙 i ≫ r.fi) ≫ 𝟙 r.k
    simp only [Category.comp_id, Category.id_comp]
  · show (𝟙 j ≫ r.fj) ≫ 𝟙 r.k = (r.fj ≫ 𝟙 r.k) ≫ 𝟙 r.k
    simp only [Category.comp_id, Category.id_comp]
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    refine HEq.trans (heq_comp ?_ ?_ ?_ (past_id_heq _ _ _)
      ((eqToHom_comp_heq _ _).trans (past_ofHom_heq _ _)))
      (HEq.trans (heq_of_eq ?key) (HEq.symm (heq_comp ?_ ?_ ?_ (past_ofHom_heq _ _)
        ((eqToHom_comp_heq _ _).trans (past_id_heq _ _ _)))))
    case key =>
      rw [restrictMor_clean]
      exact idNat_aux _ _ _ _ _ _ _ _ _ hy hNN hnat hx
    all_goals first
      | rfl
      | exact obj_congr (Category.comp_id _) _
      | exact obj_congr (Category.id_comp _) _
      | exact obj_congr (by simp) _
      | exact (obj_congr (by simp) _).trans rfl

/-- The cancellation behind naturality of restriction along a composite. -/
private theorem compNat_aux {E : Type*} [Category E]
    {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : E}
    (A : a0 ⟶ a1) (Rφ : a1 ⟶ b1) (Bi : b1 ⟶ b0) (Dc : b0 ⟶ b4)
    (Da : a0 ⟶ a4) (Ga : a4 ⟶ a3) (RFa : a3 ⟶ a2) (RRφ : a2 ⟶ b2) (RFbi : b2 ⟶ b3)
    (Gbi : b3 ⟶ b4) (RM : a3 ⟶ b3)
    (ca : a1 ⟶ a2) (cb : b1 ⟶ b2) (B : b0 ⟶ b1) (Gb : b4 ⟶ b3) (RFb : b3 ⟶ b2)
    (ha : A ≫ ca = Da ≫ Ga ≫ RFa) (hb : B ≫ cb = Dc ≫ Gb ≫ RFb)
    (hnat : Rφ ≫ cb = ca ≫ RRφ) (hBi : Bi ≫ B = 𝟙 b1) (hRF : RFb ≫ RFbi = 𝟙 b3)
    (hG : Gb ≫ Gbi = 𝟙 b4) (hM : RM = RFa ≫ RRφ ≫ RFbi) :
    (A ≫ Rφ ≫ Bi) ≫ Dc = Da ≫ Ga ≫ RM ≫ Gbi := by
  have hDc : Dc = B ≫ cb ≫ RFbi ≫ Gbi := by
    simp only [reassoc_of% hb, reassoc_of% hRF, Category.id_comp, hG, Category.comp_id]
  subst hM
  rw [hDc]
  simp only [Category.assoc, reassoc_of% hBi, Category.id_comp, reassoc_of% hnat,
    reassoc_of% ha]

/-- Restriction along a composite is identified with the iterated restriction by the
composition comparisons of the stacks, naturally in the representative. -/
theorem restrict_comp_natural {W V U : C} (g : W ⟶ V) (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    (compRep (r.restrict (g ≫ f))
        (ofHom j (((D.obj ⟨j⟩).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom.toNatTrans.app y))).Agree
      (compRep (ofHom i (((D.obj ⟨i⟩).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom.toNatTrans.app x))
        ((r.restrict f).restrict g)) := by
  have ha := Pseudofunctor.StrongTrans.whiskerLeft_naturality_comp_app
    (D.map (⟨r.fi⟩ : (⟨i⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom (𝟙 _)
    (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)
    (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩) x
  have hb := Pseudofunctor.StrongTrans.whiskerLeft_naturality_comp_app
    (D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom (𝟙 _)
    (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)
    (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩) y
  have hnat := ((D.obj ⟨r.k⟩).val.mapComp
    (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)
    (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩)).hom.toNatTrans.naturality r.mor
  have hBi : ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
        (⟨(g ≫ f).op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩)).inv.toNatTrans.app y ≫
      ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
        (⟨(g ≫ f).op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩)).hom.toNatTrans.app y =
        𝟙 _ := by
    have h := ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturalityObjIso
      (⟨(g ≫ f).op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩) y).inv_hom_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have hNf : ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
        (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app y ≫
      ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
        (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).inv.toNatTrans.app y = 𝟙 _ := by
    have h := ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturalityObjIso
      (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩) y).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  have hRF : ((D.obj ⟨r.k⟩).val.map (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩)).toFunctor.map
        (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
          (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).hom.toNatTrans.app y) ≫
      ((D.obj ⟨r.k⟩).val.map (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩)).toFunctor.map
        (((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
          (⟨f.op⟩ : (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op V⟩)).inv.toNatTrans.app y) = 𝟙 _ :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ hNf).trans (CategoryTheory.Functor.map_id _ _))
  have hG : ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
        (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩)).hom.toNatTrans.app
          (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) ≫
      ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturality
        (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩)).inv.toNatTrans.app
          (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y) = 𝟙 _ := by
    have h := ((D.map (⟨r.fj⟩ : (⟨j⟩ : LocallyDiscrete I) ⟶ ⟨r.k⟩)).hom.naturalityObjIso
      (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete Cᵒᵖ) ⟶ ⟨op W⟩)
        (((D.obj ⟨j⟩).val.map ⟨f.op⟩).toFunctor.obj y)).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_inv] at h
    exact h
  rw [restrict_eq f r, restrict_eq g, restrict_eq (g ≫ f) r]
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree (compRep _ t) _)
    (ofHom_eq (J := J) (D := D) j
      (((D.obj ⟨j⟩).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom.toNatTrans.app y))).mpr ?_
  refine (congrArg (fun t => ObjectwiseBicolimitHomRep.Agree _ (compRep t _))
    (ofHom_eq (J := J) (D := D) i
      (((D.obj ⟨i⟩).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom.toNatTrans.app x))).mpr ?_
  have h0 : r.fj ≫ 𝟙 r.k = 𝟙 j ≫ r.fj := by rw [Category.comp_id, Category.id_comp]
  have h1 : 𝟙 i ≫ r.fi = r.fi ≫ 𝟙 r.k := by rw [Category.comp_id, Category.id_comp]
  refine agree_trans (compRep_agree_compAt' (by exact h0)) ?_
  refine agree_trans (compAt_agree_lit _ _ _ _ _ _) ?_
  refine agree_trans ?_ (agree_symm (compRep_agree_compAt' (by exact h1)))
  refine agree_trans ?_ (agree_symm (compAt_agree_lit _ _ _ _ _ _))
  refine (agree_iff _ _).2 ⟨r.k, 𝟙 r.k, 𝟙 r.k, ?_, ?_, ?_⟩
  · show (r.fi ≫ 𝟙 r.k) ≫ 𝟙 r.k = (𝟙 i ≫ r.fi) ≫ 𝟙 r.k
    simp only [Category.comp_id, Category.id_comp]
  · show (𝟙 j ≫ r.fj) ≫ 𝟙 r.k = (r.fj ≫ 𝟙 r.k) ≫ 𝟙 r.k
    simp only [Category.comp_id, Category.id_comp]
  · refine (past_id_heq _ _ _).trans (HEq.trans ?_ (past_id_heq _ _ _).symm)
    refine HEq.trans (heq_comp ?_ ?_ ?_ (past_id_heq _ _ _)
      ((eqToHom_comp_heq _ _).trans (past_ofHom_heq _ _)))
      (HEq.trans (heq_of_eq ?key) (HEq.symm (heq_comp ?_ ?_ ?_ (past_ofHom_heq _ _)
        ((eqToHom_comp_heq _ _).trans (past_id_heq _ _ _)))))
    case key =>
      rw [restrictMor_clean (g ≫ f) r, restrictMor_clean g]
      exact compNat_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hnat hBi hRF hG
        (Eq.trans (congrArg _ (restrictMor_clean f r))
          (Eq.trans (CategoryTheory.Functor.map_comp _ _ _)
            (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ _ _))))
    all_goals first
      | rfl
      | exact obj_congr (Category.comp_id _) _
      | exact obj_congr (Category.id_comp _) _
      | exact obj_congr (by simp) _
      | exact (obj_congr (by simp) _).trans rfl

/-- Every representative has an inverse up to agreement (the stacks take values in
groupoids). -/
theorem exists_inverse {U : C} {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    ∃ s : ObjectwiseBicolimitHomRep J D U j i y x,
      (compRep r s).Agree (ofHom i (𝟙 x)) ∧ (compRep s r).Agree (ofHom j (𝟙 y)) := by
  have : IsGroupoid ((D.obj ⟨r.k⟩).val.obj ⟨op U⟩) := (D.obj ⟨r.k⟩).2.1 (op U)
  have hinvx : ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ 𝟙 x ≫
      ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
    (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) (D.mapId ⟨i⟩).hom_inv_id)
  have hinvy : ((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫ 𝟙 y ≫
      ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y = 𝟙 _ :=
    (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app y) (D.mapId ⟨j⟩).hom_inv_id)
  refine ⟨⟨r.k, r.fj, r.fi, inv r.mor⟩, ?_, ?_⟩
  · refine (congrArg (ObjectwiseBicolimitHomRep.Agree _)
      (ofHom_eq (J := J) (D := D) i (𝟙 x))).mpr ?_
    have h0 : r.fj ≫ 𝟙 r.k = r.fj ≫ 𝟙 r.k := rfl
    refine agree_trans (compRep_agree_compAt r _ r.k (𝟙 r.k) (𝟙 r.k) h0) ?_
    refine agree_trans (compAt_agree_lit _ _ _ _ _ _) ?_
    refine (agree_iff _ _).2 ⟨r.k, 𝟙 r.k, r.fi, ?_, ?_, ?_⟩
    · exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · have hc : past r.fi r.fj (𝟙 r.k) r.mor ≫ eqToHom (obj_congr h0 y) ≫
          past r.fj r.fi (𝟙 r.k) (inv r.mor) = 𝟙 _ := by
        rw [eqToHom_refl, Category.id_comp (past r.fj r.fi (𝟙 r.k) (inv r.mor))]
        exact Eq.trans (past_comp r.fi r.fj r.fi (𝟙 r.k) _ _).symm
          (Eq.trans (congrArg (past r.fi r.fi (𝟙 r.k)) (IsIso.hom_inv_id r.mor))
            (past_id_mor r.fi (𝟙 r.k) x))
      have hR : past (𝟙 i) (𝟙 i) r.fi (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ 𝟙 x ≫
          ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x) = 𝟙 _ :=
        (congrArg (past (𝟙 i) (𝟙 i) r.fi) hinvx).trans (past_id_mor _ _ _)
      refine (past_id_heq _ _ _).trans ?_
      refine (heq_of_eq hc).trans ?_
      refine HEq.trans ?_ (heq_of_eq hR).symm
      exact Stacks.CategoryTheory.Functor.heq_id_of_eq (obj_congr ((Category.comp_id _).trans (Category.id_comp _).symm) x)
  · refine (congrArg (ObjectwiseBicolimitHomRep.Agree _)
      (ofHom_eq (J := J) (D := D) j (𝟙 y))).mpr ?_
    have h0 : r.fi ≫ 𝟙 r.k = r.fi ≫ 𝟙 r.k := rfl
    refine agree_trans (compRep_agree_compAt _ r r.k (𝟙 r.k) (𝟙 r.k) h0) ?_
    refine agree_trans (compAt_agree_lit _ _ _ _ _ _) ?_
    refine (agree_iff _ _).2 ⟨r.k, 𝟙 r.k, r.fj, ?_, ?_, ?_⟩
    · exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · have hc : past r.fj r.fi (𝟙 r.k) (inv r.mor) ≫ eqToHom (obj_congr h0 x) ≫
          past r.fi r.fj (𝟙 r.k) r.mor = 𝟙 _ := by
        rw [eqToHom_refl, Category.id_comp (past r.fi r.fj (𝟙 r.k) r.mor)]
        exact Eq.trans (past_comp r.fj r.fi r.fj (𝟙 r.k) _ _).symm
          (Eq.trans (congrArg (past r.fj r.fj (𝟙 r.k)) (IsIso.inv_hom_id r.mor))
            (past_id_mor r.fj (𝟙 r.k) y))
      have hR : past (𝟙 j) (𝟙 j) r.fj (((D.mapId ⟨j⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y ≫ 𝟙 y ≫
          ((D.mapId ⟨j⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y) = 𝟙 _ :=
        (congrArg (past (𝟙 j) (𝟙 j) r.fj) hinvy).trans (past_id_mor _ _ _)
      refine (past_id_heq _ _ _).trans ?_
      refine (heq_of_eq hc).trans ?_
      refine HEq.trans ?_ (heq_of_eq hR).symm
      exact Stacks.CategoryTheory.Functor.heq_id_of_eq (obj_congr ((Category.comp_id _).trans (Category.id_comp _).symm) y)

end Filtered

end HodgeAtoms.ObjectwiseBicolimitHomRep

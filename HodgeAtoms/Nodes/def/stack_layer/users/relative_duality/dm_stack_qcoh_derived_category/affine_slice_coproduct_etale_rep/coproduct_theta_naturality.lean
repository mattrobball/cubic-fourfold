module

public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Naturality of `θ` under restriction of test schemes. Given a natural family of
isomorphisms `α : a(x) ≅ c(ψ x)`, the isomorphism `θ` composes the inverse of `α`
with the isomorphism coordinate of the representing space for `a ×_X h_T`. -/
theorem coproduct_theta_naturality {S Bs T : Scheme.{u}} {X : SchPseudofunctor.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X)
    (c : (schemeStack Bs).toSchPseudofunctor.StrongTrans X) (ψ : S ⟶ Bs)
    (α : ∀ (b : Scheme.{u}ᵒᵖ) (x : (yoneda.obj S).obj b),
      (a.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (c.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((yoneda.map ψ).app b x))))
    (hα : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (x : (yoneda.obj S).obj b),
      (a.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.map w.toLoc).toFunctor.map (α b x).hom =
        (α b' ((yoneda.obj S).map w x)).hom ≫
          (c.app ⟨b'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply (yoneda.map ψ) w x⟩ :
              (ULift.up (Discrete.mk ((yoneda.map ψ).app b' ((yoneda.obj S).map w x)))) ⟶
                (ULift.up (Discrete.mk ((yoneda.obj Bs).map w ((yoneda.map ψ).app b x))))) ≫
          (c.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((yoneda.map ψ).app b x))))
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X)
    (RU : SpaceRep a t)
    (k : RU.space ⟶ yoneda.obj Bs)
    (hk : ∀ (b : Scheme.{u}ᵒᵖ) (z : RU.space.obj b),
      k.app b z =
        (yoneda.map ψ).app b
          (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst))
    (θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : RU.space.obj b),
      (c.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (k.app b z))) ≅
        (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (RU.toBase.app b z))))
    (hθeq : ∀ (b : Scheme.{u}ᵒᵖ) (z : RU.space.obj b),
      θ b z =
        cast (congrArg (fun p =>
            (c.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
              (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (RU.toBase.app b z))))
            ((hk b z).symm))
          ((α b (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst)).symm ≪≫
            ((RU.equiv b).obj (ULift.up (Discrete.mk z))).iso)) :
    ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (z : RU.space.obj b),
      ((c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (k.app b z))) ≫
          (X.map w.toLoc).toFunctor.map (θ b z).hom ≫
            (t.naturality w.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk (RU.toBase.app b z)))) ≫
        (t.app ⟨b'⟩).toFunctor.map
          (homOfEq (yoneda.obj T) (T := b'.unop)
            (M := ULift.up (Discrete.mk ((yoneda.obj T).map w (RU.toBase.app b z))))
            (N := ULift.up (Discrete.mk (RU.toBase.app b' (RU.space.map w z))))
            (NatTrans.naturality_apply RU.toBase w z).symm) =
      (c.app ⟨b'⟩).toFunctor.map
          (homOfEq (yoneda.obj Bs) (T := b'.unop)
            (M := ULift.up (Discrete.mk ((yoneda.obj Bs).map w (k.app b z))))
            (N := ULift.up (Discrete.mk (k.app b' (RU.space.map w z))))
            (NatTrans.naturality_apply k w z).symm) ≫
        (θ b' (RU.space.map w z)).hom := by
  intro b b' w z
  -- morphisms in the discrete fibres are unique
  have hsubA : ∀ {b : Scheme.{u}ᵒᵖ} {M N : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (f g : M ⟶ N), f = g := fun {b} {_} {_} f g =>
    (@IsDiscrete.subsingleton _ _
      (TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ ⟨b⟩) _ _).elim f g
  have hsubB : ∀ {b : Scheme.{u}ᵒᵖ} {M N : (schemeStack Bs).toSchPseudofunctor.obj ⟨b⟩}
      (f g : M ⟶ N), f = g := fun {b} {_} {_} f g =>
    (@IsDiscrete.subsingleton _ _
      (TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ ⟨b⟩) _ _).elim f g
  have hsubT : ∀ {b : Scheme.{u}ᵒᵖ} {M N : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩}
      (f g : M ⟶ N), f = g := fun {b} {_} {_} f g =>
    (@IsDiscrete.subsingleton _ _
      (TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ ⟨b⟩) _ _).elim f g
  -- `θ` in terms of `α` and the isomorphism coordinate
  have castL : ∀ (b : Scheme.{u}ᵒᵖ) (Y : X.obj ⟨b⟩) (p q : (yoneda.obj Bs).obj b) (h : q = p)
      (I : (c.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅ Y),
      (cast (congrArg (fun p => (c.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅ Y)
          h.symm) I).hom =
        (c.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj Bs) (T := b.unop)
          (M := ULift.up (Discrete.mk q)) (N := ULift.up (Discrete.mk p)) h) ≫ I.hom := by
    intro b Y p q h I
    subst h
    have h1 : (c.app ⟨b⟩).toFunctor.map (homOfEq (yoneda.obj Bs) (T := b.unop)
        (M := ULift.up (Discrete.mk q)) (N := ULift.up (Discrete.mk q)) rfl) = 𝟙 _ :=
      (congrArg (c.app ⟨b⟩).toFunctor.map (hsubB _
        (𝟙 (ULift.up (Discrete.mk q) : (schemeStack Bs).toSchPseudofunctor.obj ⟨b⟩)))).trans
        ((c.app ⟨b⟩).toFunctor.map_id _)
    rw [h1, Category.id_comp]
    rfl
  have hθh : ∀ (b : Scheme.{u}ᵒᵖ) (z : RU.space.obj b),
      (θ b z).hom =
        (c.app ⟨b⟩).toFunctor.map
            (homOfEq (yoneda.obj Bs) (T := b.unop)
              (M := ULift.up (Discrete.mk (k.app b z)))
              (N := ULift.up (Discrete.mk ((yoneda.map ψ).app b
                (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst))))
              (hk b z)) ≫
          (α b (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst)).inv ≫
          ((RU.equiv b).obj (ULift.up (Discrete.mk z))).iso.hom := by
    intro b z
    rw [hθeq b z, castL _ _ _ _ (hk b z)]
    rfl
  -- transport of `α` along a morphism of the discrete fibre of `A`
  have hαT : ∀ (x₁ x₂ : (yoneda.obj S).obj b')
      (f : (ULift.up (Discrete.mk x₁) : (schemeStack S).toSchPseudofunctor.obj ⟨b'⟩) ⟶
        ULift.up (Discrete.mk x₂)),
      (a.app ⟨b'⟩).toFunctor.map f ≫ (α b' x₂).hom =
        (α b' x₁).hom ≫ (c.app ⟨b'⟩).toFunctor.map
          (homOfEq (yoneda.obj Bs) (T := b'.unop)
            (M := ULift.up (Discrete.mk ((yoneda.map ψ).app b' x₁)))
            (N := ULift.up (Discrete.mk ((yoneda.map ψ).app b' x₂)))
            (congrArg ((yoneda.map ψ).app b') (hom_eq (yoneda.obj S) (T := b'.unop) f))) := by
    intro x₁ x₂ f
    have e : x₁ = x₂ := hom_eq (yoneda.obj S) (T := b'.unop) f
    subst e
    have h1 : (a.app ⟨b'⟩).toFunctor.map f = 𝟙 _ :=
      (congrArg (a.app ⟨b'⟩).toFunctor.map (hsubA f
        (𝟙 (ULift.up (Discrete.mk x₁) : (schemeStack S).toSchPseudofunctor.obj ⟨b'⟩)))).trans
        ((a.app ⟨b'⟩).toFunctor.map_id _)
    have h2 : (c.app ⟨b'⟩).toFunctor.map
        (homOfEq (yoneda.obj Bs) (T := b'.unop)
          (M := ULift.up (Discrete.mk ((yoneda.map ψ).app b' x₁)))
          (N := ULift.up (Discrete.mk ((yoneda.map ψ).app b' x₁)))
          (congrArg ((yoneda.map ψ).app b') (hom_eq (yoneda.obj S) (T := b'.unop) f))) = 𝟙 _ :=
      (congrArg (c.app ⟨b'⟩).toFunctor.map (hsubB _
        (𝟙 (ULift.up (Discrete.mk ((yoneda.map ψ).app b' x₁)) :
          (schemeStack Bs).toSchPseudofunctor.obj ⟨b'⟩)))).trans
        ((c.app ⟨b'⟩).toFunctor.map_id _)
    rw [h1, h2, Category.id_comp, Category.comp_id]
  -- reassociation in the fibre over `b'`
  have as4 : ∀ {P0 P1 P2 P3 P4 P5 : X.obj ⟨b'⟩} (f1 : P0 ⟶ P1) (f2 : P1 ⟶ P2)
      (f3 : P2 ⟶ P3) (f4 : P3 ⟶ P4) (r : P4 ⟶ P5),
      (f1 ≫ f2 ≫ f3 ≫ f4) ≫ r = f1 ≫ f2 ≫ f3 ≫ f4 ≫ r := by
    intros; simp only [Category.assoc]
  have as5 : ∀ {P0 P1 P2 P3 P4 P5 P6 : X.obj ⟨b'⟩} (f1 : P0 ⟶ P1) (f2 : P1 ⟶ P2)
      (f3 : P2 ⟶ P3) (f4 : P3 ⟶ P4) (f5 : P4 ⟶ P5) (r : P5 ⟶ P6),
      (f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5) ≫ r = f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ r := by
    intros; simp only [Category.assoc]
  -- the restriction morphism of the representation at `z`
  have E : (RU.equiv b').obj (ULift.up (Discrete.mk (RU.space.map w z))) ⟶
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj
        ((RU.equiv b).obj (ULift.up (Discrete.mk z))) :=
    ((RU.naturality w).app (ULift.up (Discrete.mk z))).hom
  have hP'iso : ((RU.equiv b').obj (ULift.up (Discrete.mk (RU.space.map w z)))).iso.hom =
      (a.app ⟨b'⟩).toFunctor.map E.fst ≫
        (a.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk
          (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst))) ≫
        (X.map w.toLoc).toFunctor.map ((RU.equiv b).obj (ULift.up (Discrete.mk z))).iso.hom ≫
        (t.naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((RU.toBase).app b z))) ≫
        (t.app ⟨b'⟩).toFunctor.map
          (homOfEq (yoneda.obj T) (T := b'.unop)
            (M := ULift.up (Discrete.mk ((yoneda.obj T).map w ((RU.toBase).app b z))))
            (N := ULift.up (Discrete.mk ((RU.toBase).app b' (RU.space.map w z))))
            (NatTrans.naturality_apply RU.toBase w z).symm) := by
    have gen : ∀ (h : ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj
          ((RU.equiv b).obj (ULift.up (Discrete.mk z))).snd ⟶
          ((RU.equiv b').obj (ULift.up (Discrete.mk (RU.space.map w z)))).snd),
        ((RU.equiv b').obj (ULift.up (Discrete.mk (RU.space.map w z)))).iso.hom =
          (a.app ⟨b'⟩).toFunctor.map E.fst ≫
            (a.naturality w.toLoc).hom.toNatTrans.app
              ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst ≫
            (X.map w.toLoc).toFunctor.map ((RU.equiv b).obj (ULift.up (Discrete.mk z))).iso.hom ≫
            (t.naturality w.toLoc).inv.toNatTrans.app
              ((RU.equiv b).obj (ULift.up (Discrete.mk z))).snd ≫
            (t.app ⟨b'⟩).toFunctor.map h := by
      intro h
      have hs : (t.app ⟨b'⟩).toFunctor.map E.snd ≫ (t.app ⟨b'⟩).toFunctor.map h =
          𝟙 _ :=
        ((t.app ⟨b'⟩).toFunctor.map_comp E.snd h).symm.trans
          ((congrArg (t.app ⟨b'⟩).toFunctor.map (hsubT (E.snd ≫ h) (𝟙 _))).trans
            ((t.app ⟨b'⟩).toFunctor.map_id _))
      have hw := E.w
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso,
        TauCeti.Stack.twoFiberProduct.mapIso_hom] at hw
      rw [← Category.comp_id ((RU.equiv b').obj
        (ULift.up (Discrete.mk (RU.space.map w z)))).iso.hom, ← hs, ← Category.assoc, ← hw]
      exact as4 _ _ _ _ _
    exact gen _
  have key :
      (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (k.app b z))) ≫
        (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map
            (homOfEq (yoneda.obj Bs) (T := b.unop)
              (M := ULift.up (Discrete.mk (k.app b z)))
              (N := ULift.up (Discrete.mk ((yoneda.map ψ).app b
                (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst))))
              (hk b z))) ≫
        (X.map w.toLoc).toFunctor.map
          (α b (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst)).inv =
      (c.app ⟨b'⟩).toFunctor.map
          (homOfEq (yoneda.obj Bs) (T := b'.unop)
            (M := ULift.up (Discrete.mk ((yoneda.obj Bs).map w (k.app b z))))
            (N := ULift.up (Discrete.mk (k.app b' (RU.space.map w z))))
            (NatTrans.naturality_apply k w z).symm) ≫
        (c.app ⟨b'⟩).toFunctor.map
            (homOfEq (yoneda.obj Bs) (T := b'.unop)
              (M := ULift.up (Discrete.mk (k.app b' (RU.space.map w z))))
              (N := ULift.up (Discrete.mk ((yoneda.map ψ).app b'
                (pt (yoneda.obj S) (T := b'.unop)
                  ((RU.equiv b').obj (ULift.up (Discrete.mk (RU.space.map w z)))).fst))))
              (hk b' (RU.space.map w z))) ≫
        (α b' (pt (yoneda.obj S) (T := b'.unop)
          ((RU.equiv b').obj (ULift.up (Discrete.mk (RU.space.map w z)))).fst)).inv ≫
        (a.app ⟨b'⟩).toFunctor.map E.fst ≫
        (a.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk
          (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst))) := by
    have abs : ∀ {O1 O2 O3 O4 Q1 Q2 Q3 Q4 R1 R2 : X.obj ⟨b'⟩}
        (f1 : O1 ⟶ O2) (f2 : O2 ⟶ O3) (f3 : O3 ⟶ O4) (eh : O4 ⟶ O3)
        (g1 : O1 ⟶ Q1) (g2 : Q1 ⟶ Q2) (g3 : Q2 ⟶ Q3) (ιh : Q3 ⟶ Q2) (g4 : Q3 ⟶ Q4)
        (g5 : Q4 ⟶ O4) (iw : Q4 ⟶ R1) (m1 : R1 ⟶ R2) (n : R2 ⟶ O3) (tr : Q2 ⟶ R1)
        (d : O1 ⟶ R2),
        f1 ≫ f2 = d ≫ n → g5 ≫ eh = iw ≫ m1 ≫ n → g4 ≫ iw = ιh ≫ tr →
        g1 ≫ g2 ≫ tr ≫ m1 = d → eh ≫ f3 = 𝟙 _ → g3 ≫ ιh = 𝟙 _ →
        f1 ≫ f2 ≫ f3 = g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 := by
      intro O1 O2 O3 O4 Q1 Q2 Q3 Q4 R1 R2 f1 f2 f3 eh g1 g2 g3 ιh g4 g5 iw m1 n tr d
        hnat hα hαT hc h_e h_ι
      have h5 : g5 = iw ≫ m1 ≫ n ≫ f3 := by
        calc g5 = g5 ≫ eh ≫ f3 := by rw [h_e, Category.comp_id]
          _ = iw ≫ m1 ≫ n ≫ f3 := by rw [reassoc_of% hα]
      rw [h5, reassoc_of% hαT, reassoc_of% h_ι, reassoc_of% hc, reassoc_of% hnat]
    have hcgen : ∀ {M1 M2 M3 M4 M5 : (schemeStack Bs).toSchPseudofunctor.obj ⟨b'⟩}
        (p1 : M1 ⟶ M2) (p2 : M2 ⟶ M3) (p3 : M3 ⟶ M4) (p4 : M4 ⟶ M5) (q : M1 ⟶ M5),
        (c.app ⟨b'⟩).toFunctor.map p1 ≫ (c.app ⟨b'⟩).toFunctor.map p2 ≫
          (c.app ⟨b'⟩).toFunctor.map p3 ≫ (c.app ⟨b'⟩).toFunctor.map p4 =
          (c.app ⟨b'⟩).toFunctor.map q := by
      intro M1 M2 M3 M4 M5 p1 p2 p3 p4 q
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hsubB (_ ≫ _) q]
    have h_e : (X.map w.toLoc).toFunctor.map
          (α b (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst)).hom ≫
        (X.map w.toLoc).toFunctor.map
          (α b (pt (yoneda.obj S) (T := b.unop) ((RU.equiv b).obj (ULift.up (Discrete.mk z))).fst)).inv =
        𝟙 _ := Iso.hom_inv_id_map _ _
    exact abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((c.naturality w.toLoc).hom.toNatTrans.naturality _).symm
      (hα w _) (hαT _ _ E.fst) (hcgen _ _ _ _ _) h_e (Iso.inv_hom_id _)
  rw [hθh b z, hθh b' (RU.space.map w z), hP'iso]
  erw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% key]
  exact as5 _ _ _ _ _ _

end HodgeAtoms.Stack

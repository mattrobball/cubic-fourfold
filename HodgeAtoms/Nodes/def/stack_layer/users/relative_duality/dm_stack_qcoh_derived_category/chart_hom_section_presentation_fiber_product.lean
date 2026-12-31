module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space
public import HodgeAtoms.Nodes.def.stack_layer.representation_projection
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem hchain_aux {X : SchPseudofunctor.{u}} {A B : AlgSpace.{u}}
    (c : (ofAlgSpace B).toSchPseudofunctor ⟶ X) (φ : A ⟶ B) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
    (hcond : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z) =
        (homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)) :
    ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
        (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫
        (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) ≫
        ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) =
      (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b'
            ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))))
          ((congrArg (φ.hom.app b') ((NatTrans.naturality_apply
              (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)).trans
            ((hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)).trans
              (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply
                (pullback.snd φ.hom (homOfStrongTrans t)) w z))))) := by
    rintro b b' w z
    have hnat : (c.app ⟨b'⟩).toFunctor.map (((ofAlgSpace B).toSchPseudofunctor.map w.toLoc).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) ≫ (c.naturality w.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) = (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) := by
      exact (c.naturality w.toLoc).hom.toNatTrans.naturality (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))
    have hcomp : ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) = (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ (c.naturality w.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) := Pseudofunctor.StrongTrans.comp_naturality_hom_app t c w.toLoc (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))
    have h4 : (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((c.naturality w.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) = 𝟙 _ := (Category.assoc (f := (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (g := (c.naturality w.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (h := ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))).symm.trans (((congrArg (fun y => y ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) hcomp).symm).trans (Cat.Hom.hom_inv_id_toNatTrans_app ((t ≫ c).naturality w.toLoc) (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))))
    have h5 : (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality w.toLoc) (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))), CategoryTheory.Functor.map_id]
    have h9 : (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality w.toLoc) (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))), CategoryTheory.Functor.map_id]
    have h7 : (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((c.naturality w.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) = (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) := h4.trans h5.symm
    have h8 : (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((c.naturality w.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) = (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) := congrArg _ h7
    rw [← Category.assoc, ← Category.assoc, h9] at h8
    simp only [Category.id_comp] at h8
    have h3 : (c.naturality w.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) = (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) := h8
    have hB : (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ ((((ofAlgSpace B).toSchPseudofunctor.map w.toLoc).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) ≫ (t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) = (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b'
            ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))))
          ((congrArg (φ.hom.app b') ((NatTrans.naturality_apply
              (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)).trans
            ((hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)).trans
              (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply
                (pullback.snd φ.hom (homOfStrongTrans t)) w z))))) := Discrete.hom_eq
    set szMap := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) with hszMap
    set fC := (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) with hfC
    set gC := (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) with hgC
    set hC := ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) with hhC
    set P := (c.app ⟨b'⟩).toFunctor.map (((ofAlgSpace B).toSchPseudofunctor.map w.toLoc).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) with hP
    set cNatnB := (c.naturality w.toLoc).hom.toNatTrans.app (((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) with hcnB
    set CI := (c.app ⟨b'⟩).toFunctor.map ((t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) with hCI
    set KpFn := (((ofAlgSpace B).toSchPseudofunctor.map w.toLoc).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) with hKpF
    set TI := ((t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) with hTI
    set homNat := (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) with hHNa
    set homBig := (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) ((congrArg (φ.hom.app b') ((NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)).trans ((hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)).trans (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z))))) with hHBi
    have eA : szMap ≫ (fC ≫ (gC ≫ hC)) = szMap ≫ ((fC ≫ gC) ≫ hC) :=
      congrArg (fun y => szMap ≫ y) (Category.assoc (f := fC) (g := gC) (h := hC)).symm
    have eB : szMap ≫ ((fC ≫ gC) ≫ hC) = szMap ≫ ((P ≫ cNatnB) ≫ hC) :=
      congrArg (fun y => szMap ≫ (y ≫ hC)) hnat.symm
    have eC : szMap ≫ ((P ≫ cNatnB) ≫ hC) = szMap ≫ (P ≫ (cNatnB ≫ hC)) :=
      congrArg (fun y => szMap ≫ y) (Category.assoc (f := P) (g := cNatnB) (h := hC))
    have eD : szMap ≫ (P ≫ (cNatnB ≫ hC)) = szMap ≫ (P ≫ CI) :=
      congrArg (fun y => szMap ≫ (P ≫ y)) h3
    have eE : szMap ≫ (P ≫ CI) = szMap ≫ (c.app ⟨b'⟩).toFunctor.map (KpFn ≫ TI) :=
      congrArg (fun y => szMap ≫ y) (CategoryTheory.Functor.map_comp (c.app ⟨b'⟩).toFunctor KpFn TI).symm
    have eF : szMap ≫ (c.app ⟨b'⟩).toFunctor.map (KpFn ≫ TI) = (c.app ⟨b'⟩).toFunctor.map (homNat ≫ (KpFn ≫ TI)) :=
      (CategoryTheory.Functor.map_comp (c.app ⟨b'⟩).toFunctor homNat (KpFn ≫ TI)).symm
    have eG : (c.app ⟨b'⟩).toFunctor.map (homNat ≫ (KpFn ≫ TI)) = (c.app ⟨b'⟩).toFunctor.map homBig :=
      congrArg (c.app ⟨b'⟩).toFunctor.map hB
    exact eA.trans (eB.trans (eC.trans (eD.trans (eE.trans (eF.trans eG)))))


private theorem hM1_aux {X : SchPseudofunctor.{u}} {A B : AlgSpace.{u}}
    (a : (ofAlgSpace A).toSchPseudofunctor ⟶ X) (c : (ofAlgSpace B).toSchPseudofunctor ⟶ X)
    (φ : A ⟶ B)
    (α : ∀ (S : Scheme.{u}ᵒᵖ) (x : A.obj.obj S),
      (a.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (c.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app S x))))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
    (RU : SpaceRep a (t ≫ c)) (RV : SpaceRep c (t ≫ c))
    (ψ : RU.space ⟶ RV.space)
    (hψPoint : ∀ (b : Scheme.{u}ᵒᵖ) (x : RU.space.obj b),
      let q := (RU.equiv b).obj (ULift.up (Discrete.mk x))
      Nonempty ((RV.equiv b).obj (ULift.up (Discrete.mk (ψ.app b x))) ≅
          (⟨ULift.up (Discrete.mk (φ.hom.app b (pt A.obj (T := b.unop) q.fst))),
            ULift.up (Discrete.mk (pt (yoneda.obj T) (T := b.unop) q.snd)),
            (α b (pt A.obj (T := b.unop) q.fst)).symm ≪≫ q.iso⟩ :
            CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)))
    (fPt : ∀ (b : Scheme.{u}ᵒᵖ), (pullback φ.hom (homOfStrongTrans t)).obj b → RU.space.obj b)
    (βdef : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (a.app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≅
        ((t ≫ c).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))
    (hfEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (RU.equiv b).obj (ULift.up (Discrete.mk (fPt b z))) =
        (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
          ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
          βdef b z⟩ :
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor))
    (thinV : ∀ {b : Scheme.{u}ᵒᵖ}
      {y y' : CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor}
      (k : y ⟶ y'), y = y')
    (thinU : ∀ {b : Scheme.{u}ᵒᵖ}
      {y y' : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor}
      (k : y ⟶ y'), y = y') :
    ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (a.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
        (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom =
      (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫
        (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
        (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) := by
    rintro b b' w z
    obtain ⟨e1⟩ := hψPoint b (fPt b z)
    have eq1 := thinV e1.hom
    rw [hfEq b z] at eq1
    obtain ⟨e2⟩ := hψPoint b' (RU.space.map w (fPt b z))
    have eq2 := thinV e2.hom
    have hqeq : (RU.equiv b').obj (ULift.up (Discrete.mk (RU.space.map w (fPt b z)))) =
        ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} a (t ≫ c) w).obj
          (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
            ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
            βdef b z⟩ :
            CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)) := by
      have hnatU := thinU ((RU.naturality w).hom.app (ULift.up (Discrete.mk (fPt b z))))
      have hqeq2 := congrArg ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} a (t ≫ c) w).obj) (hfEq b z)
      exact hnatU.trans hqeq2
    rw [hqeq] at eq2
    -- the iso between mapObjV of the Tpsi-triple and the Tpsi*-triple
    have γ := (eqToIso (congrArg ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} c (t ≫ c) w).obj)
        eq1.symm)) ≪≫
      ((eqToIso (thinV ((RV.naturality w).hom.app (ULift.up (Discrete.mk (ψ.app b (fPt b z))))))).symm) ≪≫
      (eqToIso (congrArg (fun y => (RV.equiv b').obj (ULift.up (Discrete.mk y)))
        ((NatTrans.naturality_apply ψ w (fPt b z)).symm))) ≪≫ (eqToIso eq2)
    have hγw := γ.hom.w
    have hfst : γ.hom.fst = homOfEq B.obj (by
        rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
        change pt B.obj (ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) =
          pt B.obj (ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
        exact (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm) :=
      Discrete.hom_eq
    have hsnd : γ.hom.snd = homOfEq (yoneda.obj T) (by
        rw [TauCeti.Stack.twoFiberProduct.map_obj_snd]
        change pt (yoneda.obj T) (ULift.up (Discrete.mk ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) =
          pt (yoneda.obj T) (ULift.up (Discrete.mk ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))
        rfl) :=
      Discrete.hom_eq
    have hsndMap : ((t ≫ c).app ⟨b'⟩).toFunctor.map γ.hom.snd = 𝟙 _ := by
      rw [hsnd]
      exact CategoryTheory.Functor.map_id _ _
    rw [hfst, hsndMap] at hγw
    have hγw2 : (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫
        (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫
          (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
            (X.map w.toLoc).toFunctor.map (βdef b z).hom ≫
              ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) =
      ((c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫
        (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm ≪≫ βdef b z).hom ≫
          ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ 𝟙 _ := hγw
    rw [Category.comp_id] at hγw2
    have htcInvHom : ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) ≫ ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) =
        𝟙 ((X.map w.toLoc).toFunctor.obj (((t ≫ c).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) :=
      Cat.Hom.inv_hom_id_toNatTrans_app _ _
    have hRPp : (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) ≫ ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) = (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom := by rw [htcInvHom, Category.comp_id]
    have hSQp : (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm ≪≫ βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) ≫ ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) = (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm ≪≫ βdef b z).hom := by rw [htcInvHom, Category.comp_id]
    have h1 := congrArg (fun x => x ≫ ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) hγw2
    have hBL : ((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) = (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) ≫ ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) := (Category.assoc (f := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm))) (g := ((α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (h := ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))).trans ((congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ y) (Category.assoc (f := (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv) (g := ((a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (h := ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))))).trans ((congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ y) (Category.assoc (f := (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (g := ((X.map w.toLoc).toFunctor.map (βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (h := ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))))).trans (congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ y) (Category.assoc (f := (X.map w.toLoc).toFunctor.map (βdef b z).hom) (g := ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (h := ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))))))
    have hBR : ((c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm ≪≫ βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) = (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm ≪≫ βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) ≫ ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) := (Category.assoc (f := (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (g := ((X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm ≪≫ βdef b z).hom ≫ ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (h := ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))).trans (congrArg (fun y => (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ y) (Category.assoc (f := (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm ≪≫ βdef b z).hom) (g := ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (h := ((t ≫ c).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))))
    have hstep1 : (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom = (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm ≪≫ βdef b z).hom := hRPp.symm.trans ((hBL.symm.trans h1).trans (hBR.trans hSQp))
    have hC1 : (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm ≪≫ βdef b z).hom = ((X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom) := CategoryTheory.Functor.map_comp (X.map w.toLoc).toFunctor (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom (βdef b z).hom
    have hstep1x := hC1 ▸ hstep1
    have hX : (X.map w.toLoc).toFunctor.map (βdef b z).hom ≫ (X.map w.toLoc).toFunctor.map (βdef b z).inv = 𝟙 _ := by exact (CategoryTheory.Functor.map_comp (X.map w.toLoc).toFunctor (βdef b z).hom (βdef b z).inv).symm.trans ((congrArg (X.map w.toLoc).toFunctor.map (Iso.hom_inv_id (βdef b z))).trans (CategoryTheory.Functor.map_id (X.map w.toLoc).toFunctor _))
    have h2 := congrArg (fun x => x ≫ (X.map w.toLoc).toFunctor.map (βdef b z).inv) hstep1x
    have hRP2 : ((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).inv = (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) := (Category.assoc (f := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm))) (g := ((α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom)) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv)).trans ((congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ y) (Category.assoc (f := (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv) (g := ((a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom)) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv))).trans ((congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ y) (Category.assoc (f := (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (g := (X.map w.toLoc).toFunctor.map (βdef b z).hom) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv))).trans ((congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ y) (hX)).trans (congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ y) (Category.comp_id (f := (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))))))
    have hSQ2 : ((c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).inv = (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom := (Category.assoc (f := (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (g := ((X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom)) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv)).trans ((congrArg (fun y => (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ y) (Category.assoc (f := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom) (g := (X.map w.toLoc).toFunctor.map (βdef b z).hom) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv))).trans ((congrArg (fun y => (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom ≫ y) (hX)).trans (congrArg (fun y => (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ y) (Category.comp_id (f := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom)))))
    have hstep2 : (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) = (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom := hRP2.symm.trans (h2.trans hSQ2)
    have hRP2 : ((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).inv = (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) := (Category.assoc (f := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm))) (g := ((α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom)) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv)).trans ((congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ y) (Category.assoc (f := (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv) (g := ((a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom)) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv))).trans ((congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ y) (Category.assoc (f := (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (g := (X.map w.toLoc).toFunctor.map (βdef b z).hom) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv))).trans ((congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ y) (hX)).trans (congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ y) (Category.comp_id (f := (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))))))
    have hSQ2 : ((c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom) ≫ (X.map w.toLoc).toFunctor.map (βdef b z).inv = (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom := (Category.assoc (f := (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (g := ((X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom ≫ (X.map w.toLoc).toFunctor.map (βdef b z).hom)) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv)).trans ((congrArg (fun y => (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ y) (Category.assoc (f := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom) (g := (X.map w.toLoc).toFunctor.map (βdef b z).hom) (h := (X.map w.toLoc).toFunctor.map (βdef b z).inv))).trans ((congrArg (fun y => (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom ≫ y) (hX)).trans (congrArg (fun y => (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ y) (Category.comp_id (f := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom)))))
    have hXa : (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom = 𝟙 _ := by exact (CategoryTheory.Functor.map_comp (X.map w.toLoc).toFunctor (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom).symm.trans ((congrArg (X.map w.toLoc).toFunctor.map (Iso.inv_hom_id (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))).trans (CategoryTheory.Functor.map_id (X.map w.toLoc).toFunctor _))
    have h3 := congrArg (fun x => x ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom) hstep2
    have h3L : ((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom = (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ ((α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ ((a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom)) := (Category.assoc (f := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm))) (g := ((α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (h := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom)).trans (congrArg (fun y => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ y) (Category.assoc (f := (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv) (g := (a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (h := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom)))
    have h3R : ((c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom = (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) := (Category.assoc (f := (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (g := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm.hom) (h := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom)).trans ((congrArg (fun y => (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ y) hXa).trans (Category.comp_id (f := (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))))
    have h4 : (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) ≫ ((α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv ≫ ((a.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom)) = (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) := h3L.symm.trans ((congrArg (fun x => x ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom) hstep2).trans h3R)
    have hCsrc : (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) = 𝟙 _ := Discrete.hom_eq
    have hCcancel : (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          ((NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).symm)) = 𝟙 _ :=
      (CategoryTheory.Functor.map_comp (c.app ⟨b'⟩).toFunctor _ _).symm.trans ((congrArg (c.app ⟨b'⟩).toFunctor.map hCsrc).trans (CategoryTheory.Functor.map_id (c.app ⟨b'⟩).toFunctor _))
    have hAinv : (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫ (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).inv = 𝟙 _ := Iso.hom_inv_id _
    have hA := congrArg (fun x => (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ x) h4
    rw [← Category.assoc, hCcancel, Category.id_comp] at hA
    have hZ := congrArg (fun x => (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫ x) hA
    rw [← Category.assoc, hAinv, Category.id_comp] at hZ
    exact hZ

private theorem hIB_aux {X : SchPseudofunctor.{u}} {A B : AlgSpace.{u}}
    (a : (ofAlgSpace A).toSchPseudofunctor ⟶ X) (c : (ofAlgSpace B).toSchPseudofunctor ⟶ X)
    (φ : A ⟶ B)
    (α : ∀ (S : Scheme.{u}ᵒᵖ) (x : A.obj.obj S),
      (a.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (c.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app S x))))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
    (RU : SpaceRep a (t ≫ c)) (RV : SpaceRep c (t ≫ c))
    (ψ : RU.space ⟶ RV.space)
    (hψPoint : ∀ (b : Scheme.{u}ᵒᵖ) (x : RU.space.obj b),
      let q := (RU.equiv b).obj (ULift.up (Discrete.mk x))
      Nonempty ((RV.equiv b).obj (ULift.up (Discrete.mk (ψ.app b x))) ≅
          (⟨ULift.up (Discrete.mk (φ.hom.app b (pt A.obj (T := b.unop) q.fst))),
            ULift.up (Discrete.mk (pt (yoneda.obj T) (T := b.unop) q.snd)),
            (α b (pt A.obj (T := b.unop) q.fst)).symm ≪≫ q.iso⟩ :
            CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)))
    (hcond : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z) =
        (homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))
    (fPt : ∀ (b : Scheme.{u}ᵒᵖ), (pullback φ.hom (homOfStrongTrans t)).obj b → RU.space.obj b)
    (βdef : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (a.app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≅
        ((t ≫ c).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))
    (βhom : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (βdef b z).hom = (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom ≫
        (c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))
    (hfEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (RU.equiv b).obj (ULift.up (Discrete.mk (fPt b z))) =
        (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
          ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
          βdef b z⟩ :
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor))
    (thinV : ∀ {b : Scheme.{u}ᵒᵖ}
      {y y' : CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor}
      (k : y ⟶ y'), y = y')
    (thinU : ∀ {b : Scheme.{u}ᵒᵖ}
      {y y' : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor}
      (k : y ⟶ y'), y = y')
    (htwoU : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (x : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ c) w).obj x).iso.hom =
        (a.naturality w.toLoc).hom.toNatTrans.app x.fst ≫
          (X.map w.toLoc).toFunctor.map x.iso.hom ≫
            ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app x.snd)
    (hmapFstU : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ c) w).obj
        (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
          ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
          βdef b z⟩ :
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)).fst =
        ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b'
          ((pullback φ.hom (homOfStrongTrans t)).map w z))))
    (hmapSndU : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ c) w).obj
        (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
          ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
          βdef b z⟩ :
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)).snd =
        ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b'
          ((pullback φ.hom (homOfStrongTrans t)).map w z))))
    {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (z : (pullback φ.hom (homOfStrongTrans t)).obj b) :
    Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ c) w).obj
      ⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩) ≅
      ⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))), βdef b' ((pullback φ.hom (homOfStrongTrans t)).map w z)⟩) := by
  have hM1 : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (a.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
        (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom =
      (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫
        (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
        (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) := hM1_aux a c φ α t RU RV ψ hψPoint fPt βdef hfEq thinV thinU
  have hchain : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
        (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫
        (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) ≫
        ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) =
      (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b'
            ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))))
          ((congrArg (φ.hom.app b') ((NatTrans.naturality_apply
              (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)).trans
            ((hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)).trans
              (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply
                (pullback.snd φ.hom (homOfStrongTrans t)) w z))))) := hchain_aux c φ t hcond
  have hαT : ∀ {b' : Scheme.{u}ᵒᵖ} (x₁ x₂ : A.obj.obj b') (p : x₁ = x₂),
      (a.app ⟨b'⟩).toFunctor.map (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk x₁))
          (N := ULift.up (Discrete.mk x₂)) (congrArg (pt A.obj) (congrArg (fun y => (ULift.up (Discrete.mk y))) p))) ≫ (α b' x₂).hom =
        (α b' x₁).hom ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' x₁)))
          (N := ULift.up (Discrete.mk (φ.hom.app b' x₂))) (congrArg (φ.hom.app b') p)) := by
    rintro b' x₁ x₂ p
    subst x₂
    rw [show (a.app ⟨b'⟩).toFunctor.map (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk x₁)) (N := ULift.up (Discrete.mk x₁)) (congrArg (pt A.obj) (congrArg (fun y => (ULift.up (Discrete.mk y))) rfl))) = 𝟙 _ from by
      rw [show (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk x₁)) (N := ULift.up (Discrete.mk x₁)) (congrArg (pt A.obj) (congrArg (fun y => (ULift.up (Discrete.mk y))) rfl))) = 𝟙 _ from Discrete.hom_eq]
      exact CategoryTheory.Functor.map_id _ _]
    rw [show (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' x₁))) (N := ULift.up (Discrete.mk (φ.hom.app b' x₁))) (congrArg (φ.hom.app b') rfl)) = 𝟙 _ from by
      rw [show (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' x₁))) (N := ULift.up (Discrete.mk (φ.hom.app b' x₁))) (congrArg (φ.hom.app b') rfl)) = 𝟙 _ from Discrete.hom_eq]
      exact CategoryTheory.Functor.map_id _ _]
    simp
  have map_eqToHom : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) {X Y : C} (h : X = Y),
      F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
    intro C D _ _ F X Y h
    cases h
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  refine ⟨Limits.CategoricalPullback.mkIso (eqToIso (hmapFstU w z)) (eqToIso (hmapSndU w z)) ?_⟩
  have hFL : (a.app ⟨b'⟩).toFunctor.map (eqToIso (hmapFstU w z)).hom = eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj (hmapFstU w z)) :=
    map_eqToHom (a.app ⟨b'⟩).toFunctor (hmapFstU w z)
  have hGR : ((t ≫ c).app ⟨b'⟩).toFunctor.map (eqToIso (hmapSndU w z)).hom = eqToHom (congrArg ((t ≫ c).app ⟨b'⟩).toFunctor.obj (hmapSndU w z)) :=
    map_eqToHom ((t ≫ c).app ⟨b'⟩).toFunctor (hmapSndU w z)
  rw [hFL, hGR]
  rw [htwoU, βhom, βhom]
  have hX : (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom ≫ (c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
      (M := ULift.up (Discrete.mk (φ.hom.app b
        ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
      (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
        ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) =
      (X.map w.toLoc).toFunctor.map ((α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
      (M := ULift.up (Discrete.mk (φ.hom.app b
        ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
      (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
        ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) :=
    CategoryTheory.Functor.map_comp (X.map w.toLoc).toFunctor _ _
  erw [hX]
  have hA0 : (a.naturality w.toLoc).hom.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).fst) ≫ (((X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))) ≫ (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd))) = ((a.naturality w.toLoc).hom.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).fst) ≫ ((X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))))) ≫ (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd)) :=
    (Category.assoc (f := (a.naturality w.toLoc).hom.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).fst)) (g := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))) (h := (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd)))).symm
  erw [hA0]
  have hA1p : (a.naturality w.toLoc).hom.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).fst) ≫ ((X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))) = ((a.naturality w.toLoc).hom.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).fst) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) :=
    (Category.assoc (f := (a.naturality w.toLoc).hom.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).fst)) (g := (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom) (h := (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))))).symm
  erw [hA1p]
  have hM1p : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
    (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
    (a.naturality w.toLoc).hom.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).fst) ≫ (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom =
      (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) := hM1
  erw [hM1p]
  have hA3 : ((α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫ ((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) = (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫ (((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))) :=
    Category.assoc (f := (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom) (g := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (h := (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))))
  erw [hA3]
  have hA4 : ((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) = (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ ((c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))) :=
    Category.assoc (f := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (g := (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (h := (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))))
  erw [hA4]
  have hA5 : ((α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫ ((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ ((c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))))) ≫ (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd)) = (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫ (((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ ((c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))))) ≫ (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd))) :=
    Category.assoc (f := (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom) (g := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ ((c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))))) (h := (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd)))
  erw [hA5]
  have hA6 : ((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ ((c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))))) ≫ (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd)) = (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫ (((c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))) ≫ (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd))) :=
    Category.assoc (f := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (NatTrans.naturality_apply φ.hom w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (g := (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))) (h := (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd)))
  erw [hA6]
  have hA7 : ((c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))) ≫ (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd)) = (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫ ((X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) ≫ (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd))) :=
    Category.assoc (f := (c.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (g := (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)))) (h := (((t ≫ c).naturality w.toLoc).inv.toNatTrans.app ((⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor).snd)))
  erw [hA7]
  erw [hchain w z]
  have hFstMk : ULift.up (Discrete.mk (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) = ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))) := congrArg (fun y => (ULift.up (Discrete.mk y))) (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm
  have hFLmk : (a.app ⟨b'⟩).toFunctor.map (eqToIso hFstMk).hom = eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hFstMk) :=
    map_eqToHom (a.app ⟨b'⟩).toFunctor hFstMk
  have hEqP : eqToHom (congrArg (a.app ⟨b'⟩).toFunctor.obj hFstMk) = (a.app ⟨b'⟩).toFunctor.map (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z)))) (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm) :=
    (hFLmk.symm.trans (congrArg (a.app ⟨b'⟩).toFunctor.map Discrete.hom_eq))
  erw [hEqP]
  have hB2 : (a.app ⟨b'⟩).toFunctor.map (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z)))) (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm) ≫ ((α b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))).hom ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)))) = ((a.app ⟨b'⟩).toFunctor.map (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z)))) (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm) ≫ (α b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))).hom) ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z))) :=
    (Category.assoc (f := (a.app ⟨b'⟩).toFunctor.map (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z)))) (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)) (g := (α b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))).hom) (h := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))).symm
  erw [hB2]
  erw [hαT (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)) ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z)) (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm]
  have hB4 : ((α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm))) ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z))) = (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫ ((c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)) ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)))) :=
    Category.assoc (f := (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom) (g := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm))) (h := (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))
  erw [hB4]
  have hB5 : (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)) ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z))) = (c.app ⟨b'⟩).toFunctor.map ((homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)) ≫ (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)))) :=
    (CategoryTheory.Functor.map_comp (c.app ⟨b'⟩).toFunctor _ _).symm
  erw [hB5]
  have hB6 : (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)) ≫ (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z))) = (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) ((congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm).trans ((hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)).trans (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z))))) ≫ (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z).symm)) := Discrete.hom_eq
  have hB6p : (c.app ⟨b'⟩).toFunctor.map ((homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)) ≫ (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)))) = (c.app ⟨b'⟩).toFunctor.map ((homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) ((congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm).trans ((hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)).trans (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z))))) ≫ (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z).symm))) :=
    congrArg (c.app ⟨b'⟩).toFunctor.map hB6
  erw [hB6p]
  have hB7 : (c.app ⟨b'⟩).toFunctor.map ((homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) ((congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm).trans ((hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)).trans (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z))))) ≫ (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z).symm))) = (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) ((congrArg (φ.hom.app b') (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm).trans ((hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)).trans (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z))))) ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z).symm)) :=
    CategoryTheory.Functor.map_comp (c.app ⟨b'⟩).toFunctor _ _
  erw [hB7]
  have hT : (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z).symm)) = eqToHom (congrArg ((t ≫ c).app ⟨b'⟩).toFunctor.obj (hmapSndU w z)) := by
    have hHom : (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b' ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))))) (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z).symm)) = eqToHom (congrArg (fun y => ULift.up (Discrete.mk y)) (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z).symm)) := Discrete.hom_eq
    rw [hHom]
    erw [map_eqToHom]
    rfl
  erw [hT]
  exact (Category.assoc _ _ _).symm

/-- Let `RU`, `RV` represent the 2-fibre products of `a` and of `c` with `t ≫ c`. Suppose `ψ`
sends the point of `RU` corresponding to the iso-comma object `(x, s, β)`, `β : a(x) ≅ c(t(s))`,
to a point corresponding, up to isomorphism, to the complete object `(φ(x), s, α(x)⁻¹ ≫ β)`, and
`σ` sends `s` to a point corresponding to `(t(s), s, id)`. Then the pullback of `φ` along `t` is
isomorphic, over `T`, to the pullback of `ψ` along `σ`. -/
@[blueprint "chart_hom_section_presentation_fiber_product"]
theorem chartHom_sectionPresentation_fiberProduct
    {X : SchPseudofunctor.{u}} {A B : AlgSpace.{u}}
    (a : (ofAlgSpace A).toSchPseudofunctor ⟶ X) (c : (ofAlgSpace B).toSchPseudofunctor ⟶ X)
    (φ : A ⟶ B)
    (α : ∀ (S : Scheme.{u}ᵒᵖ) (x : A.obj.obj S),
      (a.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (c.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app S x))))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
    (RU : SpaceRep a (t ≫ c)) (RV : SpaceRep c (t ≫ c))
    (ψ : RU.space ⟶ RV.space) (σ : yoneda.obj T ⟶ RV.space)
    (hψ : ψ ≫ RV.toBase = RU.toBase)
    (hσ : σ ≫ RV.toBase = 𝟙 (yoneda.obj T))
    (hψPoint : ∀ (b : Scheme.{u}ᵒᵖ) (x : RU.space.obj b),
      let q := (RU.equiv b).obj (ULift.up (Discrete.mk x))
      Nonempty ((RV.equiv b).obj (ULift.up (Discrete.mk (ψ.app b x))) ≅
          (⟨ULift.up (Discrete.mk (φ.hom.app b (pt A.obj (T := b.unop) q.fst))),
            ULift.up (Discrete.mk (pt (yoneda.obj T) (T := b.unop) q.snd)),
            (α b (pt A.obj (T := b.unop) q.fst)).symm ≪≫ q.iso⟩ :
            CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)))
    (hσPoint : ∀ (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj T).obj b),
      Nonempty ((RV.equiv b).obj (ULift.up (Discrete.mk (σ.app b s))) ≅
        (⟨ULift.up (Discrete.mk ((homOfStrongTrans t).app b s)),
          ULift.up (Discrete.mk s), Iso.refl _⟩ :
          CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor))) :
    ∃ eP : pullback φ.hom (homOfStrongTrans t) ≅ pullback ψ σ,
      eP.hom ≫ pullback.snd ψ σ = pullback.snd φ.hom (homOfStrongTrans t) := by
  classical
  -- The categorical pullbacks of discrete functors are thin: a morphism identifies endpoints.
  have thinV : ∀ {b : Scheme.{u}ᵒᵖ}
      {y y' : CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor}
      (k : y ⟶ y'), y = y' := by
    rintro b y y' k
    obtain ⟨⟨⟨c₁⟩⟩, ⟨⟨c₂⟩⟩, e⟩ := y
    obtain ⟨⟨⟨d₁⟩⟩, ⟨⟨d₂⟩⟩, e'⟩ := y'
    obtain ⟨k₁, k₂, w⟩ := k
    obtain rfl : c₁ = d₁ := hom_eq B.obj k₁
    obtain rfl : c₂ = d₂ := hom_eq (yoneda.obj T) k₂
    have e₁ : (c.app ⟨b⟩).toFunctor.map
        (show (ULift.up (Discrete.mk c₁)) ⟶ (ULift.up (Discrete.mk c₁)) from k₁) = 𝟙 _ :=
      (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    have e₂ : ((t ≫ c).app ⟨b⟩).toFunctor.map
        (show (ULift.up (Discrete.mk c₂)) ⟶ (ULift.up (Discrete.mk c₂)) from k₂) = 𝟙 _ :=
      (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    have w' : e.hom = e'.hom := by
      have h := w
      erw [e₁, e₂, Category.id_comp, Category.comp_id] at h
      exact h.symm
    congr 1
    exact Iso.ext w'
  have thinU : ∀ {b : Scheme.{u}ᵒᵖ}
      {y y' : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor}
      (k : y ⟶ y'), y = y' := by
    rintro b y y' k
    obtain ⟨⟨⟨c₁⟩⟩, ⟨⟨c₂⟩⟩, e⟩ := y
    obtain ⟨⟨⟨d₁⟩⟩, ⟨⟨d₂⟩⟩, e'⟩ := y'
    obtain ⟨k₁, k₂, w⟩ := k
    obtain rfl : c₁ = d₁ := hom_eq A.obj k₁
    obtain rfl : c₂ = d₂ := hom_eq (yoneda.obj T) k₂
    have e₁ : (a.app ⟨b⟩).toFunctor.map
        (show (ULift.up (Discrete.mk c₁)) ⟶ (ULift.up (Discrete.mk c₁)) from k₁) = 𝟙 _ :=
      (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    have e₂ : ((t ≫ c).app ⟨b⟩).toFunctor.map
        (show (ULift.up (Discrete.mk c₂)) ⟶ (ULift.up (Discrete.mk c₂)) from k₂) = 𝟙 _ :=
      (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
    have w' : e.hom = e'.hom := by
      have h := w
      erw [e₁, e₂, Category.id_comp, Category.comp_id] at h
      exact h.symm
    congr 1
    exact Iso.ext w'
  -- Isomorphic images under an equivalence on a discrete category have equal points.
  have reqU : ∀ {b : Scheme.{u}ᵒᵖ} {x y : RU.space.obj b},
      Nonempty ((RU.equiv b).obj (ULift.up (Discrete.mk x)) ≅
        (RU.equiv b).obj (ULift.up (Discrete.mk y))) → x = y := by
    rintro b x y ⟨e⟩
    have := RU.isEquivalence b
    exact hom_eq RU.space (T := b.unop) ((RU.equiv b).preimageIso e).hom
  have reqV : ∀ {b : Scheme.{u}ᵒᵖ} {x y : RV.space.obj b},
      Nonempty ((RV.equiv b).obj (ULift.up (Discrete.mk x)) ≅
        (RV.equiv b).obj (ULift.up (Discrete.mk y))) → x = y := by
    rintro b x y ⟨e⟩
    have := RV.isEquivalence b
    exact hom_eq RV.space (T := b.unop) ((RV.equiv b).preimageIso e).hom
  -- The restriction formula for iso-comma objects.
  have htwoU : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (x : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ c) w).obj x).iso.hom =
        (a.naturality w.toLoc).hom.toNatTrans.app x.fst ≫
          (X.map w.toLoc).toFunctor.map x.iso.hom ≫
            ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app x.snd := by
    rintro b b' w x
    dsimp [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan]
    simp
  have htwoV : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (x : CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c (t ≫ c) w).obj x).iso.hom =
        (c.naturality w.toLoc).hom.toNatTrans.app x.fst ≫
          (X.map w.toLoc).toFunctor.map x.iso.hom ≫
            ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app x.snd := by
    rintro b b' w x
    dsimp [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan]
    simp
  -- Points of the pulled back presheaf satisfy the pullback equation.
  have hcond : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z) =
        (homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z) := by
    intro b z
    have h := congrArg (fun m : pullback φ.hom (homOfStrongTrans t) ⟶ B.obj => m.app b z)
      pullback.condition
    simpa using h
  -- The canonical iso-comma point attached to a point of the pullback: `α` transported
  -- by the functor action on the equality morphism.
  let βdef : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (a.app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≅
        ((t ≫ c).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) :=
    fun b z => by
    have h := hcond b z
    let k : (ULift.up (Discrete.mk (φ.hom.app b
        ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) :
          ULift.{u + 1} (Discrete (B.obj.obj b))) ⟶
        (ULift.up (Discrete.mk ((homOfStrongTrans t).app b
          ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) :
          ULift.{u + 1} (Discrete (B.obj.obj b))) :=
      homOfEq B.obj (T := b.unop)
        (M := ULift.up (Discrete.mk (φ.hom.app b
          ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
        (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
          ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) h
    let k' : (ULift.up (Discrete.mk ((homOfStrongTrans t).app b
          ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) :
          ULift.{u + 1} (Discrete (B.obj.obj b))) ⟶
        (ULift.up (Discrete.mk (φ.hom.app b
          ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) :
          ULift.{u + 1} (Discrete (B.obj.obj b))) :=
      homOfEq B.obj (T := b.unop)
        (M := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
          ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))))
        (N := ULift.up (Discrete.mk (φ.hom.app b
          ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) h.symm
    have hk : k ≫ k' = CategoryTheory.CategoryStruct.id _ := Discrete.hom_eq
    have hk' : k' ≫ k = CategoryTheory.CategoryStruct.id _ := Discrete.hom_eq
    exact (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)) ≪≫
      ⟨(c.app ⟨b⟩).toFunctor.map k, (c.app ⟨b⟩).toFunctor.map k',
        (CategoryTheory.Functor.map_comp _ _ _).symm.trans
          ((congrArg _ hk).trans (CategoryTheory.Functor.map_id _ _)),
        (CategoryTheory.Functor.map_comp _ _ _).symm.trans
          ((congrArg _ hk').trans (CategoryTheory.Functor.map_id _ _))⟩
  have βhom : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (βdef b z).hom = (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom ≫
        (c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)) := by
    intro b z
    rfl
  -- The forward points of `RU`: the `RU`-point representing the triple of a pullback point.
  obtain ⟨fPt, hfPt⟩ :
      ∃ f : ∀ (b : Scheme.{u}ᵒᵖ),
          (pullback φ.hom (homOfStrongTrans t)).obj b → RU.space.obj b,
        ∀ (b : Scheme.{u}ᵒᵖ)
          (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
          Nonempty ((RU.equiv b).obj (ULift.up (Discrete.mk (f b z))) ≅
            (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
              ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
              βdef b z⟩ :
              CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)) := by
    refine ⟨fun b z => ?_, fun b z => ?_⟩
    · have := RU.isEquivalence b
      exact pt RU.space (T := b.unop) ((RU.equiv b).asEquivalence.inverse.obj
        ⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
          ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
          βdef b z⟩)
    · have := RU.isEquivalence b
      exact ⟨(RU.equiv b).asEquivalence.counitIso.app
        (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
          ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
          βdef b z⟩ :
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)⟩
  have hfEq : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (RU.equiv b).obj (ULift.up (Discrete.mk (fPt b z))) =
        (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
          ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
          βdef b z⟩ :
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor) := by
    intro b z
    obtain ⟨e⟩ := hfPt b z
    exact thinU e.hom
  have hmapFstU : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ c) w).obj
        (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
          ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
          βdef b z⟩ :
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)).fst =
        ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b'
          ((pullback φ.hom (homOfStrongTrans t)).map w z))) := by
    rintro b b' w z
    rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
    change ULift.up (Discrete.mk (A.obj.map w
      ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) =
      ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b'
        ((pullback φ.hom (homOfStrongTrans t)).map w z)))
    exact congrArg (fun y => ULift.up (Discrete.mk y))
      (NatTrans.naturality_apply (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm
  have hmapSndU : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ c) w).obj
        (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)),
          ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)),
          βdef b z⟩ :
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)).snd =
        ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b'
          ((pullback φ.hom (homOfStrongTrans t)).map w z))) := by
    rintro b b' w z
    rw [TauCeti.Stack.twoFiberProduct.map_obj_snd]
    change ULift.up (Discrete.mk ((yoneda.obj T).map w
      ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) =
      ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b'
        ((pullback φ.hom (homOfStrongTrans t)).map w z)))
    exact congrArg (fun y => ULift.up (Discrete.mk y))
      (NatTrans.naturality_apply (pullback.snd φ.hom (homOfStrongTrans t)) w z).symm
  -- Naturality of `α` at a pullback point, derived from the `ψ` compatibility.
  have hM1 :
    ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (a.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
        (X.map w.toLoc).toFunctor.map (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)).hom =
      (α b' (A.obj.map w ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))).hom ≫
        (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
        (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) := hM1_aux a c φ α t RU RV ψ hψPoint fPt βdef hfEq thinV thinU
  -- The compatibility of the transport isos under restriction.
  have hchain :
    ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk (B.obj.map w (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (NatTrans.naturality_apply φ.hom w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) ≫
        (c.naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) ≫
        (X.map w.toLoc).toFunctor.map ((c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z))) ≫
        ((t ≫ c).naturality w.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) =
      (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' (A.obj.map w
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b'
            ((yoneda.obj T).map w ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))))
          ((congrArg (φ.hom.app b') ((NatTrans.naturality_apply
              (pullback.fst φ.hom (homOfStrongTrans t)) w z).symm)).trans
            ((hcond b' ((pullback φ.hom (homOfStrongTrans t)).map w z)).trans
              (congrArg ((homOfStrongTrans t).app b') (NatTrans.naturality_apply
                (pullback.snd φ.hom (homOfStrongTrans t)) w z))))) := hchain_aux c φ t hcond
  -- Alpha transport along reparametrized points.
  have hαT : ∀ {b' : Scheme.{u}ᵒᵖ} (x₁ x₂ : A.obj.obj b') (p : x₁ = x₂),
      (a.app ⟨b'⟩).toFunctor.map (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk x₁))
          (N := ULift.up (Discrete.mk x₂)) (congrArg (pt A.obj) (congrArg (fun y => (ULift.up (Discrete.mk y))) p))) ≫ (α b' x₂).hom =
        (α b' x₁).hom ≫ (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b' x₁)))
          (N := ULift.up (Discrete.mk (φ.hom.app b' x₂))) (congrArg (φ.hom.app b') p)) := by
    rintro b' x₁ x₂ p
    subst x₂
    rw [show (a.app ⟨b'⟩).toFunctor.map (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk x₁)) (N := ULift.up (Discrete.mk x₁)) (congrArg (pt A.obj) (congrArg (fun y => (ULift.up (Discrete.mk y))) rfl))) = 𝟙 _ from by
      rw [show (homOfEq A.obj (T := b'.unop) (M := ULift.up (Discrete.mk x₁)) (N := ULift.up (Discrete.mk x₁)) (congrArg (pt A.obj) (congrArg (fun y => (ULift.up (Discrete.mk y))) rfl))) = 𝟙 _ from Discrete.hom_eq]
      exact CategoryTheory.Functor.map_id _ _]
    rw [show (c.app ⟨b'⟩).toFunctor.map (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' x₁))) (N := ULift.up (Discrete.mk (φ.hom.app b' x₁))) (congrArg (φ.hom.app b') rfl)) = 𝟙 _ from by
      rw [show (homOfEq B.obj (T := b'.unop) (M := ULift.up (Discrete.mk (φ.hom.app b' x₁))) (N := ULift.up (Discrete.mk (φ.hom.app b' x₁))) (congrArg (φ.hom.app b') rfl)) = 𝟙 _ from Discrete.hom_eq]
      exact CategoryTheory.Functor.map_id _ _]
    simp
  have map_eqToHom : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) {X Y : C} (h : X = Y),
      F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
    intro C D _ _ F X Y h
    cases h
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  have hNatE : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      fPt b' ((pullback φ.hom (homOfStrongTrans t)).map w z) =
        RU.space.map w (fPt b z) := by
    rintro b b' w z
    have hIB : Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ c) w).obj
      ⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)), βdef b z⟩) ≅
      ⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))), ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b' ((pullback φ.hom (homOfStrongTrans t)).map w z))), βdef b' ((pullback φ.hom (homOfStrongTrans t)).map w z)⟩) := hIB_aux a c φ α t RU RV ψ hψPoint hcond fPt βdef βhom hfEq thinV thinU htwoU hmapFstU hmapSndU w z
    obtain ⟨I⟩ := hIB
    have hqeq := (thinU ((RU.naturality w).hom.app (ULift.up (Discrete.mk (fPt b z))))).trans
      (congrArg ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} a (t ≫ c) w).obj) (hfEq b z))
    have h1 := hfEq b' ((pullback φ.hom (homOfStrongTrans t)).map w z)
    exact reqU ⟨(eqToIso h1).trans (I.symm.trans (eqToIso hqeq.symm))⟩
  -- Forward compatibility: `ψ` and `σ` agree on the image of `fPt`.
  have hfwd : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      ψ.app b (fPt b z) = σ.app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z) := by
    intro b z
    apply reqV
    obtain ⟨eψ⟩ := hψPoint b (fPt b z)
    obtain ⟨eσ⟩ := hσPoint b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)
    rw [hfEq b z] at eψ
    have fstEq : ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))) =
        ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z))) :=
      congrArg (fun y => ULift.up (Discrete.mk y)) (hcond b z)
    refine ⟨eψ.trans ((CategoricalPullback.mkIso (eqToIso fstEq) (eqToIso (rfl : ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)) = ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) ?_).trans eσ.symm)⟩
    have hHomEq : (eqToIso fstEq).hom = homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z) := Discrete.hom_eq
    erw [hHomEq]
    dsimp only
    erw [Iso.trans_hom, Iso.symm_hom]
    have hβ : (βdef b z).hom = (α b (pt A.obj (ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b z))))).hom ≫ (c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop) (M := ULift.up (Discrete.mk (φ.hom.app b ((pullback.fst φ.hom (homOfStrongTrans t)).app b z)))) (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd φ.hom (homOfStrongTrans t)).app b z)))) (hcond b z)) := βhom b z
    rw [hβ]
    erw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    erw [Iso.refl_hom, eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id]
    rfl
  -- The forward morphism of presheaves.
  let fNat : (pullback φ.hom (homOfStrongTrans t)) ⟶ RU.space :=
    { app := fun b => TypeCat.ofHom (fPt b)
      naturality := fun {b b'} u => by
        ext z
        exact hNatE u z }
  let F : (pullback φ.hom (homOfStrongTrans t)) ⟶ (pullback ψ σ) :=
    pullback.lift fNat (pullback.snd φ.hom (homOfStrongTrans t)) (by
      ext b z
      exact hfwd b z)
  let gFst : (pullback ψ σ) ⟶ A.obj :=
    { app := fun b => TypeCat.ofHom (fun w =>
        pt A.obj ((RU.equiv b).obj
          (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b w)))).fst)
      naturality := fun {b b'} u => by
        ext w
        have h1 : (pullback.fst ψ σ).app b' ((pullback ψ σ).map u w) =
            RU.space.map u ((pullback.fst ψ σ).app b w) :=
          NatTrans.naturality_apply (pullback.fst ψ σ) u w
        have hnatU := thinU ((RU.naturality u).hom.app
          (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b w))))
        have hqUL : ULift.up (Discrete.mk ((pullback.fst ψ σ).app b' ((pullback ψ σ).map u w))) =
            ((CategoryTheory.Pseudofunctor.ofPresheaf RU.space).map u.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b w))) :=
          congrArg (fun y => ULift.up (Discrete.mk y)) h1
        have hqeq : ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} a (t ≫ c) u).obj
            ((RU.equiv b).obj
              (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b w))))) =
            (RU.equiv b').obj
              (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b' ((pullback ψ σ).map u w)))) :=
          hnatU.symm.trans ((congrArg ((RU.equiv b').obj) hqUL).symm)
        have hpt : A.obj.map u
            (pt A.obj ((RU.equiv b).obj
              (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b w)))).fst) =
            pt A.obj ((RU.equiv b').obj
              (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b' ((pullback ψ σ).map u w))))).fst := by
          have hq := congrArg (fun y : CategoricalPullback (a.app ⟨b'⟩).toFunctor
            ((t ≫ c).app ⟨b'⟩).toFunctor => pt A.obj y.fst) hqeq
          simp [TauCeti.Stack.twoFiberProduct.map_obj_fst] at hq
          rw [← h1] at hq
          exact hq
        exact hpt.symm }
  have hgCond : ∀ (b : Scheme.{u}ᵒᵖ)
      (w : (pullback ψ σ).obj b),
      φ.hom.app b (gFst.app b w) =
        (homOfStrongTrans t).app b ((pullback.snd ψ σ).app b w) := by
    intro b w
    have hcondψ : ψ.app b ((pullback.fst ψ σ).app b w) =
        σ.app b ((pullback.snd ψ σ).app b w) :=
      congrArg (fun m : pullback ψ σ ⟶ RV.space => m.app b w) pullback.condition
    obtain ⟨eψ⟩ := hψPoint b ((pullback.fst ψ σ).app b w)
    obtain ⟨eσ⟩ := hσPoint b ((pullback.snd ψ σ).app b w)
    have hEqRV : (RV.equiv b).obj
        (ULift.up (Discrete.mk (ψ.app b ((pullback.fst ψ σ).app b w)))) =
        (RV.equiv b).obj
          (ULift.up (Discrete.mk (σ.app b ((pullback.snd ψ σ).app b w)))) :=
      congrArg _ (congrArg (fun y => ULift.up (Discrete.mk y)) hcondψ)
    have e : _ := eψ.symm.trans ((eqToIso hEqRV).trans eσ)
    have hfst := hom_eq B.obj e.hom.fst
    exact hfst
  let G : (pullback ψ σ) ⟶ (pullback φ.hom (homOfStrongTrans t)) :=
    pullback.lift gFst (pullback.snd ψ σ) (by
      ext b w
      exact hgCond b w)
  have hFfst : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (pullback.fst ψ σ).app b (F.app b z) = fPt b z := by
    intro b z
    exact congrArg (fun m : (pullback φ.hom (homOfStrongTrans t)) ⟶ RU.space =>
      m.app b z) (pullback.lift_fst _ _ _)
  have hFsnd : ∀ (b : Scheme.{u}ᵒᵖ)
      (z : (pullback φ.hom (homOfStrongTrans t)).obj b),
      (pullback.snd ψ σ).app b (F.app b z) =
        (pullback.snd φ.hom (homOfStrongTrans t)).app b z := by
    intro b z
    exact congrArg (fun m : (pullback φ.hom (homOfStrongTrans t)) ⟶ yoneda.obj T =>
      m.app b z) (pullback.lift_snd _ _ _)
  have hGfst : ∀ (b : Scheme.{u}ᵒᵖ)
      (w : (pullback ψ σ).obj b),
      (pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w) = gFst.app b w := by
    intro b w
    exact congrArg (fun m : (pullback ψ σ) ⟶ A.obj => m.app b w) (pullback.lift_fst _ _ _)
  have hGsnd : ∀ (b : Scheme.{u}ᵒᵖ)
      (w : (pullback ψ σ).obj b),
      (pullback.snd φ.hom (homOfStrongTrans t)).app b (G.app b w) =
        (pullback.snd ψ σ).app b w := by
    intro b w
    exact congrArg (fun m : (pullback ψ σ) ⟶ yoneda.obj T => m.app b w) (pullback.lift_snd _ _ _)
  have hFG : F ≫ G = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      ext b z
      show (pt A.obj ((RU.equiv b).obj (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b (F.app b z))))).fst) =
        (pullback.fst φ.hom (homOfStrongTrans t)).app b z
      rw [hFfst b z, hfEq b z]
      rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  have hGFpt : ∀ (b : Scheme.{u}ᵒᵖ)
      (w : (pullback ψ σ).obj b),
      fPt b (G.app b w) = (pullback.fst ψ σ).app b w := by
    intro b w
    have hcondψ : ψ.app b ((pullback.fst ψ σ).app b w) =
        σ.app b ((pullback.snd ψ σ).app b w) :=
      congrArg (fun m : pullback ψ σ ⟶ RV.space => m.app b w) pullback.condition
    obtain ⟨eψ⟩ := hψPoint b ((pullback.fst ψ σ).app b w)
    obtain ⟨eσ⟩ := hσPoint b ((pullback.snd ψ σ).app b w)
    have hEqRV : (RV.equiv b).obj
        (ULift.up (Discrete.mk (ψ.app b ((pullback.fst ψ σ).app b w)))) =
        (RV.equiv b).obj
          (ULift.up (Discrete.mk (σ.app b ((pullback.snd ψ σ).app b w)))) :=
      congrArg _ (congrArg (fun y => ULift.up (Discrete.mk y)) hcondψ)
    have e : _ := eψ.symm.trans ((eqToIso hEqRV).trans eσ)
    have hs : pt (yoneda.obj T) ((RU.equiv b).obj
        (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b w)))).snd =
        (pullback.snd ψ σ).app b w := hom_eq (yoneda.obj T) e.hom.snd
    have hφs : φ.hom.app b (gFst.app b w) =
        (homOfStrongTrans t).app b ((pullback.snd ψ σ).app b w) := hgCond b w
    have hw := e.hom.w
    have hFstEq : e.hom.fst = homOfEq B.obj (T := b.unop)
        (M := ULift.up (Discrete.mk (φ.hom.app b (gFst.app b w))))
        (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b ((pullback.snd ψ σ).app b w)))) hφs :=
      Discrete.hom_eq
    have hSndEq : e.hom.snd =
        eqToHom (congrArg (fun y => ULift.up (Discrete.mk y)) hs) := Discrete.hom_eq
    have hMapSnd : ((t ≫ c).app ⟨b⟩).toFunctor.map e.hom.snd =
        eqToHom (congrArg ((t ≫ c).app ⟨b⟩).toFunctor.obj
          (congrArg (fun y => ULift.up (Discrete.mk y)) hs)) := by
      rw [hSndEq]
      erw [map_eqToHom]
    erw [hFstEq, hMapSnd] at hw
    dsimp only at hw
    erw [Iso.refl_hom] at hw
    erw [Category.comp_id] at hw
    erw [Iso.trans_hom, Iso.symm_hom] at hw
    set P : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor :=
      (⟨ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w))),
        ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b (G.app b w))),
        βdef b (G.app b w)⟩ : CategoricalPullback (a.app ⟨b⟩).toFunctor
          ((t ≫ c).app ⟨b⟩).toFunctor) with hP
    set Q : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor :=
      (RU.equiv b).obj (ULift.up (Discrete.mk ((pullback.fst ψ σ).app b w))) with hQ
    have hfEqP : (RU.equiv b).obj (ULift.up (Discrete.mk (fPt b (G.app b w)))) = P := hfEq b (G.app b w)
    set U : (a.app ⟨b⟩).toFunctor.obj Q.fst ≅
        (c.app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (φ.hom.app b (pt A.obj Q.fst)))) := α b (pt A.obj Q.fst) with hU
    set Emap : (c.app ⟨b⟩).toFunctor.obj
        (ULift.up (Discrete.mk (φ.hom.app b (pt A.obj Q.fst)))) ⟶
        (c.app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd ψ σ).app b w)))) :=
      (c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
        (M := ULift.up (Discrete.mk (φ.hom.app b (pt A.obj Q.fst))))
        (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
          ((pullback.snd ψ σ).app b w)))) (by
          show pt B.obj (ULift.up (Discrete.mk (φ.hom.app b (pt A.obj Q.fst)))) =
            pt B.obj (ULift.up (Discrete.mk ((homOfStrongTrans t).app b
              ((pullback.snd ψ σ).app b w))))
          exact hφs)) with hEmap
    set autoeq : ((t ≫ c).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (pt (yoneda.obj T) Q.snd))) =
        ((t ≫ c).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.snd ψ σ).app b w))) :=
      congrArg ((t ≫ c).app ⟨b⟩).toFunctor.obj
        (congrArg (fun y => ULift.up (Discrete.mk y)) hs) with hautoeq
    set autoiso : ((t ≫ c).app ⟨b⟩).toFunctor.obj Q.snd ≅
        ((t ≫ c).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.snd ψ σ).app b w))) := eqToIso autoeq with hautoiso
    have hwq : Emap = (U.inv ≫ Q.iso.hom) ≫ autoiso.hom := hw
    have hqeq : Q.iso.hom = U.hom ≫ (Emap ≫ autoiso.inv) := by
      have h1 : Emap ≫ autoiso.inv = U.inv ≫ Q.iso.hom := by
        calc Emap ≫ autoiso.inv =
            (((U.inv ≫ Q.iso.hom) ≫ autoiso.hom) ≫ autoiso.inv) := by erw [hwq]; rfl
          _ = (U.inv ≫ Q.iso.hom) ≫ (autoiso.hom ≫ autoiso.inv) := by
            erw [Category.assoc]
          _ = (U.inv ≫ Q.iso.hom) ≫ 𝟙 _ := by erw [autoiso.hom_inv_id]
          _ = U.inv ≫ Q.iso.hom := by erw [Category.comp_id]
      calc Q.iso.hom = 𝟙 _ ≫ Q.iso.hom := (Category.id_comp _).symm
        _ = (U.hom ≫ U.inv) ≫ Q.iso.hom := by rw [← U.hom_inv_id]
        _ = U.hom ≫ (U.inv ≫ Q.iso.hom) := by erw [Category.assoc]
        _ = U.hom ≫ (Emap ≫ autoiso.inv) := by rw [← h1]
    have pL : P.fst = Q.fst := by
      show ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w))) =
        ULift.up (Discrete.mk (gFst.app b w))
      exact congrArg (fun y => ULift.up (Discrete.mk y)) (hGfst b w)
    have pR : P.snd = Q.snd := by
      show ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b (G.app b w))) =
        ULift.up (Discrete.mk (pt (yoneda.obj T) Q.snd))
      exact congrArg (fun y => ULift.up (Discrete.mk y)) ((hGsnd b w).trans hs.symm)
    have pxY : ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w)) =
        pt A.obj Q.fst := hGfst b w
    have hAeq : (eqToIso pL).hom =
        homOfEq A.obj (T := b.unop)
          (M := ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w))))
          (N := ULift.up (Discrete.mk (pt A.obj Q.fst)))
          (congrArg (pt A.obj) (congrArg (fun y => ULift.up (Discrete.mk y)) pxY)) :=
      Discrete.hom_eq
    have ha : (a.app ⟨b⟩).toFunctor.map (eqToIso pL).hom =
        (a.app ⟨b⟩).toFunctor.map (homOfEq A.obj (T := b.unop)
          (M := ULift.up (Discrete.mk ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w))))
          (N := ULift.up (Discrete.mk (pt A.obj Q.fst)))
          (congrArg (pt A.obj) (congrArg (fun y => ULift.up (Discrete.mk y)) pxY))) :=
      congrArg _ hAeq
    have hα' := hαT ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w))
      (pt A.obj Q.fst) pxY
    apply reqU
    refine ⟨(eqToIso hfEqP).trans (CategoricalPullback.mkIso (eqToIso pL) (eqToIso pR) ?_)⟩
    · erw [hqeq]
      erw [ha]
      erw [← Category.assoc]
      erw [hα']
      have hPeq : P.iso.hom = (βdef b (G.app b w)).hom := rfl
      rw [hPeq]
      erw [βhom b (G.app b w)]
      erw [Category.assoc]
      apply (Iso.eq_inv_comp
        (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w)))).mp
      simp
      set D1 : (c.app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w))))) ⟶
          (c.app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk (φ.hom.app b (pt A.obj Q.fst)))) :=
        (c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w)))))
          (N := ULift.up (Discrete.mk (φ.hom.app b (pt A.obj Q.fst))))
          (congrArg (φ.hom.app b) pxY)) with hD1
      set D2 : (c.app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w))))) ⟶
          (c.app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((homOfStrongTrans t).app b
              ((pullback.snd φ.hom (homOfStrongTrans t)).app b (G.app b w))))) :=
        (c.app ⟨b⟩).toFunctor.map (homOfEq B.obj (T := b.unop)
          (M := ULift.up (Discrete.mk (φ.hom.app b
            ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w)))))
          (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
            ((pullback.snd φ.hom (homOfStrongTrans t)).app b (G.app b w)))))
          (hcond b (G.app b w))) with hD2
      set TR : ((t ≫ c).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((pullback.snd φ.hom (homOfStrongTrans t)).app b
            (G.app b w)))) ⟶ ((t ≫ c).app ⟨b⟩).toFunctor.obj Q.snd :=
        ((t ≫ c).app ⟨b⟩).toFunctor.map (eqToIso pR).hom with hTR
      have hTail : D1 ≫ (Emap ≫ autoiso.inv) = D2 ≫ TR := by
        have hD1' : D1 = eqToHom (congrArg (c.app ⟨b⟩).toFunctor.obj
            (congrArg (fun y => ULift.up (Discrete.mk y)) (congrArg (φ.hom.app b) pxY))) := by
          rw [hD1]
          have hdisc : (homOfEq B.obj (T := b.unop)
              (M := ULift.up (Discrete.mk (φ.hom.app b
                ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w)))))
              (N := ULift.up (Discrete.mk (φ.hom.app b (pt A.obj Q.fst))))
              (congrArg (φ.hom.app b) pxY)) =
              eqToHom (congrArg (fun y => ULift.up (Discrete.mk y))
                (congrArg (φ.hom.app b) pxY)) := Discrete.hom_eq
          rw [hdisc]
          erw [map_eqToHom]
        have hE' : Emap = eqToHom (congrArg (c.app ⟨b⟩).toFunctor.obj
            (congrArg (fun y => ULift.up (Discrete.mk y)) hφs)) := by
          rw [hEmap]
          have hdisc : (homOfEq B.obj (T := b.unop)
              (M := ULift.up (Discrete.mk (φ.hom.app b (pt A.obj Q.fst))))
              (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
                ((pullback.snd ψ σ).app b w)))) hφs) =
              eqToHom (congrArg (fun y => ULift.up (Discrete.mk y)) hφs) := Discrete.hom_eq
          rw [hdisc]
          erw [map_eqToHom]
        have hAI : autoiso.inv = eqToHom autoeq.symm := by
          rfl
        have hD2' : D2 = eqToHom (congrArg (c.app ⟨b⟩).toFunctor.obj
            (congrArg (fun y => ULift.up (Discrete.mk y))
              (hcond b (G.app b w)))) := by
          rw [hD2]
          have hdisc : (homOfEq B.obj (T := b.unop)
              (M := ULift.up (Discrete.mk (φ.hom.app b
                ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w)))))
              (N := ULift.up (Discrete.mk ((homOfStrongTrans t).app b
                ((pullback.snd φ.hom (homOfStrongTrans t)).app b (G.app b w)))))
              (hcond b (G.app b w))) =
              eqToHom (congrArg (fun y => ULift.up (Discrete.mk y))
                (hcond b (G.app b w))) := Discrete.hom_eq
          rw [hdisc]
          erw [map_eqToHom]
        have hTR' : TR = eqToHom (congrArg ((t ≫ c).app ⟨b⟩).toFunctor.obj pR) := by
          rw [hTR, eqToIso.hom]
          erw [map_eqToHom]
        rw [hD1', hE', hAI, hD2', hTR']
        erw [eqToHom_trans, eqToHom_trans, eqToHom_trans]
      have hTail2 : (D1 ≫ Emap) ≫ autoiso.inv = D2 ≫ TR :=
        (Category.assoc D1 Emap autoiso.inv).symm ▸ hTail
      refine hTail.trans ?_
      apply (Iso.eq_inv_comp
        (α b ((pullback.fst φ.hom (homOfStrongTrans t)).app b (G.app b w)))).mpr
      erw [Category.assoc]
      rw [hTR]
      have hTR2 : ((t ≫ c).app ⟨b⟩).toFunctor.map (eqToIso pR).hom =
          (c.app ⟨b⟩).toFunctor.map
            ((t.app ⟨b⟩).toFunctor.map (eqToHom pR)) := by
        rw [eqToIso.hom]
        exact CategoryTheory.Cat.Hom.comp_map (t.app ⟨b⟩) (c.app ⟨b⟩) (eqToHom pR)
      rw [hTR2]
      rfl
  have hGF : G ≫ F = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      ext b w
      exact hGFpt b w
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  exact ⟨⟨F, G, hFG, hGF⟩, pullback.lift_snd _ _ _⟩

end HodgeAtoms.Stack

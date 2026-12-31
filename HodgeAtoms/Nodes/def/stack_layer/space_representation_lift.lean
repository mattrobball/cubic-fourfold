module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space
public import HodgeAtoms.Nodes.def.stack_layer.space_representation
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The universal property of a space representing `A ×_X h_T`: a presheaf `Z` with maps to `A`
and `h_T` and isomorphisms between the two images in `X`, compatible with restriction, maps to
the representing space. -/
theorem SpaceRep.exists_lift {X : SchPseudofunctor.{u}} {A : AlgSpace.{u}} {T : Scheme.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X} {t : (schemeStack T).toSchPseudofunctor ⟶ X}
    (R : SpaceRep v t) {Z : SchemePresheaf.{u}} (k : Z ⟶ A.obj) (s : Z ⟶ yoneda.obj T)
    (θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      (v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (k.app b z))) ≅
        (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (s.app b z))))
    (hθ : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (z : Z.obj b),
      ((v.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (k.app b z))) ≫
          (X.map w.toLoc).toFunctor.map (θ b z).hom ≫
            (t.naturality w.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk (s.app b z)))) ≫
          (t.app ⟨b'⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk (P := yoneda.obj T) (X := b')
              (M := ULift.up (Discrete.mk ((yoneda.obj T).map w (s.app b z))))
              (N := ULift.up (Discrete.mk (s.app b' (Z.map w z))))
              (NatTrans.naturality_apply s w z).symm) =
        (v.app ⟨b'⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.homMk (P := A.obj) (X := b')
              (M := ULift.up (Discrete.mk (A.obj.map w (k.app b z))))
              (N := ULift.up (Discrete.mk (k.app b' (Z.map w z))))
              (NatTrans.naturality_apply k w z).symm) ≫
          (θ b' (Z.map w z)).hom) :
    ∃ l : Z ⟶ R.space, ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk (l.app b z))) ≅
        (⟨ULift.up (Discrete.mk (k.app b z)), ULift.up (Discrete.mk (s.app b z)), θ b z⟩ :
          CategoricalPullback (v.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) := by
  classical
  have sd : ∀ {B : Type u} {a b : ULift.{u + 1} (Discrete B)} (p q : a ⟶ b), p = q :=
    fun _ _ => Discrete.hom_eq
  let isoOfEq : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk b)},
      Pseudofunctor.ofPresheaf.objEquiv b M = Pseudofunctor.ofPresheaf.objEquiv b N → (M ≅ N) :=
    fun h => Pseudofunctor.ofPresheaf.isoMk h
  let c : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      CategoricalPullback (v.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b z =>
    ⟨ULift.up (Discrete.mk (k.app b z)), ULift.up (Discrete.mk (s.app b z)), θ b z⟩
  let lapp : ∀ b : Scheme.{u}ᵒᵖ, Z.obj b → R.space.obj b := fun b z =>
    have := R.isEquivalence b
    Pseudofunctor.ofPresheaf.objEquiv b ((R.equiv b).asEquivalence.inverse.obj (c b z))
  have spec : ∀ (b : Scheme.{u}ᵒᵖ) (z : Z.obj b),
      Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk (lapp b z))) ≅ c b z) := fun b z => by
    have := R.isEquivalence b
    exact ⟨(R.equiv b).asEquivalence.counitIso.app (c b z)⟩
  have req : ∀ {b : Scheme.{u}ᵒᵖ} {x y : R.space.obj b},
      Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk x)) ≅
        (R.equiv b).obj (ULift.up (Discrete.mk y))) → x = y := by
    rintro b x y ⟨e⟩
    have := R.isEquivalence b
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((R.equiv b).preimageIso e).hom
  have htwo : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (x : CategoricalPullback (v.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v t w).obj x).iso.hom =
        (v.naturality w.toLoc).hom.toNatTrans.app x.fst ≫
          (X.map w.toLoc).toFunctor.map x.iso.hom ≫
            (t.naturality w.toLoc).inv.toNatTrans.app x.snd := by
    intro b b' w x
    dsimp [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan]
    simp
  let l : Z ⟶ R.space :=
    { app := fun b => TypeCat.ofHom (lapp b)
      naturality := fun {b b'} w => by
        ext z
        obtain ⟨e₁⟩ := spec b z
        obtain ⟨e₂⟩ := spec b' (Z.map w z)
        refine Eq.symm (req ⟨?_⟩)
        refine (R.naturality w).app _ ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v t w).mapIso e₁ ≪≫ ?_ ≪≫ e₂.symm
        refine CategoricalPullback.mkIso
          (isoOfEq (F := A.obj) (b := b') (NatTrans.naturality_apply k w z).symm)
          (isoOfEq (F := yoneda.obj T) (b := b') (NatTrans.naturality_apply s w z).symm) ?_
        exact Eq.symm (Eq.trans (congrArg (· ≫ _) (htwo w (c b z))) (hθ w z)) }
  exact ⟨l, spec⟩

end HodgeAtoms.Stack

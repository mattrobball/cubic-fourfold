module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space
public import HodgeAtoms.Nodes.def.stack_layer.representation_projection
import HodgeAtoms.Nodes.def.stack_layer.space_representation_lift
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_theta_naturality
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Maps between the represented 2-fibre products induced by a morphism over `X` and by the
map from the test scheme. -/
@[blueprint "chart_hom_section_presentation_maps"]
theorem chartHom_sectionPresentation_maps {X : SchPseudofunctor.{u}} {A B : AlgSpace.{u}}
    (a : (ofAlgSpace A).toSchPseudofunctor ⟶ X) (c : (ofAlgSpace B).toSchPseudofunctor ⟶ X)
    (φ : A ⟶ B)
    (α : ∀ (S : Scheme.{u}ᵒᵖ) (x : A.obj.obj S),
      (a.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (c.app ⟨S⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app S x))))
    (hα : ∀ {S S' : Scheme.{u}ᵒᵖ} (k : S ⟶ S') (x : A.obj.obj S),
      (a.naturality k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.map k.toLoc).toFunctor.map (α S x).hom =
        (α S' (A.obj.map k x)).hom ≫
          (c.app ⟨S'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply φ.hom k x⟩ :
              (ULift.up (Discrete.mk (φ.hom.app S' (A.obj.map k x)))) ⟶
                (ULift.up (Discrete.mk (B.obj.map k (φ.hom.app S x))))) ≫
          (c.naturality k.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (φ.hom.app S x))))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
    (RU : SpaceRep a (t ≫ c)) (RV : SpaceRep c (t ≫ c)) :
    ∃ (ψ : RU.space ⟶ RV.space) (σ : yoneda.obj T ⟶ RV.space),
      ψ ≫ RV.toBase = RU.toBase ∧ σ ≫ RV.toBase = 𝟙 (yoneda.obj T) ∧
        (∀ (b : Scheme.{u}ᵒᵖ) (x : RU.space.obj b),
      let q := (RU.equiv b).obj (ULift.up (Discrete.mk x))
      Nonempty ((RV.equiv b).obj (ULift.up (Discrete.mk (ψ.app b x))) ≅
          (⟨ULift.up (Discrete.mk (φ.hom.app b (pt A.obj (T := b.unop) q.fst))),
            ULift.up (Discrete.mk (pt (yoneda.obj T) (T := b.unop) q.snd)),
            (α b (pt A.obj (T := b.unop) q.fst)).symm ≪≫ q.iso⟩ :
            CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor)))
    ∧
    (∀ (b : Scheme.{u}ᵒᵖ) (s : (yoneda.obj T).obj b),
      Nonempty ((RV.equiv b).obj (ULift.up (Discrete.mk (σ.app b s))) ≅
        (⟨ULift.up (Discrete.mk ((homOfStrongTrans t).app b s)),
          ULift.up (Discrete.mk s), Iso.refl _⟩ :
          CategoricalPullback (c.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor))) := by
  classical
  have sd : ∀ {B : Type u} {a b : ULift.{u + 1} (Discrete B)} (p q : a ⟶ b), p = q :=
    fun _ _ => Discrete.hom_eq
  let q : ∀ {b : Scheme.{u}ᵒᵖ} (z : RU.space.obj b),
      CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ c).app ⟨b⟩).toFunctor :=
    fun {b} z => (RU.equiv b).obj (ULift.up (Discrete.mk z))
  have key : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (z : RU.space.obj b),
      pt A.obj (T := b'.unop) (q (RU.space.map w z)).fst =
      A.obj.map w (pt A.obj (T := b.unop) (q z).fst) := by
    intro b b' w z
    have e := (RU.naturality w).app (ULift.up (Discrete.mk z))
    exact (hom_eq A.obj (T := b'.unop) e.hom.fst).trans (pt_map A.obj w.unop _)
  let k : RU.space ⟶ B.obj :=
    { app := fun b => TypeCat.ofHom fun z => φ.hom.app b (pt A.obj (T := b.unop) (q z).fst)
      naturality := fun {b b'} w => by
        ext z
        exact (congrArg (φ.hom.app b') (key w z)).trans
          (NatTrans.naturality_apply φ.hom w _) }
  let θ : ∀ (b : Scheme.{u}ᵒᵖ) (z : RU.space.obj b),
      (c.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (k.app b z))) ≅
        ((t ≫ c).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((RU.toBase).app b z))) :=
    fun b z => (α b (pt A.obj (T := b.unop) (q z).fst)).symm ≪≫ (q z).iso
  obtain ⟨ψ, hψψ⟩ := SpaceRep.exists_lift RV k RU.toBase θ
    (chartHom_theta_naturality a c φ α hα t RU k (fun b z => rfl) θ (fun b z => rfl))
  obtain ⟨σ, hσσ⟩ := SpaceRep.exists_lift RV (homOfStrongTrans t) (𝟙 (yoneda.obj T))
    (fun _ _ => Iso.refl _) (by
      intro b b' w z
      have hXid := (X.map w.toLoc).toFunctor.map_id
        ((c.app { as := b }).toFunctor.obj
          { down := { as := (ConcreteCategory.hom ((homOfStrongTrans t).app b)) z } })
      erw [Iso.refl_hom, hXid, Category.id_comp, Iso.refl_hom, Category.comp_id]
      erw [CategoryTheory.Functor.map_id]
      erw [Category.comp_id]
      erw [Pseudofunctor.StrongTrans.comp_naturality_inv_app t c w.toLoc]
      erw [← Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp]
      congr 1
      exact sd _ _)
  refine ⟨ψ, σ, ?_, ?_, ?_, ?_⟩
  · ext b z
    obtain ⟨e⟩ := hψψ b z
    exact hom_eq (yoneda.obj T) e.hom.snd
  · ext b s
    obtain ⟨e⟩ := hσσ b s
    exact hom_eq (yoneda.obj T) e.hom.snd
  · intro b x
    obtain ⟨e⟩ := hψψ b x
    exact ⟨e⟩
  · intro b s
    obtain ⟨e⟩ := hσσ b s
    exact ⟨e⟩

end HodgeAtoms.Stack

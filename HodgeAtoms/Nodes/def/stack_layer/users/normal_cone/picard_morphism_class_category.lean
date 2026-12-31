module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.id
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

universe u v u' v'

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

/-- Additive diagram morphisms modulo invertible monoidal modifications form
a category on diagrams with chosen strong monoidal transitions. -/
@[blueprint "picard_morphism_class_category"]
theorem exists_morphismClassCategory {B : Type u} [Category.{v} B] :
    let E := Σ P : PicardStackDiagram.{u, v, u', v'} B, P.Transition
    ∃ c : Category.{max u v u' v'} E,
      letI := c
      ∃ classOf : ∀ {P Q : E}, P.1.Hom Q.1 P.2 Q.2 → (P ⟶ Q),
        (∀ P Q, Function.Surjective (@classOf P Q)) ∧
        (∀ {P Q : E} (f g : P.1.Hom Q.1 P.2 Q.2),
          @classOf P Q f = @classOf P Q g ↔ f.IsIsomorphic g) ∧
        (∀ P, @classOf P P PicardStackMorphism.id = 𝟙 P) ∧
        (∀ {P Q R : E} (f : P.1.Hom Q.1 P.2 Q.2) (g : Q.1.Hom R.1 Q.2 R.2),
          @classOf P R (f.comp g) = @classOf P Q f ≫ @classOf Q R g) :=
  set_option backward.isDefEq.respectTransparency false in by
  let E := Σ P : PicardStackDiagram.{u, v, u', v'} B, P.Transition
  have iso_refl {P Q : E} (f : P.1.Hom Q.1 P.2 Q.2) : f.IsIsomorphic f := by
    refine ⟨Pseudofunctor.StrongTrans.Modification.id f.toStrongTrans, ?_, ?_⟩
    · intro X
      rw [Pseudofunctor.StrongTrans.Modification.id_app]
      infer_instance
    · intro X
      let := P.1.monoidal X
      let := Q.1.monoidal X
      let := P.1.symmetric X
      let := Q.1.symmetric X
      let := f.braided X
      simp only [Pseudofunctor.StrongTrans.Modification.id_app, Cat.Hom.toNatTrans_id]
      infer_instance
  have iso_symm {P Q : E} {f g : P.1.Hom Q.1 P.2 Q.2}
      (h : f.IsIsomorphic g) : g.IsIsomorphic f := by
    obtain ⟨e, heIso, heMono⟩ := h
    let eIso :=
      Pseudofunctor.StrongTrans.isoMk (fun X => asIso (e.app X))
        (fun {_ _} φ => by simp)
    refine ⟨eIso.inv.as, ?_, ?_⟩
    · intro X
      have hinv : eIso.inv.as.app X = inv (e.app X) := rfl
      simpa [hinv] using (inferInstance : IsIso (inv (e.app X)))
    · intro X
      let := P.1.monoidal X
      let := Q.1.monoidal X
      let := P.1.symmetric X
      let := Q.1.symmetric X
      let := f.braided X
      let := g.braided X
      have : IsIso (e.app X).toNatTrans :=
        (Cat.Hom.toNatIso (asIso (e.app X))).isIso_hom
      have : NatTrans.IsMonoidal (asIso ((e.app X).toNatTrans)).hom := by
        simpa [asIso_hom] using heMono X
      have hmono : NatTrans.IsMonoidal (asIso ((e.app X).toNatTrans)).inv := inferInstance
      have hτ : (inv (e.app X)).toNatTrans = inv ((e.app X).toNatTrans) :=
        (IsIso.inv_eq_of_hom_inv_id (by
          rw [← Cat.Hom.toNatTrans_comp, IsIso.hom_inv_id, Cat.Hom.toNatTrans_id])).symm
      simpa [show eIso.inv.as.app X = inv (e.app X) from rfl, hτ, asIso_inv] using hmono
  have iso_trans {P Q : E} {f g k : P.1.Hom Q.1 P.2 Q.2}
      (hfg : f.IsIsomorphic g) (hgk : g.IsIsomorphic k) : f.IsIsomorphic k := by
    obtain ⟨e, heIso, heMono⟩ := hfg
    obtain ⟨d, hdIso, hdMono⟩ := hgk
    refine ⟨e.vcomp d, ?_, ?_⟩
    · intro X
      simpa [Pseudofunctor.StrongTrans.Modification.vcomp_app] using
        (inferInstance : IsIso (e.app X ≫ d.app X))
    · intro X
      let := P.1.monoidal X
      let := Q.1.monoidal X
      let := P.1.symmetric X
      let := Q.1.symmetric X
      let := f.braided X
      let := g.braided X
      let := k.braided X
      have : NatTrans.IsMonoidal (e.app X).toNatTrans := heMono X
      have : NatTrans.IsMonoidal (d.app X).toNatTrans := hdMono X
      simp only [Pseudofunctor.StrongTrans.Modification.vcomp_app, Cat.Hom.toNatTrans_comp]
      infer_instance
  have iso_comp {P Q R : E}
      {f f' : P.1.Hom Q.1 P.2 Q.2} {g g' : Q.1.Hom R.1 Q.2 R.2}
      (hf : f.IsIsomorphic f') (hg : g.IsIsomorphic g') :
      (f.comp g).IsIsomorphic (f'.comp g') := by
    obtain ⟨ef, hefIso, hefMono⟩ := hf
    obtain ⟨eg, hegIso, hegMono⟩ := hg
    let efIso :=
      Pseudofunctor.StrongTrans.isoMk (fun X => asIso (ef.app X))
        (fun {_ _} φ => by simp)
    let egIso :=
      Pseudofunctor.StrongTrans.isoMk (fun X => asIso (eg.app X))
        (fun {_ _} φ => by simp)
    let step :=
      (Pseudofunctor.StrongTrans.whiskerRight efIso.hom g.toStrongTrans).as.vcomp
        (Pseudofunctor.StrongTrans.whiskerLeft f'.toStrongTrans egIso.hom).as
    refine ⟨step, ?_, ?_⟩
    · intro X
      have happ : step.app X =
          (ef.app X ▷ g.toStrongTrans.app X) ≫
            (f'.toStrongTrans.app X ◁ eg.app X) := rfl
      simpa [happ] using (inferInstance :
        IsIso ((ef.app X ▷ g.toStrongTrans.app X) ≫
          (f'.toStrongTrans.app X ◁ eg.app X)))
    · intro X
      let := P.1.monoidal X
      let := Q.1.monoidal X
      let := R.1.monoidal X
      let := P.1.symmetric X
      let := Q.1.symmetric X
      let := R.1.symmetric X
      let := f.braided X
      let := f'.braided X
      let := g.braided X
      let := g'.braided X
      have : NatTrans.IsMonoidal (ef.app X).toNatTrans := hefMono X
      have : NatTrans.IsMonoidal (eg.app X).toNatTrans := hegMono X
      have happ : (step.app X).toNatTrans =
          Functor.whiskerRight (ef.app X).toNatTrans (g.toStrongTrans.app X).toFunctor ≫
            Functor.whiskerLeft (f'.toStrongTrans.app X).toFunctor (eg.app X).toNatTrans := rfl
      simpa [happ] using (inferInstance : NatTrans.IsMonoidal
        (Functor.whiskerRight (ef.app X).toNatTrans (g.toStrongTrans.app X).toFunctor ≫
          Functor.whiskerLeft (f'.toStrongTrans.app X).toFunctor (eg.app X).toNatTrans))
  have iso_id_comp {P Q : E} (f : P.1.Hom Q.1 P.2 Q.2) :
      (PicardStackMorphism.id.comp f).IsIsomorphic f := by
    let η := f.toStrongTrans
    let e : Pseudofunctor.StrongTrans.Modification
        (PicardStackMorphism.id.comp f).toStrongTrans η :=
      (Pseudofunctor.StrongTrans.leftUnitor η).hom.as
    refine ⟨e, ?_, ?_⟩
    · intro X
      have happ : e.app X = (λ_ (η.app X)).hom := rfl
      rw [happ]
      infer_instance
    · intro X
      let := P.1.monoidal X
      let := Q.1.monoidal X
      let := P.1.symmetric X
      let := Q.1.symmetric X
      let := f.braided X
      have happ : (e.app X).toNatTrans = (η.app X).toFunctor.leftUnitor.hom := rfl
      simpa [happ] using
        (inferInstance : NatTrans.IsMonoidal (η.app X).toFunctor.leftUnitor.hom)
  have iso_comp_id {P Q : E} (f : P.1.Hom Q.1 P.2 Q.2) :
      (f.comp PicardStackMorphism.id).IsIsomorphic f := by
    let η := f.toStrongTrans
    let e : Pseudofunctor.StrongTrans.Modification
        (f.comp PicardStackMorphism.id).toStrongTrans η :=
      (Pseudofunctor.StrongTrans.rightUnitor η).hom.as
    refine ⟨e, ?_, ?_⟩
    · intro X
      have happ : e.app X = (ρ_ (η.app X)).hom := rfl
      rw [happ]
      infer_instance
    · intro X
      let := P.1.monoidal X
      let := Q.1.monoidal X
      let := P.1.symmetric X
      let := Q.1.symmetric X
      let := f.braided X
      have happ : (e.app X).toNatTrans = (η.app X).toFunctor.rightUnitor.hom := rfl
      simpa [happ] using
        (inferInstance : NatTrans.IsMonoidal (η.app X).toFunctor.rightUnitor.hom)
  have iso_assoc {P Q R S : E}
      (f : P.1.Hom Q.1 P.2 Q.2) (g : Q.1.Hom R.1 Q.2 R.2) (h : R.1.Hom S.1 R.2 S.2) :
      ((f.comp g).comp h).IsIsomorphic (f.comp (g.comp h)) := by
    let η := f.toStrongTrans
    let θ := g.toStrongTrans
    let ι := h.toStrongTrans
    let e : Pseudofunctor.StrongTrans.Modification
        ((f.comp g).comp h).toStrongTrans (f.comp (g.comp h)).toStrongTrans :=
      (Pseudofunctor.StrongTrans.associator η θ ι).hom.as
    refine ⟨e, ?_, ?_⟩
    · intro X
      have happ : e.app X = (α_ (η.app X) (θ.app X) (ι.app X)).hom := rfl
      rw [happ]
      infer_instance
    · intro X
      let := P.1.monoidal X
      let := Q.1.monoidal X
      let := R.1.monoidal X
      let := S.1.monoidal X
      let := P.1.symmetric X
      let := Q.1.symmetric X
      let := R.1.symmetric X
      let := S.1.symmetric X
      let := f.braided X
      let := g.braided X
      let := h.braided X
      have happ : (e.app X).toNatTrans =
          (Functor.associator (η.app X).toFunctor (θ.app X).toFunctor
            (ι.app X).toFunctor).hom := rfl
      simpa [happ] using (inferInstance : NatTrans.IsMonoidal
        (Functor.associator (η.app X).toFunctor (θ.app X).toFunctor
          (ι.app X).toFunctor).hom)
  let s : ∀ P Q : E, Setoid (P.1.Hom Q.1 P.2 Q.2) := fun P Q =>
    { r := fun f g => f.IsIsomorphic g
      iseqv := {
        refl := fun f => iso_refl f
        symm := fun h => iso_symm h
        trans := fun h₁ h₂ => iso_trans h₁ h₂ } }
  let c : Category.{max u v u' v'} E :=
    { Hom := fun P Q => Quotient (s P Q)
      id := fun P => Quotient.mk (s P P) PicardStackMorphism.id
      comp := fun {P Q R} α β =>
        Quotient.liftOn₂ α β
          (fun f g => Quotient.mk (s P R) (f.comp g))
          (fun _ _ _ _ hf hg => Quotient.sound (iso_comp hf hg))
      id_comp := fun α => Quotient.inductionOn α fun f => Quotient.sound (iso_id_comp f)
      comp_id := fun α => Quotient.inductionOn α fun f => Quotient.sound (iso_comp_id f)
      assoc := fun α β γ => Quotient.inductionOn α fun f =>
        Quotient.inductionOn β fun g => Quotient.inductionOn γ fun h =>
          Quotient.sound (iso_assoc f g h) }
  refine ⟨c, ?_⟩
  let := c
  exact ⟨fun f => Quotient.mk (s _ _) f,
    fun P Q => Quotient.mk_surjective,
    fun f g => Quotient.eq,
    fun P => rfl,
    fun f g => rfl⟩

end HodgeAtoms.Stack.PicardStackDiagram

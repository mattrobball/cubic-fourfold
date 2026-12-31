module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.fullyFaithfulOnFibres
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.fullyFaithfulOnFibres.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_morphism

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A closed immersion of stacks in groupoids is fully faithful on every fibre in the bicategory
of pseudofunctors on schemes: whiskering a modification on the right by it is bijective. -/
theorem isFibrewiseFullyFaithful_of_isClosedImmersion {A B : StackInGroupoids.{u}}
    (w : StackInGroupoids.Hom A B) (hw : IsClosedImmersion w) :
    IsFibrewiseFullyFaithful (B := SchPseudofunctor.{u})
      (a := A.toSchPseudofunctor) (c := B.toSchPseudofunctor) w := by
  refine isFibrewiseFullyFaithful_of_forall (B := SchPseudofunctor.{u})
    (a := A.toSchPseudofunctor) (c := B.toSchPseudofunctor) (w := w) ?_
  intro Z f g
  constructor
  · intro η₁ η₂ h
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    have h' : η₁ ▷ w = η₂ ▷ w := h
    have hcomp : (η₁ ▷ w).as.app T = (η₂ ▷ w).as.app T :=
      congrArg (fun m => m.as.app T) h'
    simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app] at hcomp
    have hx : ((η₁.as.app T ▷ w.app T)).toNatTrans.app x =
        ((η₂.as.app T ▷ w.app T)).toNatTrans.app x :=
      congrArg (fun m : (f.app T ≫ w.app T) ⟶ (g.app T ≫ w.app T) =>
        m.toNatTrans.app x) hcomp
    simp only [Cat.whiskerRight_app] at hx
    have hF := (isClosedImmersion_fibrewise_fullyFaithful w hw T.as.unop).1
    exact hF.map_injective hx
  · intro ξ
    let θc (T : LocallyDiscrete Scheme.{u}ᵒᵖ) : f.app T ⟶ g.app T :=
      letI hF : (w.app T).toFunctor.Faithful := by
        simpa using (isClosedImmersion_fibrewise_fullyFaithful w hw T.as.unop).1
      letI hF' : (w.app T).toFunctor.Full := by
        simpa using (isClosedImmersion_fibrewise_fullyFaithful w hw T.as.unop).2
      { toNatTrans :=
          { app := fun x => (w.app T).toFunctor.preimage ((ξ.as.app T).toNatTrans.app x)
            naturality := fun {x y} k => by
              apply (w.app T).toFunctor.map_injective
              have hnat := (ξ.as.app T).toNatTrans.naturality k
              simpa [Functor.map_preimage] using hnat } }
    have hθc : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.obj T),
        (w.app T).toFunctor.map ((θc T).toNatTrans.app x) =
          (ξ.as.app T).toNatTrans.app x := by
      intro T x
      have hFull : (w.app T).toFunctor.Full := by
        simpa using (isClosedImmersion_fibrewise_fullyFaithful w hw T.as.unop).2
      letI := hFull
      dsimp [θc]
      exact Functor.map_preimage _ _
    let θm : Pseudofunctor.StrongTrans.Modification f g :=
      { app := θc
        naturality := fun {T T'} u => by
          apply Cat.Hom₂.ext
          apply NatTrans.ext
          funext x
          simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
          have hFaith : (w.app T').toFunctor.Faithful := by
            simpa using (isClosedImmersion_fibrewise_fullyFaithful w hw T'.as.unop).1
          letI := hFaith
          apply (w.app T').toFunctor.map_injective
          simp only [Functor.map_comp, hθc T' ((Z.map u).toFunctor.obj x)]
          -- compare with the naturality of `ξ` and of `w.naturality u`
          have hξ := congrArg
            (fun m => m.toNatTrans.app x) (ξ.as.naturality u)
          simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hξ
          rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app g w u x,
            Pseudofunctor.StrongTrans.comp_naturality_hom_app f w u x] at hξ
          have hwx := (w.naturality u).hom.toNatTrans.naturality ((θc T).toNatTrans.app x)
          simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hwx
          have hθT := hθc T x
          have hwx' : (w.app T').toFunctor.map
                ((A.toSchPseudofunctor.map u).toFunctor.map ((θc T).toNatTrans.app x)) ≫
              (w.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) =
              (w.naturality u).hom.toNatTrans.app ((f.app T).toFunctor.obj x) ≫
                (B.toSchPseudofunctor.map u).toFunctor.map ((ξ.as.app T).toNatTrans.app x) := by
            rw [hwx, hθT]
          have hEq : ((ξ.as.app T').toNatTrans.app ((Z.map u).toFunctor.obj x) ≫
                (w.app T').toFunctor.map ((g.naturality u).hom.toNatTrans.app x)) ≫
                (w.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) =
              ((w.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                (w.app T').toFunctor.map
                  ((A.toSchPseudofunctor.map u).toFunctor.map
                    ((θc T).toNatTrans.app x))) ≫
                (w.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) := by
            calc
              ((ξ.as.app T').toNatTrans.app ((Z.map u).toFunctor.obj x) ≫
                  (w.app T').toFunctor.map ((g.naturality u).hom.toNatTrans.app x)) ≫
                  (w.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x)
                  = (ξ.as.app T').toNatTrans.app ((Z.map u).toFunctor.obj x) ≫
                      (w.app T').toFunctor.map ((g.naturality u).hom.toNatTrans.app x) ≫
                      (w.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) := by
                    rw [Category.assoc]
              _ = ((w.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                      (w.naturality u).hom.toNatTrans.app ((f.app T).toFunctor.obj x)) ≫
                      (B.toSchPseudofunctor.map u).toFunctor.map
                        ((ξ.as.app T).toNatTrans.app x) := hξ
              _ = (w.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                      ((w.naturality u).hom.toNatTrans.app ((f.app T).toFunctor.obj x) ≫
                        (B.toSchPseudofunctor.map u).toFunctor.map
                          ((ξ.as.app T).toNatTrans.app x)) := by
                    rw [Category.assoc]
              _ = (w.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                      ((w.app T').toFunctor.map
                          ((A.toSchPseudofunctor.map u).toFunctor.map
                            ((θc T).toNatTrans.app x)) ≫
                        (w.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x)) := by
                    rw [← hwx']
              _ = ((w.app T').toFunctor.map ((f.naturality u).hom.toNatTrans.app x) ≫
                      (w.app T').toFunctor.map
                        ((A.toSchPseudofunctor.map u).toFunctor.map
                          ((θc T).toNatTrans.app x))) ≫
                      (w.naturality u).hom.toNatTrans.app ((g.app T).toFunctor.obj x) := by
                    rw [Category.assoc]
          have hI : IsIso ((w.naturality u).hom.toNatTrans.app
              ((g.app T).toFunctor.obj x)) := by
            change IsIso ((Cat.Hom.toNatIso (w.naturality u)).hom.app
              ((g.app T).toFunctor.obj x))
            infer_instance
          haveI := hI
          exact (cancel_mono ((w.naturality u).hom.toNatTrans.app
            ((g.app T).toFunctor.obj x))).1 hEq }
    let θ : f ⟶ g := ⟨θm⟩
    refine ⟨θ, ?_⟩
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app]
    exact hθc T x

/-- The total functor of a closed immersion of stacks in groupoids is full and faithful. -/
theorem isClosedImmersion_map_fullyFaithful {A B : StackInGroupoids.{u}}
    (w : StackInGroupoids.Hom A B) (hw : IsClosedImmersion w) :
    (Pseudofunctor.CoGrothendieck.map w).Full ∧
      (Pseudofunctor.CoGrothendieck.map w).Faithful := by
  constructor
  · refine ⟨fun {z z'} k => ?_⟩
    exact IsClosedImmersion.exists_map_eq hw k
  · refine ⟨fun {z z'} f₁ f₂ h => ?_⟩
    rcases f₁ with ⟨b, φ₁⟩
    rcases f₂ with ⟨b', φ₂⟩
    have hb : b = b' := by
      have hb0 : ((Pseudofunctor.CoGrothendieck.map w).map ⟨b, φ₁⟩).base =
          ((Pseudofunctor.CoGrothendieck.map w).map ⟨b', φ₂⟩).base :=
        congrArg (fun k : (Pseudofunctor.CoGrothendieck.map w).obj z ⟶
          (Pseudofunctor.CoGrothendieck.map w).obj z' => k.base) h
      exact hb0
    subst hb
    let H₁ : (Pseudofunctor.CoGrothendieck.map w).obj z ⟶
        (Pseudofunctor.CoGrothendieck.map w).obj z' :=
      (Pseudofunctor.CoGrothendieck.map w).map ⟨b, φ₁⟩
    let H₂ : (Pseudofunctor.CoGrothendieck.map w).obj z ⟶
        (Pseudofunctor.CoGrothendieck.map w).obj z' :=
      (Pseudofunctor.CoGrothendieck.map w).map ⟨b, φ₂⟩
    have hH : H₁ = H₂ := h
    obtain ⟨hbase, hfib⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff H₁ H₂).mp hH
    have hfib' : H₁.fiber = H₂.fiber := by
      have hf := hfib
      simp only [H₁, H₂, Pseudofunctor.CoGrothendieck.map_map_fiber,
        Pseudofunctor.CoGrothendieck.map_obj_fiber,
        Pseudofunctor.CoGrothendieck.map_map_base,
        Pseudofunctor.CoGrothendieck.map_obj_base,
        CategoryTheory.eqToHom_refl, Category.comp_id] at hf
      exact hf
    have hφ : (w.app ⟨op z.base⟩).toFunctor.map φ₁ ≫
        (w.naturality (Quiver.Hom.op b).toLoc).hom.toNatTrans.app z'.fiber =
        (w.app ⟨op z.base⟩).toFunctor.map φ₂ ≫
          (w.naturality (Quiver.Hom.op b).toLoc).hom.toNatTrans.app z'.fiber := by
      have h' := hfib'
      simp only [H₁, H₂, Pseudofunctor.CoGrothendieck.map_map_fiber,
        Pseudofunctor.CoGrothendieck.map_obj_fiber,
        Pseudofunctor.CoGrothendieck.map_map_base,
        Pseudofunctor.CoGrothendieck.map_obj_base] at h'
      exact h'
    haveI hI : IsIso ((w.naturality (Quiver.Hom.op b).toLoc).hom.toNatTrans.app
        z'.fiber) := by
      change IsIso ((Cat.Hom.toNatIso (w.naturality (Quiver.Hom.op b).toLoc)).hom.app
        z'.fiber)
      infer_instance
    have hφ' : (w.app ⟨op z.base⟩).toFunctor.map φ₁ =
        (w.app ⟨op z.base⟩).toFunctor.map φ₂ :=
      (cancel_mono ((w.naturality (Quiver.Hom.op b).toLoc).hom.toNatTrans.app
        z'.fiber)).1 hφ
    have hF := (isClosedImmersion_fibrewise_fullyFaithful w hw z.base).1
    have hφeq : φ₁ = φ₂ := hF.map_injective hφ'
    subst hφeq
    rfl

end HodgeAtoms.Stack

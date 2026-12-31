module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
public import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import all HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Two isomorphisms in `Cat` are heterogeneously equal when their endpoints are equal and
their hom components are, transported along the endpoint equalities. -/
theorem catIso_heq_of_app_heq {X Y : Cat.{0, 1}} {F₁ F₂ G₁ G₂ : X ⟶ Y} (hF : F₁ = F₂)
    (hG : G₁ = G₂) {e₁ : F₁ ≅ G₁} {e₂ : F₂ ≅ G₂}
    (h : ∀ x, HEq (e₁.hom.toNatTrans.app x) (e₂.hom.toNatTrans.app x)) : HEq e₁ e₂ := by
  subst hF hG
  apply heq_of_eq
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext x
  exact eq_of_heq (h x)

/-- Transporting a morphism along endpoint equalities is composing with `eqToHom`. -/
theorem hom_cast_eq {C : Type*} [Category C] {a a' b b' : C} (ha : a = a') (hb : b = b')
    (m : a ⟶ b) : (ha ▸ (hb ▸ m : a ⟶ b')) = eqToHom ha.symm ≫ m ≫ eqToHom hb := by
  subst ha hb
  simp

/-- A map whose values lie in the strict image of a fully faithful map lifts strictly. -/
theorem strictLiftStrongTrans {A B C : StackInGroupoids.{0}}
    (j : StackInGroupoids.Hom B C) (hf : ∀ b, (j.app b).toFunctor.Full ∧ (j.app b).toFunctor.Faithful)
    (p : StackInGroupoids.Hom A C)
    (hp : ∀ b x, ∃ y, (j.app b).toFunctor.obj y = (p.app b).toFunctor.obj x) :
    ∃ q : StackInGroupoids.Hom A B, q.vcomp j = p := by
  have hff : ∀ X : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (j.app X).toFunctor.FullyFaithful := by
    intro X
    have := (hf X).1
    have := (hf X).2
    exact Functor.FullyFaithful.ofFullyFaithful _
  obtain ⟨s, ⟨e⟩⟩ := exists_strongTrans_lift_of_fullyFaithful p j hff (fun X x => by
    obtain ⟨y, hy⟩ := hp X x
    exact ⟨y, ⟨eqToIso hy⟩⟩)
  -- Strict fibre functors, packaged with their object and map equations.
  have hbpack : ∀ X : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ∃ bX : ↥(A.toSchPseudofunctor.obj X) ⥤ ↥(B.toSchPseudofunctor.obj X),
        ∃ ho : ∀ x, (j.app X).toFunctor.obj (bX.obj x) = (p.app X).toFunctor.obj x,
          ∀ {x y} (f : x ⟶ y), (j.app X).toFunctor.map (bX.map f) =
            eqToHom (ho x) ≫ (p.app X).toFunctor.map f ≫ eqToHom (ho y).symm := by
    intro X
    choose o ho using fun x => hp X x
    refine ⟨{ obj := o
              map := fun {x y} f => (hff X).preimage
                (eqToHom (ho x) ≫ (p.app X).toFunctor.map f ≫ eqToHom (ho y).symm)
              map_id := fun x => (hff X).map_injective (by simp)
              map_comp := fun f g => (hff X).map_injective (by simp) }, ho, fun f => by simp⟩
  choose bX ho hmap using hbpack
  have hbX : ∀ X, bX X ⋙ (j.app X).toFunctor = (p.app X).toFunctor := fun X =>
    CategoryTheory.Functor.ext (ho X) (fun x y f => by simp [hmap X f])
  have hbCat : ∀ X, (bX X).toCatHom ≫ j.app X = p.app X := fun X =>
    Cat.Hom.ext (by simp only [Cat.Hom.comp_toFunctor, Functor.toCatHom_toFunctor]; exact hbX X)
  -- Component isos lifting `e`, packaged with their defining equation.
  have hipack : ∀ X : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ∃ i : s.app X ≅ (bX X).toCatHom,
        (∀ x, (j.app X).toFunctor.map (i.hom.toNatTrans.app x) ≫ eqToHom (ho X x) =
          (Pseudofunctor.StrongTrans.isoApp e X).hom.toNatTrans.app x) ∧
        ∀ x, (j.app X).toFunctor.map (i.inv.toNatTrans.app x) =
          eqToHom (ho X x) ≫ (Pseudofunctor.StrongTrans.isoApp e X).inv.toNatTrans.app x := by
    intro X
    refine ⟨Cat.Hom.isoMk
      { hom := { app := (fun x => (hff X).preimage
                          ((Pseudofunctor.StrongTrans.isoApp e X).hom.toNatTrans.app x ≫
                            eqToHom (ho X x).symm))
                 naturality := ?_ }
        inv := { app := (fun x => (hff X).preimage
                          (eqToHom (ho X x) ≫
                            (Pseudofunctor.StrongTrans.isoApp e X).inv.toNatTrans.app x))
                 naturality := ?_ }
        hom_inv_id := ?_
        inv_hom_id := ?_ }, fun x => by simp [Category.assoc], fun x => by simp⟩
    · intro x y f
      have hnat := (Pseudofunctor.StrongTrans.isoApp e X).hom.toNatTrans.naturality f
      simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_map] at hnat
      apply (hff X).map_injective
      simp only [CategoryTheory.Functor.map_comp, Functor.FullyFaithful.map_preimage, hmap X f,
        ← Category.assoc]
      simpa using congrArg (· ≫ eqToHom (ho X y).symm) hnat
    · intro x y f
      have hnat := (Pseudofunctor.StrongTrans.isoApp e X).inv.toNatTrans.naturality f
      simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_map] at hnat
      apply (hff X).map_injective
      simp [hmap X f]
    · ext x
      apply (hff X).map_injective
      have hcc := congrArg (fun α => α.toNatTrans.app x)
        (Pseudofunctor.StrongTrans.isoApp e X).hom_inv_id
      simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.isoApp_inv] at hcc
      simp [hcc]
    · ext x
      apply (hff X).map_injective
      have hcc := congrArg (fun α => α.toNatTrans.app x)
        (Pseudofunctor.StrongTrans.isoApp e X).inv_hom_id
      simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.isoApp_inv] at hcc
      simpa [Category.assoc] using
        congrArg (fun g => eqToHom (ho X x) ≫ g ≫ eqToHom (ho X x).symm) hcc
  choose i hi_comp hi_inv_comp using hipack
  refine ⟨strongTransReplace s (fun X => ⟨(bX X).toCatHom, i X⟩), ?_⟩
  apply strongTrans_ext_heq
  · exact hbCat
  · intro a b f
    apply catIso_heq_of_app_heq
      (congrArg (fun u => A.toSchPseudofunctor.map f ≫ u) (hbCat b))
      (congrArg (fun u => u ≫ C.toSchPseudofunctor.map f) (hbCat a))
    intro x
    let y := (A.toSchPseudofunctor.map f).toFunctor.obj x
    have hconj := congrArg (fun e => e.hom.toNatTrans.app x) (strongTrans_naturality_conj e f)
    simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app, Iso.symm_hom] at hconj
    apply heq_of_eqRec_eqRec_eq (ho b y)
      (congrArg (C.toSchPseudofunctor.map f).toFunctor.obj (ho a x))
    rw [hom_cast_eq]
    refine Eq.trans ?_ hconj
    have hn := Pseudofunctor.StrongTrans.naturalityObjIso_hom_naturality_assoc j f
      ((i a).hom.toNatTrans.app x)
      (eqToHom (congrArg (C.toSchPseudofunctor.map f).toFunctor.obj (ho a x)))
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hn
    have hh := congrArg (C.toSchPseudofunctor.map f).toFunctor.map (hi_comp a x)
    rw [Functor.map_comp, eqToHom_map] at hh
    have hc := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (strongTransReplace s (fun X => ⟨(bX X).toCatHom, i X⟩)) j f x
    refine Eq.trans (congrArg (fun g => eqToHom (ho b y).symm ≫ g ≫
      eqToHom (congrArg (C.toSchPseudofunctor.map f).toFunctor.obj (ho a x))) hc) ?_
    change eqToHom (ho b y).symm ≫
      ((j.app b).toFunctor.map ((i b).inv.toNatTrans.app y ≫
        (s.naturality f).hom.toNatTrans.app x ≫
          (B.toSchPseudofunctor.map f).toFunctor.map ((i a).hom.toNatTrans.app x)) ≫
        (j.naturality f).hom.toNatTrans.app ((bX a).obj x)) ≫
        eqToHom (congrArg (C.toSchPseudofunctor.map f).toFunctor.obj (ho a x)) =
      (Pseudofunctor.StrongTrans.isoApp e b).inv.toNatTrans.app y ≫
        ((j.app b).toFunctor.map ((s.naturality f).hom.toNatTrans.app x) ≫
          (j.naturality f).hom.toNatTrans.app ((s.app a).toFunctor.obj x)) ≫
        (C.toSchPseudofunctor.map f).toFunctor.map
          ((Pseudofunctor.StrongTrans.isoApp e a).hom.toNatTrans.app x)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hi_inv_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine congrArg ((Pseudofunctor.StrongTrans.isoApp e b).inv.toNatTrans.app y ≫ ·) ?_
    refine congrArg ((j.app b).toFunctor.map ((s.naturality f).hom.toNatTrans.app x) ≫ ·) ?_
    exact hn.trans (congrArg ((j.naturality f).hom.toNatTrans.app ((s.app a).toFunctor.obj x) ≫ ·) hh)

end HodgeAtoms

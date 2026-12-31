module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Initiality transfer for a descended morphism along a well-nigh affine presentation: if
`w : W ⟶ h_Y` restricts along `v` to `q : V ⟶ Y` on points, and every morphism `V ⟶ A` to an
affine scheme agreeing on isomorphic `V`-points factors uniquely through `q`, then `w` is
initial among morphisms from `W` to stacks of affine schemes. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_invariant_sections_descent_initial"]
theorem wellNighAffine_coarseInduced_etale_invariantSections_descent_initial
    (W : StackInGroupoids.{u})
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (Y : Scheme.{u}) (q : V ⟶ Y)
    (w : StackInGroupoids.Hom W (schemeStack Y))
    (hcompat : ∀ (S : Scheme.{u}) (s : S ⟶ V),
      pt (yoneda.obj Y) (((v.vcomp w).app ⟨op S⟩).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨s⟩⟩)) = s ≫ q)
    (hFactor : ∀ (A : Scheme.{u}) (_hA : IsAffine A) (phi' : V ⟶ A),
      (∀ {S : Scheme.{u}} {b₁ b₂ : S ⟶ V}
        {M₁ M₂ : (schemeStack V).toSchPseudofunctor.obj ⟨op S⟩},
        pt (yoneda.obj V) M₁ = b₁ → pt (yoneda.obj V) M₂ = b₂ →
        ((v.app ⟨op S⟩).toFunctor.obj M₁ ≅ (v.app ⟨op S⟩).toFunctor.obj M₂) →
        b₁ ≫ phi' = b₂ ≫ phi') →
      ∃! d : Y ⟶ A, q ≫ d = phi') :
    ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : Y ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (ofPresheafHom (yoneda.map d))) h) := by
  intro A _hA h
  let phi : V ⟶ A :=
    pt (yoneda.obj A) (((v.vcomp h).app ⟨Opposite.op V⟩).toFunctor.obj
      (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩))
  have hPointV : ∀ (Y : Scheme.{u}) (b : Y ⟶ V),
      pt (yoneda.obj A) (((v.vcomp h).app ⟨Opposite.op Y⟩).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Y⟩ from ⟨⟨b⟩⟩)) = b ≫ phi := by
    intro Y b
    let eta := v.vcomp h
    have hNat : ((eta.app ⟨Opposite.op Y⟩).toFunctor.obj
          (((schemeStack V).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩))) ≅
          (((schemeStack A).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((eta.app ⟨Opposite.op V⟩).toFunctor.obj
              (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩))) :=
      (Cat.Hom.toNatIso (eta.naturality b.op.toLoc)).app
        (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩)
    have hF : ((schemeStack V).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩) =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Y⟩ from ⟨⟨b⟩⟩) := by
      apply ULift.ext; apply CategoryTheory.Discrete.ext
      show (yoneda.obj V).map (Opposite.op b) (𝟙 V) = b
      simp
    have hG : ((schemeStack A).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          ((eta.app ⟨Opposite.op V⟩).toFunctor.obj
            (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩)) =
        (show (schemeStack A).toSchPseudofunctor.obj ⟨Opposite.op Y⟩ from ⟨⟨b ≫ phi⟩⟩) := by
      apply ULift.ext; apply CategoryTheory.Discrete.ext
      show (yoneda.obj A).map (Opposite.op b) phi = b ≫ phi
      simp
    rw [hF, hG] at hNat
    exact hom_eq (yoneda.obj A) hNat.hom
  have hagree : ∀ {S : Scheme.{u}} {b₁ b₂ : S ⟶ V}
      {M₁ M₂ : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op S⟩},
      pt (yoneda.obj V) M₁ = b₁ → pt (yoneda.obj V) M₂ = b₂ →
      ((v.app ⟨Opposite.op S⟩).toFunctor.obj M₁ ≅
        (v.app ⟨Opposite.op S⟩).toFunctor.obj M₂) →
      b₁ ≫ phi = b₂ ≫ phi := by
    intro S b₁ b₂ M₁ M₂ hb₁ hb₂ iso
    have hEq : pt (yoneda.obj A) (((v.vcomp h).app ⟨Opposite.op S⟩).toFunctor.obj M₁) =
        pt (yoneda.obj A) (((v.vcomp h).app ⟨Opposite.op S⟩).toFunctor.obj M₂) :=
      hom_eq (yoneda.obj A) ((h.app ⟨Opposite.op S⟩).toFunctor.mapIso iso).hom
    have e₁ : M₁ = (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op S⟩ from ⟨⟨b₁⟩⟩) :=
      ULift.ext (CategoryTheory.Discrete.ext hb₁)
    have e₂ : M₂ = (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op S⟩ from ⟨⟨b₂⟩⟩) :=
      ULift.ext (CategoryTheory.Discrete.ext hb₂)
    rw [e₁, e₂] at hEq
    rw [hPointV S b₁, hPointV S b₂] at hEq
    exact hEq
  obtain ⟨d, hdQ, hdUniq⟩ := hFactor A _hA phi hagree
  have hDescendUniqA : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T) [Flat p]
      [LocallyOfFinitePresentation p] [Surjective p] {ψ₁ ψ₂ : T ⟶ A},
      p ≫ ψ₁ = p ≫ ψ₂ → ψ₁ = ψ₂ := by
    intro T Z p hFlat hLfp hSurj ψ₁ ψ₂ h
    have hP : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj A) :=
      (isSheaf_iff_isSheaf_of_type _ (yoneda.obj A)).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    have hP' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj A) :=
      (isSheaf_iff_isSheaf_of_type _ _).1 hP
    have hr : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
    have hsep : Presieve.IsSeparatedFor (yoneda.obj A)
        (Sieve.generate (Presieve.singleton p)).arrows :=
      hP'.isSeparated _ hr
    have hsep' : Presieve.IsSeparatedFor (yoneda.obj A) (Presieve.singleton p) :=
      Presieve.isSeparatedFor_iff_generate.mpr hsep
    exact Presieve.isSeparatedFor_singleton.mp hsep' h
  have hPointEq : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      pt (yoneda.obj Y) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ d =
        pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
    intro T x
    obtain ⟨Rx, Z, e, p, hp_eq, _hFin, hFlat, hLfp, hSurj⟩ :=
      hv T (pointTrans W.toSchPseudofunctor T x)
    let a : Z ⟶ V := (e.hom ≫ Rx.toSource).app (Opposite.op Z) (𝟙 Z)
    have ha : yoneda.map a = e.hom ≫ Rx.toSource := by
      apply CategoryTheory.NatTrans.ext
      ext Y g
      have hnat := (e.hom ≫ Rx.toSource).naturality (Opposite.op g)
      have h1 := congrArg (fun h => h (𝟙 Z)) hnat
      show g ≫ ((e.hom ≫ Rx.toSource).app (Opposite.op Z) (𝟙 Z)) = _
      simpa using h1.symm
    have hp : e.hom ≫ Rx.toBase = yoneda.map p := hp_eq
    haveI : Flat p := hFlat
    haveI : LocallyOfFinitePresentation p := hLfp
    haveI : Surjective p := hSurj
    apply hDescendUniqA p
    have eL : p ≫ (pt (yoneda.obj Y) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ d) =
        a ≫ phi := by
      have hNatW : ((w.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) ≅
          (((schemeStack Y).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
            ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) :=
        (Cat.Hom.toNatIso (w.naturality p.op.toLoc)).app x
      have hptW : pt (yoneda.obj Y) ((w.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) =
          p ≫ pt (yoneda.obj Y) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
        have hpt1 : pt (yoneda.obj Y)
            (((schemeStack Y).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
              ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
            p ≫ pt (yoneda.obj Y) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
          show (yoneda.obj Y).map (Opposite.op p)
            (pt (yoneda.obj Y) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) = _
          simp
        exact (hom_eq (yoneda.obj Y) hNatW.hom).trans hpt1
      let hr : Rx.space.obj (Opposite.op Z) := (e.hom.app (Opposite.op Z)) (𝟙 Z)
      let o := Rx.objOf hr
      have hb : pt (yoneda.obj V) o.fst = a := by
        have h1 : Rx.toSource.app (Opposite.op Z) hr = a := by
          have h := congrArg (fun α => (α.app (Opposite.op Z)) (𝟙 Z)) ha
          simpa using h.symm
        exact h1
      have hc : pt (yoneda.obj T) o.snd = p := by
        have h1 : Rx.toBase.app (Opposite.op Z) hr = p := by
          have h := congrArg (fun α => (α.app (Opposite.op Z)) (𝟙 Z)) hp
          simpa using h
        exact h1
      have hT : ((pointTrans W.toSchPseudofunctor T x).app ⟨Opposite.op Z⟩).toFunctor.obj o.snd =
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x := by
        show (W.toSchPseudofunctor.map (pt (yoneda.obj T) o.snd).op.toLoc).toFunctor.obj x = _
        rw [hc]
      have hptEq : pt (yoneda.obj Y) ((w.app ⟨Opposite.op Z⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) = a ≫ q := by
        have hIso : ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst) ≅
            (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x := by
          rw [← hT]
          exact o.iso
        have h1 : pt (yoneda.obj Y) ((w.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst)) = a ≫ q := by
          have eObj : o.fst =
              (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Z⟩ from ⟨⟨a⟩⟩) :=
            ULift.ext (CategoryTheory.Discrete.ext hb)
          rw [eObj]
          exact hcompat Z a
        have h2 := hom_eq (yoneda.obj Y)
          ((w.app ⟨Opposite.op Z⟩).toFunctor.mapIso hIso).hom
        rw [h1] at h2
        exact h2.symm
      calc p ≫ (pt (yoneda.obj Y) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ d)
          = (p ≫ pt (yoneda.obj Y) ((w.app ⟨Opposite.op T⟩).toFunctor.obj x)) ≫ d :=
            (Category.assoc p _ d).symm
        _ = (a ≫ q) ≫ d := by rw [← hptW, hptEq]
        _ = a ≫ phi := by rw [Category.assoc, hdQ]
    have eR : p ≫ pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) = a ≫ phi := by
      let hr : Rx.space.obj (Opposite.op Z) := (e.hom.app (Opposite.op Z)) (𝟙 Z)
      let o := Rx.objOf hr
      have hb : pt (yoneda.obj V) o.fst = a := by
        have h1 : Rx.toSource.app (Opposite.op Z) hr = a := by
          have h := congrArg (fun α => (α.app (Opposite.op Z)) (𝟙 Z)) ha
          simpa using h.symm
        exact h1
      have hc : pt (yoneda.obj T) o.snd = p := by
        have h1 : Rx.toBase.app (Opposite.op Z) hr = p := by
          have h := congrArg (fun α => (α.app (Opposite.op Z)) (𝟙 Z)) hp
          simpa using h
        exact h1
      have hT : ((pointTrans W.toSchPseudofunctor T x).app ⟨Opposite.op Z⟩).toFunctor.obj o.snd =
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x := by
        show (W.toSchPseudofunctor.map (pt (yoneda.obj T) o.snd).op.toLoc).toFunctor.obj x = _
        rw [hc]
      have hNat : ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) ≅
          (((schemeStack A).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
            ((h.app ⟨Opposite.op T⟩).toFunctor.obj x)) :=
        (Cat.Hom.toNatIso (h.naturality p.op.toLoc)).app x
      have hH : pt (yoneda.obj A) ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) =
          p ≫ pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
        have hEq : ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
              ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) ≅
            (((schemeStack A).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
              ((h.app ⟨Opposite.op T⟩).toFunctor.obj x)) := hNat
        have hpt1 : pt (yoneda.obj A) (((schemeStack A).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
              ((h.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
            p ≫ pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
          show (yoneda.obj A).map (Opposite.op p) (pt (yoneda.obj A) ((h.app ⟨Opposite.op T⟩).toFunctor.obj x)) = _
          simp
        exact hom_eq (yoneda.obj A) hEq.hom |>.trans hpt1
      have hIsoH : ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst)) ≅
          ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) := by
        have h1 : ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst) ≅
            ((pointTrans W.toSchPseudofunctor T x).app ⟨Opposite.op Z⟩).toFunctor.obj o.snd :=
            o.iso
        rw [hT] at h1
        exact (h.app ⟨Opposite.op Z⟩).toFunctor.mapIso h1
      have hPtIso : pt (yoneda.obj A) ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst)) =
          pt (yoneda.obj A) ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) :=
        hom_eq (yoneda.obj A) hIsoH.hom
      have hPtV : pt (yoneda.obj A) ((h.app ⟨Opposite.op Z⟩).toFunctor.obj
            ((v.app ⟨Opposite.op Z⟩).toFunctor.obj o.fst)) = a ≫ phi := by
        have hEqObj : o.fst =
            (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op Z⟩ from ⟨⟨a⟩⟩) :=
          ULift.ext (CategoryTheory.Discrete.ext hb)
        rw [hEqObj]
        exact hPointV Z a
      rw [hPtV, hH] at hPtIso
      exact hPtIso.symm
    rw [eL, eR]
  refine ⟨d, ?_, ?_⟩
  · refine ⟨{
      app := fun a => (Cat.Hom.isoMk (NatIso.ofComponents
        (fun xObj => ?_) (fun {X Y} k => by
          apply CategoryTheory.Discrete.hom_eq
          ))).hom
      naturality := by
        intro a b f
        apply CategoryTheory.Cat.Hom₂.ext
        ext xObj
        exact CategoryTheory.Discrete.hom_eq
    }⟩
    ·
      have hEq : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))).app a).toFunctor.obj xObj) =
          pt (yoneda.obj A) ((h.app a).toFunctor.obj xObj) := by
        have h1 : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))).app a).toFunctor.obj xObj) =
            pt (yoneda.obj Y) ((w.app a).toFunctor.obj xObj) ≫ d := rfl
        rw [h1]
        exact hPointEq a.as.unop xObj
      exact CategoryTheory.eqToIso (ULift.ext (CategoryTheory.Discrete.ext hEq))
  · intro d' hMod'
    have hQd' : q ≫ d' = phi := by
      obtain ⟨mod'⟩ := hMod'
      let xV := (v.app ⟨Opposite.op V⟩).toFunctor.obj
        (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩)
      have hIso : (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))).app ⟨Opposite.op V⟩).toFunctor.obj xV) ≅
          ((h.app ⟨Opposite.op V⟩).toFunctor.obj xV) := by
        have hcomp := (mod'.app ⟨Opposite.op V⟩).toNatTrans.app xV
        haveI : IsIso hcomp := inferInstance
        exact ⟨hcomp, inv hcomp, CategoryTheory.IsIso.hom_inv_id hcomp,
          CategoryTheory.IsIso.inv_hom_id hcomp⟩
      have hEq : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))).app ⟨Opposite.op V⟩).toFunctor.obj xV) =
          pt (yoneda.obj A) ((h.app ⟨Opposite.op V⟩).toFunctor.obj xV) :=
        hom_eq (yoneda.obj A) hIso.hom
      have hL : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))).app ⟨Opposite.op V⟩).toFunctor.obj xV) =
          q ≫ d' := by
        have h1 : pt (yoneda.obj A) (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))).app ⟨Opposite.op V⟩).toFunctor.obj xV) =
            pt (yoneda.obj Y) ((w.app ⟨Opposite.op V⟩).toFunctor.obj xV) ≫ d' := rfl
        have h2 : pt (yoneda.obj Y) ((w.app ⟨Opposite.op V⟩).toFunctor.obj xV) = q := by
          have h1 : pt (yoneda.obj Y) ((w.app ⟨Opposite.op V⟩).toFunctor.obj xV) =
              pt (yoneda.obj Y) (((v.vcomp w).app ⟨Opposite.op V⟩).toFunctor.obj
                (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from
                  ⟨⟨𝟙 V⟩⟩)) := rfl
          rw [h1]
          have h := hcompat V (𝟙 V)
          simpa using h
        rw [h1, h2]
      have hR : pt (yoneda.obj A) ((h.app ⟨Opposite.op V⟩).toFunctor.obj xV) = phi := by
        have h1 : pt (yoneda.obj A) ((h.app ⟨Opposite.op V⟩).toFunctor.obj xV) =
            pt (yoneda.obj A) (((v.vcomp h).app ⟨Opposite.op V⟩).toFunctor.obj
              (show (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op V⟩ from ⟨⟨𝟙 V⟩⟩)) := rfl
        rw [h1]
      rw [hL, hR] at hEq
      exact hEq
    exact hdUniq d' hQd'

end HodgeAtoms.Stack

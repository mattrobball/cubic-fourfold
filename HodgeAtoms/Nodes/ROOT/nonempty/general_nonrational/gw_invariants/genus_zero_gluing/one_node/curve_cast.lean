module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

/-- A natural family of component isomorphisms gives an isomorphism after reassociating the target pseudofunctor. -/
theorem isoOfCastStrongTrans {S : Scheme.{0}} {M : SchPseudofunctor.{0}}
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X : U ⟶ (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})}
    {Y' : U ⟶ ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1}}
    (e : (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1}) =
      ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1})
    (h : ∃ eJ : ∀ a, X.app a ≅ Y'.app a,
      ∀ {a b} (f : a ⟶ b),
      U.map f ◁ (eJ b).hom ≫ (Y'.naturality f).hom =
        (X.naturality f).hom ≫ (eJ a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f) :
    Nonempty (Eq.rec (motive := fun P _ => U ⟶ P) X e ≅ Y') := by
  obtain ⟨eJ, heJnat⟩ := h
  have castAppHEq : ∀ {P1 P2 : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (e' : P1 = P2)
      {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (φ : Q ⟶ P1)
      (a : LocallyDiscrete (Over S)ᵒᵖ),
      HEq ((Eq.rec (motive := fun P _ => Q ⟶ P) φ e').app a) (φ.app a) := by
    intro P1 P2 e' Q φ a; subst e'; exact HEq.rfl
  have castNatHEq : ∀ {P1 P2 : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (e' : P1 = P2)
      {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (φ : Q ⟶ P1)
      {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      HEq ((Eq.rec (motive := fun P _ => Q ⟶ P) φ e').naturality f).hom (φ.naturality f).hom := by
    intro P1 P2 e' Q φ a b f; subst e'; exact HEq.rfl
  have hAppJ : ∀ a, (Eq.rec (motive := fun P _ => U ⟶ P) X e).app a = X.app a := by
    intro a
    exact eq_of_heq (castAppHEq e X a)
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun a => eqToIso (hAppJ a) ≪≫ eJ a) (fun {a b} f => by
    have hNatHEq : HEq ((Eq.rec (motive := fun P _ => U ⟶ P) X e).naturality f).hom
        (X.naturality f).hom :=
      castNatHEq e X f
    have hEqOfHEq : ∀ {A B : Cat.{1, 1}} {x1 x2 y1 y2 : A ⟶ B} (hx : x1 = x2) (hy : y1 = y2)
        {u1 : x1 ⟶ y1} {u2 : x2 ⟶ y2}, HEq u1 u2 → eqToHom hx.symm ≫ u1 = u2 ≫ eqToHom hy.symm := by
      rintro A B x1 x2 y1 y2 rfl rfl u1 u2 rfl; simp
    have hcomm := hEqOfHEq
      (congrArg (U.map f ≫ ·) (hAppJ b).symm)
      (congrArg (· ≫ ((Over.forget S).op.toPseudofunctor.comp
        (M.comp catULift.{1})).map f) (hAppJ a).symm)
      hNatHEq.symm
    have hWL : ∀ {x y : U.obj b ⟶
          (((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1}).obj b}
        (he : x = y),
        U.map f ◁ eqToHom he =
          eqToHom (congrArg (U.map f ≫ ·) he) := by
      rintro x y rfl; simp
    have hWR : ∀ {x y : U.obj a ⟶
          ((Over.forget S).op.toPseudofunctor.comp
            (M.comp catULift.{1})).obj a}
        (he : x = y),
        eqToHom he ▷ ((Over.forget S).op.toPseudofunctor.comp
            (M.comp catULift.{1})).map f =
          eqToHom (congrArg (· ≫ ((Over.forget S).op.toPseudofunctor.comp
            (M.comp catULift.{1})).map f) he) := by
      rintro x y rfl; simp
    calc (U.map f) ◁
            ((eqToIso (hAppJ b) ≪≫ eJ b).hom) ≫ (Y'.naturality f).hom
        = (U.map f) ◁ eqToHom (hAppJ b) ≫
            ((U.map f) ◁ (eJ b).hom ≫
              (Y'.naturality f).hom) := by
          simp only [Iso.trans_hom, eqToIso.hom, Bicategory.whiskerLeft_comp, Category.assoc]
      _ = (U.map f) ◁ eqToHom (hAppJ b) ≫
            ((X.naturality f).hom ≫ (eJ a).hom ▷ ((Over.forget S).op.toPseudofunctor.comp
              (M.comp catULift.{1})).map f) := by
          rw [heJnat f]
      _ = ((U.map f) ◁ eqToHom (hAppJ b) ≫
            (X.naturality f).hom) ≫ (eJ a).hom ▷ ((Over.forget S).op.toPseudofunctor.comp
              (M.comp catULift.{1})).map f := by
          rw [Category.assoc]
      _ = (((Eq.rec (motive := fun P _ => U ⟶ P) X e).naturality f).hom ≫
            eqToHom (hAppJ a) ▷ ((Over.forget S).op.toPseudofunctor.comp
              (M.comp catULift.{1})).map f) ≫
            (eJ a).hom ▷ ((Over.forget S).op.toPseudofunctor.comp
              (M.comp catULift.{1})).map f := by
          rw [hWL, hWR, hcomm]
      _ = ((Eq.rec (motive := fun P _ => U ⟶ P) X e).naturality f).hom ≫
            ((eqToIso (hAppJ a) ≪≫ eJ a).hom) ▷
              (((Over.forget S).op.toPseudofunctor.comp
                M).comp catULift.{1}).map f := by
          simp only [Iso.trans_hom, eqToIso.hom, Bicategory.comp_whiskerRight, Category.assoc]
          rfl)⟩

/-- After changing the presentation of the base, the restricted projection still
has a natural comparison with the lift of its restriction. -/
theorem liftedProjectionComponents {S : Scheme.{0}} {M : SchPseudofunctor.{0}}
    {U V : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (p : U ⟶ V)
    {X : U ⟶ (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})}
    {j : V ⟶ (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})}
    {i : V ⟶ ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1}}
    (w : X ≅ p ≫ j)
    (h : ∃ u : ∀ T, j.app T ≅ i.app T,
      ∀ {a b} (f : a ⟶ b),
        V.map f ◁ (u b).hom ≫ (i.naturality f).hom =
          (j.naturality f).hom ≫ (u a).hom ▷
            ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f) :
    ∃ α : ∀ a, X.app a ≅ (p ≫ i).app a,
      ∀ {a b} (f : a ⟶ b),
        U.map f ◁ (α b).hom ≫ ((p ≫ i).naturality f).hom =
          (X.naturality f).hom ≫ (α a).hom ▷
            ((Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1})).map f := by
  have e : (Over.forget S).op.toPseudofunctor.comp (M.comp catULift.{1}) =
      ((Over.forget S).op.toPseudofunctor.comp M).comp catULift.{1} := by
    dsimp only [Pseudofunctor.comp]
    congr 1
    · funext a; ext; simp; rfl
    · funext a b c f g; ext; simp; rfl
  have transfer {A B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}} (q : A = B)
      (Z : U ⟶ A) (f : V ⟶ A) (v : Z ≅ p ≫ f) :
      ∃ Z' : U ⟶ B, HEq Z' Z ∧ Nonempty (Z' ≅ p ≫
        Eq.rec (motive := fun G _ => V ⟶ G) f q) := by
    subst q
    exact ⟨Z, HEq.rfl, ⟨v⟩⟩
  obtain ⟨Z, hZ, ⟨v⟩⟩ := transfer e X j w
  obtain ⟨u⟩ := isoOfCastStrongTrans (M := M) (X := j) (Y' := i) e h
  exact strongTrans_of_heq_iso_public (M := M) (X := X) (Y := p ≫ i) hZ
    ⟨v ≪≫ whiskerLeftIso p u⟩

end HodgeAtoms.Stack

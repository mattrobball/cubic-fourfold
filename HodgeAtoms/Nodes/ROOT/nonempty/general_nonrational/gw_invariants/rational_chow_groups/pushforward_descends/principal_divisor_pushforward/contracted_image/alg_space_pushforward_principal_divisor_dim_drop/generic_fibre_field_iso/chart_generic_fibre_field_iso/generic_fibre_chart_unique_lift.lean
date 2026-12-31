module

public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.«def».stack_layer.openImmersion_presheaf_cancel
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Unique lift for the scheme chart of a represented 2-fibre product over a point of an open
scheme chart of an algebraic space: if two scheme morphisms `f₁, f₂ : T ⟶ F` have isomorphic
images in `X` under the first projection chart `pF`, then `f₁ = f₂`. -/
theorem genericFibreChart_unique_lift
    {X : StackInGroupoids.{u}}
    {M₂ : AlgSpace.{u}}
    {B : Scheme.{u}} {x : B}
    {jB : yoneda.obj B ⟶ M₂.obj}
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    {φsrc : X.toSchPseudofunctor.StrongTrans (ofAlgSpace M₂).toSchPseudofunctor}
    (R : SpaceRep φsrc
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (B.fromSpecResidueField x) ≫ jB)))
    {F : Scheme.{u}} (e : yoneda.obj F ≅ R.space)
    (pF : StackInGroupoids.Hom (schemeStack F) X)
    (hpF : ∀ {S : Scheme.{u}} (u : S ⟶ F),
      (pF.app (.mk (op S))).toFunctor.obj
        (show (schemeStack F).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨u⟩⟩) =
        ((R.equiv (op S)).obj ⟨⟨e.hom.app (op S) u⟩⟩).fst)
    {T : Scheme.{u}} (f₁ f₂ : T ⟶ F)
    (h : Nonempty
      ((pF.app (.mk (op T))).toFunctor.obj
          (show (schemeStack F).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f₁⟩⟩) ≅
        (pF.app (.mk (op T))).toFunctor.obj
          (show (schemeStack F).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f₂⟩⟩))) :
    f₁ = f₂ := by
  obtain ⟨α⟩ := h
  let tB : (schemeStack (Spec (B.residueField x))).toSchPseudofunctor.StrongTrans
      (ofAlgSpace M₂).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (B.fromSpecResidueField x) ≫ jB)
  let r₁ : R.space.obj (op T) := e.hom.app (op T) f₁
  let r₂ : R.space.obj (op T) := e.hom.app (op T) f₂
  let c₁ := (R.equiv (op T)).obj
    (show (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op T⟩ from ⟨⟨r₁⟩⟩)
  let c₂ := (R.equiv (op T)).obj
    (show (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op T⟩ from ⟨⟨r₂⟩⟩)
  have hα : c₁.fst ≅ c₂.fst :=
    (eqToIso (hpF f₁)).symm.trans (α.trans (eqToIso (hpF f₂)))
  let b₁ : T ⟶ Spec (B.residueField x) :=
    pt (yoneda.obj (Spec (B.residueField x))) c₁.snd
  let b₂ : T ⟶ Spec (B.residueField x) :=
    pt (yoneda.obj (Spec (B.residueField x))) c₂.snd
  have hpt1 : pt M₂.obj ((φsrc.app ⟨op T⟩).toFunctor.obj c₁.fst) =
      pt M₂.obj ((tB.app ⟨op T⟩).toFunctor.obj c₁.snd) :=
    hom_eq M₂.obj c₁.iso.hom
  have hpt2 : pt M₂.obj ((φsrc.app ⟨op T⟩).toFunctor.obj c₂.fst) =
      pt M₂.obj ((tB.app ⟨op T⟩).toFunctor.obj c₂.snd) :=
    hom_eq M₂.obj c₂.iso.hom
  have hpt12 : pt M₂.obj ((φsrc.app ⟨op T⟩).toFunctor.obj c₁.fst) =
      pt M₂.obj ((φsrc.app ⟨op T⟩).toFunctor.obj c₂.fst) :=
    hom_eq M₂.obj ((φsrc.app ⟨op T⟩).toFunctor.map hα.hom)
  have htEq : pt M₂.obj ((tB.app ⟨op T⟩).toFunctor.obj c₁.snd) =
      pt M₂.obj ((tB.app ⟨op T⟩).toFunctor.obj c₂.snd) :=
    hpt1.symm.trans (hpt12.trans hpt2)
  have hjEq : jB.app (op T) (b₁ ≫ B.fromSpecResidueField x) =
      jB.app (op T) (b₂ ≫ B.fromSpecResidueField x) := htEq
  have hyon : yoneda.map (b₁ ≫ B.fromSpecResidueField x) ≫ jB =
      yoneda.map (b₂ ≫ B.fromSpecResidueField x) ≫ jB := by
    apply yonedaEquiv.injective
    simpa [yonedaEquiv] using hjEq
  have hcomp : b₁ ≫ B.fromSpecResidueField x = b₂ ≫ B.fromSpecResidueField x :=
    openImmersion_presheaf_cancel hjB_open hyon
  have hb : b₁ = b₂ := (cancel_mono (B.fromSpecResidueField x)).1 hcomp
  have hsnd : c₁.snd = c₂.snd :=
    (Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj (Spec (B.residueField x))) (op T)).apply_eq_iff_eq.mp hb
  let β : c₁ ⟶ c₂ :=
    { fst := hα.hom
      snd := eqToHom hsnd
      w := Subsingleton.elim _ _ }
  have := R.isEquivalence (op T)
  let m : (show (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op T⟩ from ⟨⟨r₁⟩⟩) ⟶
      (show (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op T⟩ from ⟨⟨r₂⟩⟩) :=
    (R.equiv (op T)).preimage β
  have hr : r₁ = r₂ := hom_eq R.space m
  have he1 : e.inv.app (op T) r₁ = f₁ :=
    ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op T)) f₁
  have he2 : e.inv.app (op T) r₂ = f₂ :=
    ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op T)) f₂
  exact he1.symm.trans ((congrArg (e.inv.app (op T)) hr).trans he2)

end HodgeAtoms.Stack

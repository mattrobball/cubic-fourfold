module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If every object `y` of the fibre `E(S)` is the first component of an object of the
categorical pullback of `π_S` and a chart map, and those pullbacks are locally `u`-small, then
every hom set of `E(S)` with target `y` is `u`-small. -/
@[blueprint "local_smallness_chart_bound"]
theorem hom_small_of_chart_object
    {X : StackInGroupoids.{u}} {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    (π : E ⟶ X.toSchPseudofunctor.comp catULift.{u + 1})
    {S : Scheme.{u}} (x y : (E.obj ⟨op S⟩))
    (hP : ∀ (i : I), LocallySmall.{u}
      (CategoryTheory.Limits.CategoricalPullback (π.app ⟨op S⟩).toFunctor
        ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor))
    (htriv : ∃ (i : I) (u : CategoryTheory.Limits.CategoricalPullback (π.app ⟨op S⟩).toFunctor
      ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor), u.fst = y) :
    Small.{u} (x ⟶ y) := by
  classical
  obtain ⟨i, w, hw⟩ := htriv
  let F := (π.app ⟨op S⟩).toFunctor
  let G := ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
  let C := CategoryTheory.Limits.CategoricalPullback F G
  let z : C :=
    { fst := y
      snd := w.snd
      iso := (F.mapIso (eqToIso hw.symm)).trans w.iso }
  let gIso (g : F.obj x ⟶ F.obj y) : F.obj x ≅ F.obj y :=
    { hom := g
      inv := ULift.up (inv g.down)
      hom_inv_id := by
        apply ULift.ext
        exact IsIso.hom_inv_id _
      inv_hom_id := by
        apply ULift.ext
        exact IsIso.inv_hom_id _ }
  have hgIso_hom (g : F.obj x ⟶ F.obj y) : (gIso g).hom = g := by
    rfl
  let c (g : F.obj x ⟶ F.obj y) : C :=
    { fst := x
      snd := w.snd
      iso := (gIso g).trans z.iso }
  let encode (f : x ⟶ y) : Σ g : F.obj x ⟶ F.obj y, c g ⟶ z :=
    ⟨F.map f, ⟨f, 𝟙 w.snd, by simp [c, z, hgIso_hom]⟩⟩
  let decode (q : Σ g : F.obj x ⟶ F.obj y, c g ⟶ z) : x ⟶ y := q.2.fst
  have hdecode (f : x ⟶ y) : decode (encode f) = f := rfl
  have hencode : Function.Injective encode := by
    intro f₁ f₂ h
    calc
      f₁ = decode (encode f₁) := (hdecode f₁).symm
      _ = decode (encode f₂) := congrArg decode h
      _ = f₂ := hdecode f₂
  have hbase : Small.{u} (F.obj x ⟶ F.obj y) := by
    apply small_of_injective (f := fun g => g.down)
    intro g₁ g₂ h
    exact ULift.ext h
  have hfib (g : F.obj x ⟶ F.obj y) : Small.{u} (c g ⟶ z) :=
    (hP i).hom_small (c g) z
  have htotal : Small.{u} (Σ g : F.obj x ⟶ F.obj y, c g ⟶ z) :=
    @small_sigma (F.obj x ⟶ F.obj y) (fun g => c g ⟶ z) hbase hfib
  exact @small_of_injective _ _ htotal encode hencode

end HodgeAtoms.Stack

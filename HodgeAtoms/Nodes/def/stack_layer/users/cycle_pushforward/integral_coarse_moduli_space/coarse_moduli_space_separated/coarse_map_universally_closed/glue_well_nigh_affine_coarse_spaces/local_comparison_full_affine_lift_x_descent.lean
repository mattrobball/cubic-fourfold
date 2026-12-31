module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Descent.IsStack

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Morphisms in a stack in groupoids descend along a flat, locally finitely
presented, surjective morphism of schemes: a morphism between pullbacks that
agrees on overlaps (in the form of a morphism of descent data) comes from a
morphism downstairs. This is full faithfulness of restriction to descent data
for a prestack (`Pseudofunctor.fullyFaithfulToDescentData`), applied to the
fppf stack condition on `W`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_lift_x_descent"]
theorem glueWellNighAffine_localComparison_full_affine_liftX_descent
    {W : StackInGroupoids.{u}} {B B' : Scheme.{u}} (p : B' ⟶ B)
    (hflat : Flat p) (hlfp : LocallyOfFinitePresentation p) (hsurj : Surjective p)
    (z z' : W.toSchPseudofunctor.obj ⟨op B⟩)
    (γ' : (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z ⟶
      (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z')
    (hcompat : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ B) (f₁ f₂ : Y ⟶ B')
      (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q),
      (W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map γ' ≫
          (CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) z').hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ =
        (CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) z).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ ≫
          (W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map γ') :
    ∃ γ : z ⟶ z', (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.map γ = γ' := by
  haveI : W.toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
    W.isStack.toIsPrestack
  haveI : Flat p := hflat
  haveI : LocallyOfFinitePresentation p := hlfp
  haveI : Surjective p := hsurj
  have hcov : Sieve.ofArrows (fun _ : Unit => B') (fun _ => p) ∈
      Scheme.fppfTopology B := by
    have hpre : Presieve.ofArrows (fun _ : Unit => B') (fun _ => p) ∈
        Scheme.fppfPrecoverage B :=
      (Scheme.ofArrows_mem_precoverage_iff _).2
        ⟨fun t => by
          obtain ⟨y, hy⟩ := p.surjective t
          exact ⟨Unit.unit, y, hy⟩, fun _ => ⟨hflat, hlfp⟩⟩
    exact Precoverage.generate_mem_toGrothendieck hpre
  let ff := Pseudofunctor.fullyFaithfulToDescentData
    (F := W.toSchPseudofunctor) (f := fun _ : Unit => p) hcov
  obtain ⟨γ, hγ⟩ := (ff.map_bijective z z').2
    (CategoryTheory.Pseudofunctor.DescentData.Hom.mk (fun _ => γ') (by
      intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
      cases i₁
      cases i₂
      exact hcompat q f₁ f₂ hf₁ hf₂))
  refine ⟨γ, ?_⟩
  have hhom := congrArg CategoryTheory.Pseudofunctor.DescentData.Hom.hom hγ
  exact congrFun hhom ()

end HodgeAtoms.Stack

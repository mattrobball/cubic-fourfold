module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import Mathlib.CategoryTheory.Whiskering

/-!
# Descending an isomorphism along a fibrewise fully faithful map, componentwise
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {F G H : SchPseudofunctor.{u}} {η θ : F ⟶ G} {l : G ⟶ H}

/-- The component at `a` of an isomorphism `Δ : η ≫ l ≅ θ ≫ l`, as an isomorphism
in `Cat`. -/
def liftedCellComponentIso (Δ : η ≫ l ≅ θ ≫ l) (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (η ≫ l).app a ≅ (θ ≫ l).app a :=
  ⟨Δ.hom.as.app a, Δ.inv.as.app a,
    congrArg (fun m => m.as.app a) Δ.hom_inv_id,
    congrArg (fun m => m.as.app a) Δ.inv_hom_id⟩

/-- The component at `a`, descended along the fully faithful functor `(l.app a)`, of
`Δ : η ≫ l ≅ θ ≫ l`. -/
noncomputable def liftedCellAppIso
    (hl : ∀ a, (l.app a).toFunctor.Full) (hl' : ∀ a, (l.app a).toFunctor.Faithful) (Δ : η ≫ l ≅ θ ≫ l)
    (a : LocallyDiscrete Scheme.{u}ᵒᵖ) : η.app a ≅ θ.app a := by
  have : (l.app a).toFunctor.Full := hl a
  have : (l.app a).toFunctor.Faithful := hl' a
  exact Cat.Hom.isoMk
    (((Functor.FullyFaithful.ofFullyFaithful (l.app a).toFunctor).whiskeringRight
      ↥(F.obj a)).preimageIso (Cat.Hom.toNatIso (liftedCellComponentIso Δ a)))

/-- Applying `(l.app a)` to the descended component at `x` gives the component
of `Δ` at `x`. -/
theorem liftedCellAppIso_map_app
    (hl : ∀ a, (l.app a).toFunctor.Full) (hl' : ∀ a, (l.app a).toFunctor.Faithful) (Δ : η ≫ l ≅ θ ≫ l)
    (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj a) :
    (l.app a).toFunctor.map (((liftedCellAppIso hl hl' Δ a).hom.toNatTrans).app x) =
      ((Δ.hom.as.app a).toNatTrans).app x := by
  have : (l.app a).toFunctor.Full := hl a
  have : (l.app a).toFunctor.Faithful := hl' a
  have h := congrArg (fun m => m.app x)
    (((Functor.FullyFaithful.ofFullyFaithful (l.app a).toFunctor).whiskeringRight
      ↥(F.obj a)).map_preimage (Cat.Hom.toNatIso (liftedCellComponentIso Δ a)).hom)
  simpa [liftedCellAppIso, liftedCellComponentIso] using h

/-- Naturality of the descended components: the condition required by
`Pseudofunctor.StrongTrans.isoMk`. -/
theorem liftedCellAppIso_naturality
    (hl : ∀ a, (l.app a).toFunctor.Full) (hl' : ∀ a, (l.app a).toFunctor.Faithful) (Δ : η ≫ l ≅ θ ≫ l)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) :
    F.map f ◁ (liftedCellAppIso hl hl' Δ b).hom ≫ (θ.naturality f).hom =
      (η.naturality f).hom ≫ (liftedCellAppIso hl hl' Δ a).hom ▷ G.map f := by
  apply Cat.Hom₂.ext
  ext x
  have : (l.app b).toFunctor.Faithful := hl' b
  apply (l.app b).toFunctor.map_injective
  have hΔ := congrArg (fun m => m.toNatTrans.app x) (Δ.hom.as.naturality f)
  have hnat := (l.naturality f).hom.toNatTrans.naturality
    (((liftedCellAppIso hl hl' Δ a).hom.toNatTrans).app x)
  simp [liftedCellAppIso_map_app hl hl' Δ] at hΔ hnat ⊢
  apply (cancel_mono (((l.naturality f).hom.toNatTrans).app
    ((θ.app a).toFunctor.obj x))).mp
  rw [Category.assoc, Category.assoc, hnat, hΔ]

/-- An isomorphism between composites with `l` descends along `l` when `l` is
fully faithful on every fibre, and whiskering the descended isomorphism by `l`
recovers the original. -/
theorem exists_whiskerRightIso_eq_of_fullyFaithful
    (hl : ∀ a, (l.app a).toFunctor.Full) (hl' : ∀ a, (l.app a).toFunctor.Faithful) (Δ : η ≫ l ≅ θ ≫ l) :
    ∃ c' : η ≅ θ, Bicategory.whiskerRightIso c' l = Δ := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk (liftedCellAppIso hl hl' Δ)
    (liftedCellAppIso_naturality hl hl' Δ), ?_⟩
  apply Iso.ext
  ext a
  simp [liftedCellAppIso_map_app hl hl' Δ]

end HodgeAtoms.Stack

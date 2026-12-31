module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two maps to a scheme agree if they agree on the pullback along
each arrow of a covering sieve on the base of their source. -/
theorem forgettingHom_ext_fppf {S Z : Scheme.{u}} {P : Scheme.{u}ᵒᵖ ⥤ Type u}
    (p : P ⟶ yoneda.obj S) {R : Sieve S} (hR : R ∈ Scheme.fppfTopology S)
    {a b : P ⟶ yoneda.obj Z}
    (h : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ S), R g →
      pullback.fst p (yoneda.map g) ≫ a = pullback.fst p (yoneda.map g) ≫ b) :
    a = b := by
  have sep := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fppfTopology) (yoneda.obj Z)).isSeparated
  apply NatTrans.ext
  funext T
  obtain ⟨T⟩ := T
  apply ConcreteCategory.hom_ext
  intro x
  let z : yoneda.obj T ⟶ P := yonedaEquiv.symm x
  let f := yoneda.preimage (z ≫ p)
  apply (sep _ (Scheme.fppfTopology.pullback_stable f hR)).ext
  intro V g hg
  let t := pullback.lift (yoneda.map g ≫ z) (𝟙 (yoneda.obj V))
    (show (yoneda.map g ≫ z) ≫ p = 𝟙 _ ≫ yoneda.map (g ≫ f) by
      rw [Category.assoc, Category.id_comp, yoneda.map_comp]; unfold f; rw [Functor.map_preimage])
  have hh := congrArg (fun m => t ≫ m) (h (g ≫ f) hg)
  dsimp only [t] at hh
  rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc] at hh
  rw [Category.assoc, Category.assoc] at hh
  have e := congrArg yonedaEquiv hh
  rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality,
    yonedaEquiv_comp, yonedaEquiv_comp] at e
  simpa only [z, Equiv.apply_symm_apply] using e

end HodgeAtoms.Stack

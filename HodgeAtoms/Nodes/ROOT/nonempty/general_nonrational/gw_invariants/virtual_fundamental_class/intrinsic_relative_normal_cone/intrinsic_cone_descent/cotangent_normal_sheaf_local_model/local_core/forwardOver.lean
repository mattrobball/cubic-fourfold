module
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLift.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section
open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

universe u v w t s t' s'

set_option backward.isDefEq.respectTransparency false in
/-- The base equation for a comparison of total presentations determines
the projected components of its lift to a modification. -/
theorem chartForwardIso_over
    {C : Type u} [Category.{v} C] {D : Type t} [Category.{s} D]
    {B : Type t'} [Category.{s'} B]
    {F G X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u}}
    (π : G ⟶ X) (m : G.CoGrothendieck ⥤ D) [m.Full] [m.Faithful]
    (r : D ⥤ B) (b : X.CoGrothendieck ⥤ B) [b.Faithful]
    (h : m ⋙ r = map π ⋙ b)
    {d₁ d₂ : F ⟶ G}
    (e : map d₁ ⋙ m ≅ map d₂ ⋙ m)
    (δ : ∀ (T : LocallyDiscrete Cᵒᵖ) (x : F.obj T),
      (π.app T).toFunctor.obj ((d₁.app T).toFunctor.obj x) ⟶
        (π.app T).toFunctor.obj ((d₂.app T).toFunctor.obj x))
    (he : ∀ x : F.CoGrothendieck, r.map (e.hom.app x) =
      eqToHom (Functor.congr_obj h ((map d₁).obj x)) ≫
      b.map ((ι X x.base).map (δ ⟨op x.base⟩ x.fiber)) ≫
      eqToHom (Functor.congr_obj h ((map d₂).obj x)).symm) :
    ∃ τ : d₁ ≅ d₂, ∀ (T : LocallyDiscrete Cᵒᵖ) (x : F.obj T),
      (π.app T).toFunctor.map ((τ.hom.as.app T).toNatTrans.app x) = δ T x := by
  have proj (x : F.CoGrothendieck) :
      (map π).map (m.preimage (e.hom.app x)) = (ι X x.base).map (δ ⟨op x.base⟩ x.fiber) := by
    apply b.map_injective
    have eq := Functor.congr_hom h (m.preimage (e.hom.app x))
    rw [Functor.comp_map, m.map_preimage, he, Functor.comp_map] at eq
    exact (cancel_mono _).mp ((cancel_epi _).mp eq.symm)
  have hv (x : F.CoGrothendieck) : (m.preimage (e.hom.app x)).base = 𝟙 x.base :=
    congrArg (fun k => k.base) (proj x)
  obtain ⟨τ,hτ⟩ := chartForwardIso_preimage m e hv
  refine ⟨τ, ?_⟩
  rintro ⟨⟨T⟩⟩ x
  let z : F.CoGrothendieck := ⟨T,x⟩
  have ha : (ι G T).map ((τ.hom.as.app ⟨op T⟩).toNatTrans.app x) =
      m.preimage (e.hom.app z) := by
    rw [hτ]
    refine CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext _ _ (hv z).symm ?_
    rw [ι_map_fiber, Category.assoc, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
  let := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := X) T
  apply (ι X T).map_injective
  rw [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, ha]
  exact proj z

end HodgeAtoms.Stack.CotangentLocal

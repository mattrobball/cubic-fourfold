module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.injective.api

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry MonObj

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}}

/-- The point functor to the atlas pullback is fully faithful on every test scheme. -/
lemma equivF_full_faithful (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T)
    (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) (hx : (S.fibFunctor (Over.mk g)).obj x = z₀)
    {Y : Over T} [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    (hfac : ∀ (W : Over (Over.mk g)) (p : x.obj.torsor.sheaf.obj.obj (op W)), S.jB W.left (lift W p) = x.obj.toB W p)
    (b : Scheme.{0}ᵒᵖ) :
    (S.equivF t z₀ hz₀ g x hx hTorY eY lift hfac b).Full ∧
      (S.equivF t z₀ hz₀ g x hx hTorY eY lift hfac b).Faithful := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro y₁ y₂ φ
    have proj : y₁.down.as ≫ Y.hom = y₂.down.as ≫ Y.hom ∧
        (S.coneOfY hTorY eY lift y₁.down.as).left = (S.coneOfY hTorY eY lift y₂.down.as).left := by
      obtain ⟨_, e₁⟩ := S.objOfY_spec t z₀ hz₀ g x hx hTorY eY lift hfac y₁.down.as
      obtain ⟨_, e₂⟩ := S.objOfY_spec t z₀ hz₀ g x hx hTorY eY lift hfac y₂.down.as
      rw [S.equivF_obj, S.equivF_obj, e₁, e₂] at φ
      exact ⟨Discrete.eq_of_hom φ.snd, Discrete.eq_of_hom φ.fst⟩
    have hy := S.equivF_map_eq_of t z₀ hz₀ g x hx hTorY eY lift hfac φ proj.1 proj.2
    subst y₂
    refine ⟨𝟙 _, ?_⟩
    apply CategoricalPullback.hom_ext <;> exact Discrete.hom_eq
  · intro y₁ y₂ a a' _
    exact Discrete.hom_eq

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient

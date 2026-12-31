module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.full
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.surjective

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

/-- The point functor to the atlas pullback is an equivalence on every test scheme. -/
lemma equivF_isEquivalence (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T)
    (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) (g : T ⟶ X)
    (hgeq : g = SliceExtension.g (F := S.Q₀) z₀)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) (hx : (S.fibFunctor (Over.mk g)).obj x = z₀)
    {Y : Over T} [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    (hfac : ∀ (W : Over (Over.mk g)) (p : x.obj.torsor.sheaf.obj.obj (op W)), S.jB W.left (lift W p) = x.obj.toB W p)
    (b : Scheme.{0}ᵒᵖ) :
    (S.equivF t z₀ hz₀ g x hx hTorY eY lift hfac b).IsEquivalence := by
  obtain ⟨hfull, hfaithful⟩ := S.equivF_full_faithful t z₀ hz₀ g x hx hTorY eY lift hfac b
  refine ⟨hfaithful, hfull, ⟨?_⟩⟩
  intro o
  obtain ⟨y, hy⟩ := S.exists_objOfY_eq t z₀ hz₀ g hgeq x hx hTorY eY lift hfac (b := b.unop) o
  let e := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Y.left) b
  let a : ↑((Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.left)).obj ⟨b⟩) := e.invFun y
  refine ⟨a, ⟨eqToIso ?_⟩⟩
  have ha : a.down.as = y := e.right_inv y
  have hobj := S.equivF_obj t z₀ hz₀ g x hx hTorY eY lift hfac b a
  rw [ha] at hobj
  exact hobj.trans hy

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient

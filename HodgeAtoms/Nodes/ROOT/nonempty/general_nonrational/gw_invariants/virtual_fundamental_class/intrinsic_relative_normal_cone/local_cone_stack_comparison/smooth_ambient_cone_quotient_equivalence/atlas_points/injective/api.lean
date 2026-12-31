module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.section_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.transport_section_heq
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.sections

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

/-- A map of pullback objects attached to two points over the same projections
forces equality of the points. -/
lemma equivF_map_eq_of (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T)
    (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) (hx : (S.fibFunctor (Over.mk g)).obj x = z₀)
    {Y : Over T} [ModObj (S.pullbackEGrp g).X Y]
    (hTorY : (Scheme.fppfTopology.over T).IsTorsor (S.pullbackEGrp g) Y)
    (eY : hTorY.toTorsor ≅ S.transportTorsorToOver g x.obj.torsor)
    (lift : ∀ (W : Over (Over.mk g)), x.obj.torsor.sheaf.obj.obj (op W) → (yoneda.obj S.H).obj (op W.left))
    (hfac : ∀ (W : Over (Over.mk g)) (p : x.obj.torsor.sheaf.obj.obj (op W)), S.jB W.left (lift W p) = x.obj.toB W p)
    {b : Scheme.{0}ᵒᵖ}
    {y₁ y₂ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.left)).obj ⟨b⟩}
    (φ : (equivF S t z₀ hz₀ g x hx hTorY eY lift hfac b).obj y₁ ⟶ (equivF S t z₀ hz₀ g x hx hTorY eY lift hfac b).obj y₂)
    (h1 : y₁.down.as ≫ Y.hom = y₂.down.as ≫ Y.hom)
    (h2 : (coneOfY S hTorY eY lift y₁.down.as).left = (coneOfY S hTorY eY lift y₂.down.as).left) :
    y₁ = y₂ := by
  rw [S.equivF_obj, S.equivF_obj] at φ
  have hs := S.heq_secOfY_of_map t z₀ hz₀ g x hx hTorY eY lift hfac y₁.down.as y₂.down.as h1 h2 φ
  have he : y₁.down.as = y₂.down.as :=
    S.eq_of_transport_section_heq hTorY eY h1 (Over.homMk y₁.down.as rfl)
      (Over.homMk y₂.down.as rfl) hs
  exact ULift.ext (Discrete.ext he)

end ConeQuotientSetup
end HodgeAtoms.Stack.SmoothAmbientConeQuotient

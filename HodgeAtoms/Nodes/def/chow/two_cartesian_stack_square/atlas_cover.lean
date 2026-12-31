module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift

/-!
# Test points lift to an étale atlas after an étale cover
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Every test point of a stack with an étale surjective atlas `t` has, after an étale surjective base
change, an arrow to the object classified by `t`. -/
theorem exists_etale_cover_to_atlas {S : Scheme.{u}} {Z : StackOver S} {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) Z.X) (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (x : Z.X.toSchPseudofunctor.CoGrothendieck) :
    ∃ (x' : Z.X.toSchPseudofunctor.CoGrothendieck) (e : x' ⟶ x), Etale e.base ∧ Surjective e.base ∧
      Nonempty (x' ⟶ schemePointObject t) := by
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    obtain ⟨h₁, h₂, h₃⟩ := ht
    refine ⟨h₁, h₂, fun T t => ?_⟩
    obtain ⟨R, ρ, hρ⟩ := h₃ T t
    have := hρ
    exact ⟨R, ρ, inferInstance⟩
  let A : SmoothAtlas Z.X.toSchPseudofunctor := ⟨T, t, hsm, hs⟩
  obtain ⟨E, e, s, w, hee, hes⟩ := StacksBridge.atlasLift_exists (𝒳 := Z) A x.fiber
  obtain ⟨m, -⟩ := exists_schemeStack_arrow s (𝟙 T) s (Category.comp_id _)
  let x' : Z.X.toSchPseudofunctor.CoGrothendieck := (Pseudofunctor.CoGrothendieck.map t).obj
    ⟨E, show ULift.{u + 1} (Discrete (E ⟶ T)) from ⟨⟨s⟩⟩⟩
  let α : x' ⟶ x := ⟨e, w.hom⟩
  exact ⟨x', α, hee, hes, ⟨(Pseudofunctor.CoGrothendieck.map t).map m⟩⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.geometric_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "A(" q ", " p ", " γ ", " T ", " s ")" =>
  (scalarSectionOnTest q p T s ⋙ ((γ).app ⟨op T⟩).toFunctor)

set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a

set_option backward.isDefEq.respectTransparency false in
/-- Scaling an arrow of a single fibre gives the fibre inclusion of the scaled fibre arrow. -/
theorem normalSmallTriangles_vertical
    {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    (α : actionDomain X N π b ⟶ N.toSchPseudofunctor)
    (T : Scheme.{0}) (s : Γ(T, ⊤))
    {x y : N.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    let I := ι N.toSchPseudofunctor T
    let x' : N.toSchPseudofunctor.CoGrothendieck := I.obj x
    let y' : N.toSchPseudofunctor.CoGrothendieck := I.obj y
    let f' : x' ⟶ y' := I.map f
    (show CG(α).obj (⟨x'.base, (scalarSectionOnTest π b x'.base (f'.base.appTop s)).obj x'.fiber⟩ :
          (actionDomain X N π b).CoGrothendieck) ⟶
        CG(α).obj (⟨y'.base, (scalarSectionOnTest π b y'.base s).obj y'.fiber⟩ :
          (actionDomain X N π b).CoGrothendieck) from
        ⟨f'.base,
          (A(π, b, α, x'.base, f'.base.appTop s)).map f'.fiber ≫
            scalarActionPullbackAt π b α f'.base s
              (scalarSectionRestrictionIso X N π b f'.base s) y'.fiber⟩) =
      I.map ((A(π, b, α, T, s)).map f) := by
  let I := ι N.toSchPseudofunctor T
  let J := ι (actionDomain X N π b) T
  let σ := scalarSectionOnTest π b T s
  let p := TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) b) π
  obtain ⟨k, hk, hak⟩ := normalSmallSectionArrow π b α (I.map f) s
  have he : k = J.map (σ.map f) := by
    apply (actionDomain_coordinates π b).1.map_injective
    refine hk.trans ?_
    exact (coGrothendieck_map_ι_map p T (σ.map f)).symm
  refine hak.symm.trans ?_
  rw [he]
  exact coGrothendieck_map_ι_map α T (σ.map f)

end HodgeAtoms.Stack

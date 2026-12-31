module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}}

attribute [local instance] instLocalSmallBridge

/-- Pullback of a morphism in the image of `S.fibFunctor` over a map of test objects in
`Over X`. -/
lemma pull_map_fibFunctor_over (S : ConeQuotientSetup X) {T T' : Over X} (m : T' ⟶ T)
    {a b : S.Q.obj ⟨op T⟩} (u : a ⟶ b) :
    let L := (S.Z.X.toSchPseudofunctor.map m.left.op.toLoc).toFunctor
    let R := (S.Q.map m.op.toLoc).toFunctor
    ∃ (p : L.obj ((S.fibFunctor T).obj a) = (S.fibFunctor T').obj (R.obj a))
      (q : L.obj ((S.fibFunctor T).obj b) = (S.fibFunctor T').obj (R.obj b)),
      L.map ((S.fibFunctor T).map u) = eqToHom p ≫ (S.fibFunctor T').map (R.map u) ≫
        eqToHom q.symm := by
  obtain ⟨U, g, rfl⟩ := Over.mk_surjective T
  obtain ⟨U', g', rfl⟩ := Over.mk_surjective T'
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective m
  change U' ⟶ U at f
  change f ≫ g = g' at hf
  subst g'
  refine ⟨S.pull_obj_fibFunctor f g a, S.pull_obj_fibFunctor f g b, ?_⟩
  exact S.pull_map_fibFunctor f g u

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient


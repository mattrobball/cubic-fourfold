module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient


attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- Fiberwise trivialization witness for `S.atlasTrans`. -/
lemma equivariantAtlas_fiberwiseTriv (T : Scheme.{0}) (g : T ⟶ X) (c : Over.mk g ⟶ S.H) :
    ∃ z : S.Q.obj ⟨op (Over.mk g)⟩,
      Nonempty ((S.atlasTrans.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c.left⟩⟩) ≅
        (S.fibFunctor (Over.mk g)).obj z) ∧
      Nonempty (QuotientObject.Trivialization (Scheme.fppfTopology.over X) S.A S.B S.δ
        (Over.mk g) ((S.incl.app ⟨op (Over.mk g)⟩).toFunctor.obj z) (S.jB (Over.mk g) c)) := by
  refine ⟨S.trivialQuotObj (Over.mk g) c, ⟨eqToIso ?_⟩, ⟨S.trivialQuotObjTriv (Over.mk g) c⟩⟩
  exact S.atlasTrans_objOver (Over.mk g) c

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

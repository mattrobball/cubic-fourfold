module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonShrink
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] ConeQuotientSetup.Q_locallySmall

lemma G_phi_map_fibFunctor {T : Scheme.{0}} (g : T ⟶ X)
    {x y : S'.Q.obj ⟨op (Over.mk g)⟩} (u : x ⟶ y) :
    (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.fibFunctor (Over.mk g)).map u) =
      eqToHom (by rfl) ≫ (S.fibFunctor (Over.mk g)).map
        ((D.F.app ⟨op (Over.mk g)⟩).toFunctor.map u) ≫ eqToHom (by rfl) := by
  have h := Functor.congr_hom (sliceMap_inclFibre_eq D.F₀ T g)
    ((ShrinkHoms.functor.{0} _).map u)
  exact h.trans (congrArg (fun k => 𝟙 _ ≫ (inclFibre (F := S.Q₀) T g).map k ≫ 𝟙 _)
    (congrArg (ShrinkHoms.functor.{0} _).map
      (congrArg (D.F.app ⟨op (Over.mk g)⟩).toFunctor.map
        (shrinkHoms_inverse_map_functor_map u))))

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

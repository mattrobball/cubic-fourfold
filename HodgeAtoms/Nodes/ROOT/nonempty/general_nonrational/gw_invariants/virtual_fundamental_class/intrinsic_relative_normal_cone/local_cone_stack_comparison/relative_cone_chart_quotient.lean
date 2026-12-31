module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_chart_differential
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The quasi-coherent two-term presentation used in a relative cone chart. -/
structure RelativeConeChartQuotientPresentation
    {S X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (c : RelativeConeEmbeddingChart p) where
  algebraicBase : IsAlgebraicStack S
  smoothAtlas : SmoothAtlas S.toSchPseudofunctor
  tangentDual : QuasicoherentSheaf c.U
  conormalQuasicoherent : ((@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj).IsQuasicoherent
  differential : (@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj ⟶ tangentDual.obj
  cotangentModel : IsChartCotangentDifferential algebraicBase smoothAtlas c
    tangentDual.obj differential
  tangentSheaf :
    Presheaf.IsSheaf (Scheme.fppfTopology.over c.U)
      ((linearFunctionalsPresheaf c.U).obj (op tangentDual))
  conormalSheafCondition :
    Presheaf.IsSheaf (Scheme.fppfTopology.over c.U)
      ((linearFunctionalsPresheaf c.U).obj (op ⟨_, conormalQuasicoherent⟩))

namespace RelativeConeChartQuotientPresentation








end RelativeConeChartQuotientPresentation






end HodgeAtoms.Stack

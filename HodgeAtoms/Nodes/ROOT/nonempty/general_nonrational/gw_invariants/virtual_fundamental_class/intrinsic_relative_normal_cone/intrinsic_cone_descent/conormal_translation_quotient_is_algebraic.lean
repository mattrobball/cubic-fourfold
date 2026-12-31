module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.conormalTranslationQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The translation quotient of the dual of `I` by the dual of a finite locally free
sheaf `V`, acting through the dual of `d : I ⟶ V`, is an algebraic stack. -/
@[blueprint "conormal_translation_quotient_is_algebraic"]
theorem conormalTranslationQuotient_isAlgebraicStack {U : Scheme.{u}}
    {I V : QuasicoherentSheaf U} (d : I ⟶ V)
    (hV : Scheme.Modules.isFiniteLocallyFree U V.obj) :
    IsAlgebraicStack (conormalTranslationQuotient d).X := by
  have hsm : Smooth ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X.hom := by
    have : MorphismProperty.RespectsIso @Smooth.{u} :=
      (HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth.{u}).toRespects
    let E : FiniteLocallyFreeSheaf U := ⟨V.obj, hV⟩
    let iso : (totalSpaceScheme U).obj (FiniteLocallyFreeSheaf.dual E) ≅
        (relativeSpec U).obj (op ((symmetricAlgebra U).obj V)) :=
      eqToIso (totalSpaceScheme_obj _) ≪≫
        (relativeSpec U).mapIso ((symmetricAlgebra U).mapIso
          ((FiniteLocallyFreeSheaf.toQuasicoherent U).mapIso
            (FiniteLocallyFreeSheaf.evalIso E))).op
    have hsrc := SmoothAmbientConeQuotient.smooth_totalSpaceScheme (FiniteLocallyFreeSheaf.dual E)
    have hw : iso.hom.left ≫ ((relativeSpec U).obj (op ((symmetricAlgebra U).obj V))).hom =
        ((totalSpaceScheme U).obj (FiniteLocallyFreeSheaf.dual E)).hom :=
      Over.w ((MorphismProperty.Over.forget _ _ U).map iso.hom)
    have : IsIso iso.hom.left :=
      ((MorphismProperty.Over.forget _ _ U ⋙ Over.forget U).mapIso iso).isIso_hom
    rw [← hw] at hsrc
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) iso.hom.left _).mp hsrc
  let := conormalTranslationGrpObjAdapter V
  let := conormalTranslationAction d
  let : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj V))).prop
  have := hsm
  exact quotientStackByGroupScheme_isArtin ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X
    ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X

end HodgeAtoms.Stack

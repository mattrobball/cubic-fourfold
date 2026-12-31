module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace SimplicialSpaceEtaleSite

/-- Restriction of sheaves of modules on the total étale site of a semisimplicial algebraic
space `D` to the small étale site of the degree-`n` space `D_n`: the module pushforward
along the degree inclusion `degreeInclusion D n` (continuous by `degreeInclusion_isSheaf`),
with scalars identified through `simplicialDegreeStructureSheafIso`. Its sections at an
étale `V` over `D_n` are the sections of the total module at the degree-`n` chart `V`. -/
@[blueprint "simplicial_degree_module_restriction"]
def degreeModuleRestriction (D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ) :
    SheafOfModules.{u + 1} (ringCatSheaf (structureSheaf D)) ⥤
      SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)) :=
  letI : (degreeInclusion D n).IsContinuous
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf D n H)⟩
  let Sdeg : Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      CommRingCat.{u + 1} :=
    structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor
  let Sp : Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      CommRingCat.{u + 1} :=
    ((degreeInclusion D n).sheafPushforwardContinuous CommRingCat.{u + 1}
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D)).obj
      (structureSheaf D)
  let φ : ringCatSheaf Sdeg ⟶
      ((degreeInclusion D n).sheafPushforwardContinuous RingCat.{u + 1}
        (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D)).obj
        (ringCatSheaf (structureSheaf D)) :=
    (sheafCompose (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      (⟨(simplicialDegreeStructureSheafIso n).hom⟩ : Sdeg ⟶ Sp)
  SheafOfModules.pushforward.{u + 1} φ

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack

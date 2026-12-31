module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_atlas_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_paste
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)


/-- Pull an atlas presentation back on its source by an étale cover,
retaining the prescribed source and chart maps. -/
theorem bigJFixed_cover_source {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (A : RelativeDmCotangentPresentation f)
    {V : Scheme.{u}} (v : V ⟶ A.source.U) (hv : Etale v) (hs : Surjective v) :
    let p : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor :=
      SchemeMap v
    let d : SchemeMap (v ≫ A.chartMap) ≅ p ≫ SchemeMap A.chartMap :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_comp v A.chartMap)) ≪≫ Pseudofunctor.ofPresheafMapComp
          (yoneda.map v) (yoneda.map A.chartMap)
    let a := whiskerRightIso d A.base.map ≪≫ (α_ p (SchemeMap A.chartMap) A.base.map) ≪≫
      whiskerLeftIso p A.chartComm ≪≫ (α_ p A.source.map f).symm
    ∃ (B : RelativeDmCotangentPresentation f), B.base = A.base ∧ B.source.U = V ∧
      HEq B.source.map (p ≫ A.source.map) ∧ HEq B.chartMap (v ≫ A.chartMap) ∧
      HEq B.chartComm a := by
  intro p d a
  obtain ⟨r, ex, es, h, he, hu⟩ := A.etaleCover
  have hp : IsRepresentableWith (HoldsViaSome @Etale) p := schemeMap_isRepresentableWith v hv
  have hq : IsRepresentableWith (HoldsViaSome @Surjective) p := schemeMap_isRepresentableWith v hs
  let b : SmoothAtlas X.toSchPseudofunctor :=
    ⟨V, p ≫ A.source.map,
      smoothStackEtaleChartComp A.source.map A.source.isSmooth ⟨AlgSpace.ofScheme.obj V, p, hp⟩,
      compositionRepresentableSurjective p A.source.map hp hq A.source.isSurjective⟩
  let P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map
  let Q := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map
  refine ⟨⟨A.base,b,v ≫ A.chartMap,a,?_⟩,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  refine ⟨p ≫ r, (α_ p r P) ≪≫ whiskerLeftIso p ex,
    (α_ p r Q) ≪≫ whiskerLeftIso p es ≪≫ d.symm, ?_,
    compositionRepresentableEtale p r hp he, compositionRepresentableSurjective p r hp hq hu⟩
  exact bigJFixed_cover_paste p r P Q f A.base.map (twoFibreProductComm _ _) ex es A.chartComm d h

end HodgeAtoms.Stack

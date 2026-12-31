module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- If the direct image of the counit at `E` is invertible, then the counit at `E` is
bijective on sections over every open of `P`, read on the étale site through the open
inclusion. -/
@[blueprint "etale_zariski_counit_bijective_on_opens"]
theorem etaleZariskiCounitBijectiveOnOpens (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (h : IsIso ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism P)).counit.app E))) :
    ∀ W : P.Opens, Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction _ _
          (etaleZariskiRingedToposMorphism P)).counit.app E).val.app
        (Opposite.op
          ((zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
            (((schemeEtaleComparisonFunctor P).obj
              (Scheme.Etale.mk (𝟙 P))).object.v)
            (((schemeEtaleComparisonFunctor P).obj
              (Scheme.Etale.mk (𝟙 P))).object.isEtale)).obj W))) := by
  intro W
  haveI := h
  have key : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
      {R : Sheaf J RingCat.{u + 1}} {M N : SheafOfModules.{u + 1} R} (φ : M ⟶ N)
      [IsIso φ] (X : Cᵒᵖ), Function.Bijective (φ.val.app X) := by
    intro C _ J R M N φ hφ X
    have happ : IsIso (φ.val.app X) := (SheafOfModules.evaluation R X).map_isIso φ
    haveI := happ
    exact CategoryTheory.ConcreteCategory.bijective_of_isIso _
  exact key ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map
      ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism P)).counit.app E))
    (Opposite.op (AsSmall.up.obj W))
end HodgeAtoms.SchemeEtaleZariski

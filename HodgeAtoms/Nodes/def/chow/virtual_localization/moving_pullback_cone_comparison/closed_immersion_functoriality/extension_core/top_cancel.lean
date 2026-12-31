module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.mu_value
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.projection_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

theorem coneSpecialization_topCancel (U : Scheme.{0}) (N : DifferentialStackModules (schemeStack U))
    (x y : (schemeEtaleZariskiModulePresheaf U N).obj (op ⊤)) :
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    (uD.hom.app N).hom.app (op (AsSmall.equiv.functor.obj ⊤)) x =
      cast (etaleZariskiDirectImage_obj_eq_top U N ⊤) y → x = y := by
  intro uD h
  have he : uD.hom.app N = 𝟙 _ := by ext a z; rfl
  rw [he] at h
  exact eq_of_heq ((heq_of_eq h).trans (cast_heq _ y))
end HodgeAtoms.Stack

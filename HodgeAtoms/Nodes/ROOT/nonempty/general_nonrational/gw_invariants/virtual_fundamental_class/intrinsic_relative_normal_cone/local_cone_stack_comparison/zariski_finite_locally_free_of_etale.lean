module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_finite_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ulift_finite_projective_sections_of_iso

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A Zariski module whose universe-lifted presheaf is the Zariski direct image
of a finite locally free etale module is finite locally free. -/
@[blueprint "zariski_finite_locally_free_of_etale"]
theorem zariskiFiniteLocallyFreeOfEtale
    {P : Scheme.{u}}
    {H : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))}
    (hH : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) H)
    (Ω : P.Modules)
    (e : Nonempty (uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P H)) :
    Scheme.Modules.isFiniteLocallyFree P Ω := by
  obtain ⟨e⟩ := e
  haveI : Ω.IsQuasicoherent :=
    etaleZariskiDirectImageIsQuasicoherent hH Ω ⟨e⟩
  refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen Ω).mpr ?_
  intro U hU
  exact uliftFiniteProjectiveSectionsOfIso e U
    (etaleAffineSectionsFiniteProjective hH U hU)

end HodgeAtoms.Stack

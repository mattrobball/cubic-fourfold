module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_affine_restrictions
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor.right_exact.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor.ulift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OverTerminal
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SectionUniverseLiftColimits
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Category.ModuleCat.ULift

open CategoryTheory Limits AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack

universe u

public section

set_option backward.isDefEq.respectTransparency false in
/-- Transport preservation of monomorphisms from the slice over the affine identity chart. -/
theorem etaleAssociatedModuleFunctor_preservesMonomorphisms
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) :
    (etaleAssociatedModuleFunctor.{u,u+1} R U eU).PreservesMonomorphisms := by
  have hU : IsAffine U := IsAffine.of_isIso eU.hom
  let T := schemeEtaleObj U (𝟙 U)
  let hT := schemeEtaleObjIdentityIsTerminal U
  let O := structureSheaf (schemeStack U).toSchPseudofunctor
  let A := associatedSheafFunctor O hT
  let B := associatedSheafFunctor (O.over T) Over.mkIdTerminal
  let E := Stacks.SheafOfModules.overTerminalEquivalence.{_, _, _, u + 1} O hT
  have hA : IsAffineEtaleObject T :=
    (isAffineEtaleObject_iff T).2 ⟨U, hU, ⟨Iso.refl _⟩⟩
  have hmonoB : B.PreservesMonomorphisms :=
    affineSlice_associatedSheaf_preservesMono (schemeStack U) (schemeStack_isDeligneMumford U) T hA
  let adj2 : B ⋙ E.inverse ⊣ SheafOfModules.evaluation O (op T) :=
    (associatedSheafAdjunction (O.over T) Over.mkIdTerminal).comp E.symm.toAdjunction
  have hmonoA : A.PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (Adjunction.leftAdjointUniq adj2
      (associatedSheafAdjunction O hT))
  obtain ⟨e⟩ := etaleAssociatedModule_terminal_iso R U eU hT
  exact Functor.PreservesMonomorphisms.of_iso e

/-- Exactness for modules in the universe of the affine base ring. -/
theorem etaleAssociatedModuleFunctor_preserves_shortExact
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R)
    {M : ShortComplex (ModuleCat.{u} R)} (hM : M.ShortExact) :
    letI := etaleAssociatedModuleFunctor_preservesZeroMorphisms.{u,u} R U eU
    (M.map (etaleAssociatedModuleFunctor.{u,u} R U eU)).ShortExact := by
  let L := ModuleCat.uliftFunctor.{u+1,u,u} R
  have : PreservesColimitsOfSize.{u,u} L :=
    Stacks.ModuleCat.preservesColimitsOfSize_uliftFunctor.{u,u,u+1} R
  have : PreservesFiniteColimits L := PreservesColimitsOfSize.preservesFiniteColimits.{u,u} L
  have : PreservesFiniteLimits L := PreservesLimitsOfSize.preservesFiniteLimits.{u,u+1} L
  have := etaleAssociatedModuleFunctor_preservesFiniteColimits R U eU
  have := etaleAssociatedModuleFunctor_preservesMonomorphisms R U eU
  obtain ⟨e⟩ := etaleAssociatedModuleFunctor_iso_ulift R U eU
  let F := etaleAssociatedModuleFunctor.{u,u} R U eU
  have : F.PreservesMonomorphisms := Functor.PreservesMonomorphisms.of_iso e.symm
  have : PreservesFiniteColimits F := preservesFiniteColimits_of_natIso e.symm
  have : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesMonomorphisms F
  have := etaleAssociatedModuleFunctor_preservesZeroMorphisms.{u,u} R U eU
  exact hM.map_of_exact F

end
end HodgeAtoms.Stack

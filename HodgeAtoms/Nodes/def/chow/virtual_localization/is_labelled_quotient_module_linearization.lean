module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- A module linearization supplied by the canonical labelled quotient-atlas cell. -/
@[blueprint "is_labelled_quotient_module_linearization"]
def IsLabelledQuotientModuleLinearization {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (hF : IsDeligneMumford (OnBase F).X)
    (hP : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase F)).X)
    (D : StackFiniteLocallyFreeModule
      (stackActionQuotient G F (trivialCoherentAction (yonedaGrp.obj G) F.val)).X)
    (M : DifferentialStackModules (OnBase F).X)
    (identification : (SheafOfModules.restrictScalars
      (structureSheafComparison (OnBase F).X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G F
          (trivialCoherentAction (yonedaGrp.obj G) F.val)).left D)) ≅ M)
    (lin : (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) hF hP).obj M ≅
      (dmModulePullback (trivialDmStackGroupAction T F).smul hF hP).obj M) : Prop :=
  ∃ w : StackActionQuotientLabelledCellWitness G F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl,
    IsQuotientModuleLinearization
      (F := (OnBase F).X)
      (Q := (stackActionQuotient G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).X)
      (P := (groupSchemeActionProduct T.X (OnBase F)).X)
      (stackActionQuotientAtlasMap G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul hF hP D M identification w.cell lin

end HodgeAtoms

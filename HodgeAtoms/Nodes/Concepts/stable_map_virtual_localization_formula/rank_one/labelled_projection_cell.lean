module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.bundle_projectors
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option cleanup.letToHave false

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- For the trivial action a labelled linearization gives a Cartesian cell with both
legs the projection, retaining the identification with the original label. -/
theorem exists_labelled_projection_cell {S : Scheme.{0}} (G : Grp (Over S))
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
      (dmModulePullback (trivialDmStackGroupAction T F).smul hF hP).obj M)
    (h : IsLabelledQuotientModuleLinearization G F T e hF hP D M identification lin) :
    let P := (groupSchemeActionProduct T.X (OnBase F)).X
    let pr : StackInGroupoids.Hom P (OnBase F).X := groupSchemeActionProjectionPseudofunctor T.X (OnBase F)
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let Q := (stackActionQuotient G F A).X
    let t : StackInGroupoids.Hom (OnBase F).X Q := (stackActionQuotientAtlasMap G F A).left
    ∃ (w : StackActionQuotientLabelledCellWitness G F T e pr
        (trivialDmStackGroupAction T F).smul rfl rfl)
      (cell : (pr ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ pr ≫ t),
      HEq cell w.cell ∧
      IsTwoCartesianWithCell (F := (OnBase F).X) (X := Q) (F' := P) (X' := (OnBase F).X)
        t t pr pr cell ∧
      IsQuotientModuleLinearization t pr pr hF hP D M identification cell
        (lin ≪≫ (dmModulePullbackCongr hF hP (trivialDmStackGroupAction_smul_eq_proj T F)).app M) := by
  intro P pr A Q t
  refine ((isLabelledQuotientModuleLinearization_iff G F T e hF hP D M identification lin).mp h).elim
    fun w hw => ⟨w, ?_⟩
  exact exists_projection_linearization (F := (OnBase F).X) (Q := Q) (P := P)
    t pr _ (trivialDmStackGroupAction_smul_eq_proj T F) hF hP D M identification w.cell lin hw

end HodgeAtoms

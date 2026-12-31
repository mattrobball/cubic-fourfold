module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Unfolding characterization of `IsQuotientModuleLinearization`. -/
theorem isQuotientModuleLinearization_iff {F Q P : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom F Q) (p a : StackInGroupoids.Hom P F)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules F)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D)) ≅ M)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M) :
    IsQuotientModuleLinearization t p a hF hP D M ε cell lin ↔
      ∃ c : (stackFiniteLocallyFree_pullback a (stackFiniteLocallyFree_pullback t D)).carrier ⟶
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t D)).carrier,
        IsTwoCartesianWithCell t t p a cell ∧
        IsStackModuleCellMap p t a t cell D c ∧
        (let cmp (g : StackInGroupoids.Hom P F) :
            (dmModulePullback g hF hP).obj
              ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D))) ⟶
              (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
                (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
                  (stackFiniteLocallyFree_pullback t D))) := by
            unfold dmModulePullback
            exact stackFiniteLocallyFree_etalePullbackComparison g hF hP
              (stackFiniteLocallyFree_pullback t D)
         (dmModulePullback p hF hP).map ε.hom ≫ lin.hom ≫ (dmModulePullback a hF hP).map ε.inv ≫
            cmp a ≫ (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
              (stackFiniteLocallyFree_toEtaleMap c) = cmp p) := Iff.rfl


end HodgeAtoms

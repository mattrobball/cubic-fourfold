module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false




/-- Let `t : F ⟶ Q` be the atlas of a quotient by an action groupoid with projection `p` and
action `a` from `P` to `F`, and fix an invertible modification `cell : p ≫ t ≅ a ≫ t`. An
identification `ε` of the étale module of the pullback of `D` with a module `M` on `F` carries a
linearization `p^*M ≅ a^*M` to the descent of `D` when `cell` makes `P` the fibre product of `F`
with itself over `Q` and the linearization is the isomorphism of the two pullbacks of `D` given by
`cell`. -/
@[blueprint "is_quotient_module_linearization"]
def IsQuotientModuleLinearization {F Q P : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom F Q) (p a : StackInGroupoids.Hom P F)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P)
    (D : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules F)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t D)) ≅ M)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M) : Prop :=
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
              (stackFiniteLocallyFree_pullback t D))) :=
      by
        unfold dmModulePullback
        exact stackFiniteLocallyFree_etalePullbackComparison g hF hP
          (stackFiniteLocallyFree_pullback t D)
     (dmModulePullback p hF hP).map ε.hom ≫ lin.hom ≫ (dmModulePullback a hF hP).map ε.inv ≫
        cmp a ≫ (SheafOfModules.restrictScalars (structureSheafComparison P).hom).map
          (stackFiniteLocallyFree_toEtaleMap c) = cmp p)


namespace MovingTwoTermPresentation




end MovingTwoTermPresentation



end HodgeAtoms

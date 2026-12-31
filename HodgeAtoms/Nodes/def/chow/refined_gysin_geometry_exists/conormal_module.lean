module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_to_stack_module
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module_bidual
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module_etale_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion of schemes whose ideal is generated near every point of the
source by a regular sequence of length `d` is a regular immersion of codimension
`d` in TauCeti's sense: the support of the ideal sheaf is the (closed) range of
the immersion, so the local regular sequences at source points are exactly the
local regular sequences at support points. -/
private theorem isRegularImmersion_of_forall_length_eq {U P : Scheme.{u}} {j : U ⟶ P}
    [AlgebraicGeometry.IsClosedImmersion j] {d : ℕ}
    (h : ∀ z : U, ∃ V : P.affineOpens, ∃ rs : List Γ(P, V),
      j z ∈ (V : P.Opens) ∧ rs.length = d ∧
        RingTheory.Sequence.IsRegular Γ(P, V) rs ∧ Ideal.ofList rs = j.ker.ideal V) :
    j.IsRegularImmersion d := by
  rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
    Scheme.IdealSheafData.isLocallyRegular_iff]
  intro y hy
  haveI : QuasiCompact j := inferInstance
  have hy' : y ∈ ((Scheme.Hom.ker j).support : Set P) := hy
  rw [Scheme.Hom.support_ker] at hy'
  have hclosed : IsClosed (Set.range j.base) :=
    j.isClosedEmbedding.isClosed_range
  rw [hclosed.closure_eq] at hy'
  obtain ⟨z, rfl⟩ := hy'
  obtain ⟨V, rs, hzV, hlen, hreg, hideal⟩ := h z
  exact ⟨V, hzV, rs, hlen, hreg, hideal.symm⟩

/-- The conormal module of a representable regular closed immersion of constant
codimension `d` of Deligne-Mumford stacks is finite locally free of rank `d` on
the small etale site: there is a Cartesian finite locally free module `N` of
constant rank `d` on `Y'` (the normal module, dual of the conormal module)
whose dual realizes the conormal module `dmConormalModule i` on the
small etale site of `Y'`, transported along the structure-sheaf comparison
between the commutative and ring-valued structure sheaves. -/
@[blueprint "refined_gysin_conormal_module"]
theorem exists_baseNormalModule_of_isStackRegularClosedImmersionOfCodimension
    {K : Type u} [Field K] {Y' Y : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (i : StackOver.Hom Y' Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left) :
    ∃ N : StackFiniteLocallyFreeModule Y'.X,
      (∀ x t, (N.pullback x).rank t = d) ∧
      Nonempty ((SheafOfModules.restrictScalars
          (structureSheafComparison_gen Y'.X.toSchPseudofunctor).inv).obj
          (dmConormalModule i.left hY.1 hY'.1) ≅
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) := by
  let M := dmConormalModule i.left hY.1 hY'.1
  let L := (SheafOfModules.restrictScalars
    (structureSheafComparison_gen Y'.X.toSchPseudofunctor).inv).obj M
  have hr : EtaleModuleHasRank L d :=
    dmConormalModule_etaleModuleHasRank hY' hY i d hi
  obtain ⟨E, hErank, ⟨eE⟩⟩ :=
    HodgeAtoms.Stack.stackFiniteLocallyFree_ofEtale_hasRank hY'.1 L d hr
  refine ⟨stackFiniteLocallyFree_dual E,
    HodgeAtoms.Stack.stackFiniteLocallyFree_dual_rank E d hErank, ?_⟩
  obtain ⟨eb⟩ := HodgeAtoms.Stack.stackFiniteLocallyFree_bidual_toEtale_nonempty_iso E
  exact ⟨eE.symm ≪≫ eb.symm⟩

end HodgeAtoms.Stack

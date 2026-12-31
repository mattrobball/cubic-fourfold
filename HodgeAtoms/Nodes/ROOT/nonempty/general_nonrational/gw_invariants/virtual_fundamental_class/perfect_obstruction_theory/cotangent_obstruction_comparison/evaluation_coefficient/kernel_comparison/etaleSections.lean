module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.topSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.postcompRange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.idealBaseChange
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.DecompositionBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointRange
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
/-!
# The étale kernel of a square-zero thickening
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Functions vanishing on the entire closed base change of a scheme chart are
sections of the realized ambient ideal on the chart. -/
theorem chartAmbientIdeal_etale_sections {U P T : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (t : T ⟶ P) [Etale t] (y : Γ(T, ⊤)) (hy : (pullback.snd i t).appTop y = 0) :
    let j := (normalChartEtaleModule P).map i.ker.sheafι ≫ (chartRealizationUnitIso P).hom
    ∃ z, j.val.app (op (schemeEtaleObj P t)) z = schemeEtaleRingEquiv P t y := by
  intro j
  have hm : y ∈ (i.ker.comap t).sections ⊤ := by
    rw [← Stacks.AlgebraicGeometry.Scheme.Hom.ker_eq_comap_ker_of_isPullback
      (IsPullback.of_hasPullback i t).flip, Scheme.Hom.mem_ker_sections_iff]
    exact hy
  obtain ⟨a, b, h⟩ := chartIdeal_baseChangeIso t i.ker
  obtain ⟨z, hz⟩ := chartIdeal_top_section (i.ker.comap t) y hm
  apply chartIdeal_postcomp_range t j y b
  refine ⟨a.inv.val.app _ z, ?_⟩
  unfold j
  rw [← h]
  have hk := a.inv_hom_id_assoc
    ((normalChartEtaleModule T).map (i.ker.comap t).sheafι ≫ (chartRealizationUnitIso T).hom)
  exact (congrArg (fun f => f.val.app (op (schemeEtaleObj T (𝟙 T))) z) hk).trans hz

end HodgeAtoms.Stack

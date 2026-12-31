module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv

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

/-- Evaluation of the inverse image ideal inclusion on a point value is the
point value of the ambient inclusion. -/
theorem chartCotangentIdealInclusion_point {U P : Scheme.{u}} (i : U ⟶ P) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let v : RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let j := (normalChartEtaleModule P).map i.ker.sheafι ≫ (chartRealizationUnitIso P).hom
    ∀ {V : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
      {W : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor}
      (q : (g.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj V))).obj.obj (op W))
      (z : ((normalChartEtaleModule P).obj i.ker.sheaf).val.obj (op V)),
      (chartCotangentIdealInclusion i).val.app (op W) (modulePullbackPointValue v _ q z) =
        cotangentPulledBackRingSections g.geometric (𝟙 A) q (j.val.app (op V) z) := by
  intro g A v j V W q z
  exact modulePullback_toUnit_point v j q z

end HodgeAtoms.Stack

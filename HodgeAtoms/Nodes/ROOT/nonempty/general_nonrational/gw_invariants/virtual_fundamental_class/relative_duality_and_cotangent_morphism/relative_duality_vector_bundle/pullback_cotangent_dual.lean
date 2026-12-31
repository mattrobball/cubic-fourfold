module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_single_dual
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.Grp.Zero

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

/-- For a morphism `F : X → Y` of Deligne–Mumford stacks and a small-étale `O_Y`-module `Ω`
with dual `T = Ω^∨` such that `F^* T` and `(F^* T)^∨` are flat on `X`, the canonical
derived-category comparison from `F^* Ω` in degree zero to the derived dual of `F^* T`,
obtained by composing the sheaf-level double-dual map with `ringedSiteDerivedSingleDual`. -/
@[blueprint "pullback_cotangent_dual"]
def pullbackCotangentDual
    {X Y : StackInGroupoids.{u}} (F : StackInGroupoids.Hom X Y)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (Ω : Mod[Y]) :
    let RX := Ring[X]
    let RY := Ring[Y]
    let PF := modulePullback.{u + 1} RY RX E[F, hY, hX]
    let TX : Mod[X] := PF.obj ((ihom Ω).obj (𝟙_ (Mod[Y])))
    _root_.Flat.{u + 1} RX TX →
    _root_.Flat.{u + 1} RX ((ihom TX).obj (𝟙_ (Mod[X]))) →
    letI := derivedSheafMonoidalClosedData RX
    (Single[X]).obj (PF.obj Ω) ⟶ (ihom ((Single[X]).obj TX)).obj (𝟙_ _) := by
  intro RX RY PF TX hTFlat hTDualFlat
  letI : PF.Monoidal := modulePullbackMonoidal RY RX E[F, hY, hX]
  letI := derivedSheafMonoidalClosedData RX
  let ΩX : Mod[X] := PF.obj Ω
  let bidual : ΩX ⟶ (ihom TX).obj (𝟙_ (Mod[X])) :=
    TauCeti.doubleDualMap ΩX ≫
      (MonoidalClosed.pre (monoidalInternalDualComparison PF Ω)).app (𝟙_ (Mod[X]))
  exact (Single[X]).map bidual ≫
    ringedSiteDerivedSingleDual RX TX hTFlat hTDualFlat

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import TauCeti.AlgebraicGeometry.Descent.Contraction
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Given two forgotten-mark fibre contractions from the same source curve to targets `G` and
`G'` over the base, the second factors through the first, descending to a morphism
`G.curve.total ⟶ G'.curve.total` over the base. -/
theorem exists_factorsThrough_of_isForgottenMarkFiberContraction
    {V S : Scheme.{u}} {q : V ⟶ S} {n m m' : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {G' : PrestableMap q m'} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    {ρ' : F.curve.total ⟶ G'.curve.total} {hρ' : ρ' ≫ G'.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (hfiber' : IsForgottenMarkFiberContraction F G' x ρ' hρ')
    (hF : Stack.GenusZero F.curve.toBase)
    (hG : Stack.GenusZero G.curve.toBase) :
    ∃ σ : G.curve.total ⟶ G'.curve.total,
      ρ ≫ σ = ρ' ∧ σ ≫ G'.curve.toBase = G.curve.toBase := by
  have : IsProper ρ := by
    have : IsProper (ρ ≫ G.curve.toBase) := by rw [hρ]; infer_instance
    exact IsProper.of_comp ρ G.curve.toBase
  have hsurj : Function.Surjective ρ := isForgottenMarkFiberContraction_surjective hfiber
  haveI : Surjective ρ := ⟨hsurj⟩
  have hIso : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρ) :=
    isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfiber hF hG
  have hc : ∀ U, IsIso (ρ.app U) :=
    fun U => Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit ρ hIso U
  have hh : Function.FactorsThrough ρ' ρ :=
    factorsThrough_of_isForgottenMarkFiberContraction hfiber hfiber'
  have hq : Topology.IsQuotientMap ρ := ρ.isClosedMap.isQuotientMap ρ.continuous ρ.surjective
  refine ⟨ρ.descOfIsQuotientMap hq hc ρ' hh, ?_, ?_⟩
  · exact Scheme.Hom.comp_descOfIsQuotientMap ρ hq hc ρ' hh
  · have e : ρ' ≫ G'.curve.toBase = ρ ≫ G.curve.toBase := by rw [hρ', hρ]
    exact Scheme.Hom.descOfIsQuotientMap_comp_eq ρ hq hc ρ' hh e

end HodgeAtoms

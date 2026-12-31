module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_pullback_tauCeti
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.IteratedChernCap
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.IteratedCap
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.SubAdditiveProof
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.ProjectiveBundleRelation

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Chow HodgeAtoms.Chow.StacksHomotopyBridge
open Topology TopologicalSpace
open scoped TensorProduct Classical

namespace HodgeAtoms.Stack

universe u

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

/-- Flat pullback commutes with the first Chern cap operator. -/
theorem flatPullback_chernCap
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Flat f] [LocallyOfFiniteType f] (r : ℕ)
    [TauCeti.AlgebraicGeometry.PureRelativeDimension r f]
    (M : Y.Modules) [SheafOfModules.isInvertible Y M] (n : ℤ)
    (hc : n + 1 + (r : ℤ) = n + (r : ℤ) + 1)
    (a : ChowGroup Y (n + 1)) :
    HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback f).obj M) (n := n + r)
        (Eq.mp (congrArg (ChowGroup X) hc)
          (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a)) =
      HodgeAtoms.Chow.ChowGroup.flatPullback k f r
        (HodgeAtoms.Chow.ChowGroup.chernCap k M (n := n) a) := by
  let C := Stacks.Chow.fieldChowSituation k
  let pX : X ⟶ Spec (CommRingCat.of k) := X ↘ Spec (.of k)
  let pY : Y ⟶ Spec (CommRingCat.of k) := Y ↘ Spec (.of k)
  let hbase : f ≫ pY = pX := CategoryTheory.comp_over f (Spec (.of k))
  have hfStacks : Stacks.AlgebraicGeometry.RelativeDimension f r :=
    stacksRelativeDimension_of_pureRelativeDimension f r
  haveI : SheafOfModules.isInvertible X ((Scheme.Modules.pullback f).obj M) := inferInstance
  haveI hstM : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property M :=
    HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible M inferInstance
  haveI hstM' : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      X.sheaf.obj X.ringCatSheaf.property ((Scheme.Modules.pullback f).obj M) :=
    HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible _ inferInstance
  apply (tauCeti_chowEquiv pX (n + r)).injective
  let x : Stacks.Chow.chowGroup C pY (n + 1) := tauCeti_chowEquiv pY (n + 1) a
  let y0 : Stacks.Chow.chowGroup C pX (n + 1 + (r : ℤ)) :=
    Stacks.Chow.flatPullbackChowOfRelativeDimension C pX pY f hbase r hfStacks (n + 1) x
  let y : Stacks.Chow.chowGroup C pX (n + (r : ℤ) + 1) :=
    Stacks.Chow.chowGroupCast C pX hc y0
  have hS1a : tauCeti_chowEquiv pX (n + 1 + (r : ℤ))
      (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a) = y0 :=
    tauCeti_chowEquiv_flatPullback (k := k) f r (n + 1) a
  have hcast : Stacks.Chow.chowGroupCast C pX hc
      (tauCeti_chowEquiv pX (n + 1 + (r : ℤ))
        (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a)) =
      tauCeti_chowEquiv pX (n + (r : ℤ) + 1)
        (Eq.mp (congrArg (ChowGroup X) hc)
          (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a)) :=
    HodgeAtoms.chowGroupCast_tauCeti_chowEquiv (k := k) (X := X) hc
      (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a)
  have hτX := HodgeAtoms.tauCeti_chowEquiv_chernCap_eq_capOnChow (k := k) (X := X)
      ((Scheme.Modules.pullback f).obj M) (n + r)
      (Eq.mp (congrArg (ChowGroup X) hc)
        (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a))
  have hτY := HodgeAtoms.tauCeti_chowEquiv_chernCap_eq_capOnChow (k := k) (X := Y)
      M n a
  have hτR : tauCeti_chowEquiv pX (n + r)
      (HodgeAtoms.Chow.ChowGroup.flatPullback k f r
        (HodgeAtoms.Chow.ChowGroup.chernCap k M (n := n) a)) =
      Stacks.Chow.flatPullbackChowOfRelativeDimension C pX pY f hbase r hfStacks n
        ((Stacks.Chow.invCap C pY M).capOnChow C pY n x) := by
    rw [tauCeti_chowEquiv_flatPullback (k := k) f r n
      (HodgeAtoms.Chow.ChowGroup.chernCap k M (n := n) a)]
    rw [hτY]
  have hxy : y0 ≍ y := (Stacks.Chow.chowGroupCast_heq C pX hc y0).symm
  have hStacks := Stacks.Chow.flatPullbackChowOfRelativeDimension_invCap_capOnChow
    (C := C) (sX' := pX) (sX := pY) (f := f) (hbase := hbase) (r := r)
    (hf := hfStacks) (L := M) (k := n) (x := x) (y := y) hxy
  rw [hτX]
  rw [← hcast, hS1a]
  rw [hτR]
  exact hStacks.symm

end HodgeAtoms.Stack

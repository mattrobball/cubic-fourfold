module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.stacks_cap
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles
import StacksFrontier.AlgebraicGeometry.Chow.DominantPrimeCycle
import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Chow HodgeAtoms.Chow.StacksHomotopyBridge
open scoped Classical

universe u

namespace HodgeAtoms

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]

/-- Reindexing a Chow class along an equality of dimensions commutes with the comparison of the
two Chow groups. -/
theorem chowGroupCast_tauCeti_chowEquiv [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {m n : ℤ} (h : m = n) (a : ChowGroup X m) :
    Stacks.Chow.chowGroupCast (Stacks.Chow.fieldChowSituation k) (X ↘ Spec (.of k)) h
        (tauCeti_chowEquiv (X ↘ Spec (.of k)) m a) =
      tauCeti_chowEquiv (X ↘ Spec (.of k)) n (Eq.mp (congrArg (ChowGroup X) h) a) := by
  subst h
  exact Stacks.Chow.chowGroupCast_rfl _ _ _

/-- The comparison of Chow groups carries the first Chern cap operator of an invertible module to
the first Chern cap operator of the Stacks project. -/
theorem tauCeti_chowEquiv_chernCap_eq_capOnChow [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (L : X.Modules) [SheafOfModules.isInvertible X L]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (n : ℤ) (a : ChowGroup X (n + 1)) :
    tauCeti_chowEquiv (X ↘ Spec (.of k)) n (ChowGroup.chernCap k L a) =
      (Stacks.Chow.invCap (Stacks.Chow.fieldChowSituation k) (X ↘ Spec (.of k)) L).capOnChow
        (Stacks.Chow.fieldChowSituation k) (X ↘ Spec (.of k)) n
        (tauCeti_chowEquiv (X ↘ Spec (.of k)) (n + 1) a) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  rw [ChowGroup.chernCap_cycleClass, tauCeti_chowEquiv_cyclesChernCap_ofInvertible,
    tauCeti_chowEquiv_mk, Stacks.Chow.invCap_capOnChow_mk]

/-- The comparison of Chow groups preserves the degree of zero-cycle classes. -/
theorem chowDegree_tauCeti_chowEquiv [IsProper (X ↘ Spec (.of k))] (z : ChowGroup X 0) :
    Stacks.Chow.chowDegree (Stacks.Chow.fieldChowSituation k)
        (Stacks.Chow.fieldChowSituation_dimensionFunction_eq_zero k) (X ↘ Spec (.of k))
        (IsLocalRing.closedPoint k) (tauCeti_chowEquiv (X ↘ Spec (.of k)) 0 z) =
      (properDegreeOfZeroCycles k X).1 z := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of k))).mp inferInstance
  obtain ⟨α, rfl⟩ := cycleClass_surjective z
  rw [tauCeti_chowEquiv_mk]
  refine (Stacks.Chow.chowDegree_mk _ _ _ _ _).trans ?_
  refine (Stacks.Chow.cycleDegree_eq_degree _ (Stacks.Chow.fieldChowSituation_dimensionFunction_eq_zero k)
    _ _ _).trans ?_
  exact ((properDegreeOfZeroCycles_cycleClass k X α).trans (cyclesDegree_eq_degree k α)).symm

/-- The degree of the `d`-fold cap product of a `d`-dimensional class with the first Chern class of
an invertible module is the same for the two constructions of Chow groups. -/
theorem capDegree_tauCeti_chowEquiv [IsProper (X ↘ Spec (.of k))]
    (L : X.Modules) [SheafOfModules.isInvertible X L]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    (d : ℕ) (a : ChowGroup X (d : ℤ)) :
    Stacks.AlgebraicGeometry.capDegree k (X ↘ Spec (.of k)) (fun _ : Fin d => L)
        (tauCeti_chowEquiv (X ↘ Spec (.of k)) (d : ℤ) a) =
      (properDegreeOfZeroCycles k X).1 (ChernOperators.chernCapPow k L d 0
        (Eq.mp (congrArg (ChowGroup X) (zero_add (d : ℤ)).symm) a)) := by
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj
      X.ringCatSheaf.property L := ‹_›
  have hcap : ∀ (m n : ℤ) (h : m = n) (x : ChowGroup X (m + 1)),
      Eq.mp (congrArg (ChowGroup X) h) (ChowGroup.chernCap k L (n := m) x) =
        ChowGroup.chernCap k L (n := n)
          (Eq.mp (congrArg (ChowGroup X) (congrArg (· + 1) h)) x) := by
    rintro m _ rfl x
    rfl
  induction d with
  | zero =>
    rw [ChernOperators.chernCapPow_zero_apply]
    refine (Stacks.AlgebraicGeometry.capDegree_zero k (X ↘ Spec (.of k)) _ _).trans ?_
    refine (chowDegree_tauCeti_chowEquiv (k := k) a).trans (congrArg _ ?_)
    simp
  | succ d ih =>
    refine (Stacks.AlgebraicGeometry.capDegree_succ k (X ↘ Spec (.of k)) _ _).trans ?_
    rw [chowGroupCast_tauCeti_chowEquiv]
    refine (congrArg _ (tauCeti_chowEquiv_chernCap_eq_capOnChow L (d : ℤ) _).symm).trans ?_
    refine (ih _).trans ?_
    rw [ChernOperators.chernCapPow_succ_apply, hcap _ _ (zero_add (d : ℤ)).symm]
    simp

/-- The comparison of Chow groups carries the class of the whole of an integral scheme to the class
of its fundamental cycle. -/
theorem tauCeti_chowEquiv_genericPoint [AlgebraicGeometry.IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (n : ℤ)
    (hξ : genericPoint X ∈ pointsOfDimension X n) :
    tauCeti_chowEquiv (X ↘ Spec (.of k)) n
        (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint X) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩) =
      QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation k)
          (X ↘ Spec (.of k)) n)
        (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation k)
          (X ↘ Spec (.of k)) (𝟙 X) n) := by
  have hmem : Function.locallyFinsuppWithin.single (genericPoint X) (1 : ℤ) ∈
      Stacks.Chow.cyclesOfDimension (Stacks.Chow.fieldChowSituation k) (X ↘ Spec (.of k)) n :=
    tauCeti_cycles_eq (X ↘ Spec (.of k)) n ▸ HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ
  have hk : Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction
      (X ↘ Spec (.of k)) (genericPoint X) = n :=
    (Stacks.Chow.mem_cyclesOfDimension_iff_forall_point _ _ _ _).mp hmem _ (by simp)
  rw [tauCeti_chowEquiv_mk]
  refine congrArg _ (Subtype.ext ?_)
  refine Eq.trans ?_ (Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single
    (Stacks.Chow.fieldChowSituation k) (X ↘ Spec (.of k)) (𝟙 X) n hk).symm
  rfl

end HodgeAtoms

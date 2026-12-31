module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.proper_connected_reduced_curve_h0_unit_isomorphism
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
import all TauCeti.Topology.PureDimension
import Oka.AlgebraicGeometry.Modules.Coherent
import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology
import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
Arithmetic genus is computed from native coherent cohomology, after establishing
finiteness and vanishing. The prerequisites below are proved separately.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Limits
open Scheme.Modules
open Module (finrank)
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

noncomputable section

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.pure_dimension_one_bound"]
theorem pure_dimension_one_bound (D : Scheme.{0})
    (hD : TauCeti.IsPureDimensional 1 D) : topologicalKrullDim D ≤ 1 := by
  change Order.krullDim (IrreducibleCloseds D) ≤ 1
  unfold Order.krullDim
  apply iSup_le
  intro p
  obtain ⟨C, hC, hlast⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible _ p.last.isIrreducible
  have hsub (i : Fin (p.length + 1)) : (p i : Set D) ⊆ C := by
    intro x hx
    exact hlast ((p.monotone (Fin.le_last i)) hx)
  have hirr (i : Fin (p.length + 1)) :
      IsIrreducible (Subtype.val ⁻¹' (p i : Set D) : Set C) := by
    let g : ↥(p i : Set D) → ↥C := fun x => ⟨x.1, hsub i x.2⟩
    have : IrreducibleSpace (p i : Set D) := Subtype.irreducibleSpace (p i).isIrreducible
    have hg : Continuous g := continuous_subtype_val.subtype_mk _
    have hrange : Set.range g = Subtype.val ⁻¹' (p i : Set D) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    rw [← hrange, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ ↥(p i : Set D) :
      IsIrreducible (Set.univ : Set ↥(p i : Set D))).image g hg.continuousOn
  let q : LTSeries (IrreducibleCloseds C) :=
    { length := p.length
      toFun := fun i => ⟨Subtype.val ⁻¹' (p i : Set D), hirr i,
        (p i).isClosed.preimage continuous_subtype_val⟩
      step := by
        intro i
        simp only [Set.mem_ofPred_eq]
        have hstep : p i.castSucc < p i.succ := by
          simpa only [Set.mem_ofPred_eq] using p.step i
        have hle : (p i.castSucc : Set D) ⊆ (p i.succ : Set D) := hstep.le
        apply lt_of_le_not_ge
        · intro x hx
          exact hle hx
        · intro h
          apply hstep.not_ge
          change (p i.succ : Set D) ⊆ (p i.castSucc : Set D)
          intro x hx
          exact h (show (⟨x, hsub i.succ hx⟩ : C) ∈
            Subtype.val ⁻¹' (p i.succ : Set D) from hx) }
  calc
    (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := rfl
    _ ≤ topologicalKrullDim C := Order.LTSeries.length_le_krullDim q
    _ = 1 := hD C hC

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.native_structure_cohomology"]
theorem native_structure_cohomology (K : Type) [Field K] (D : Scheme.{0})
    [D.Over (Spec (.of K))] [IsProper (D ↘ Spec (.of K))]
    (hdim : topologicalKrullDim D ≤ 1) :
    (∀ i : ℕ,
      letI := Scheme.Modules.cohomologyBaseModule K D (SheafOfModules.unit D.ringCatSheaf) i
      FiniteDimensional K (Cohomology (X := D) (SheafOfModules.unit D.ringCatSheaf) i)) ∧
      (∀ i : ℕ, 1 < i → Subsingleton (Cohomology (X := D) (SheafOfModules.unit D.ringCatSheaf) i)) := by
  have : IsLocallyNoetherian D :=
    LocallyOfFiniteType.isLocallyNoetherian (D ↘ Spec (.of K))
  have : CompactSpace D :=
    (quasiCompact_iff_compactSpace (D ↘ Spec (.of K))).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian D := ⟨⟩
  have : NoetherianSpace D := IsNoetherian.noetherianSpace
  let F : D.Modules := SheafOfModules.unit D.ringCatSheaf
  have hF : SheafOfModules.IsCoherent F := AlgebraicGeometry.Scheme.isCoherent_unit D
  have hcoh := proper_curve_cohomology K D (D ↘ Spec (.of K)) hdim F hF
  refine ⟨?_, hcoh.2⟩
  intro j
  exact hcoh.1 j


@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.arithmetic_genus"]
def arithmeticGenus (K : Type) [Field K] (D : Scheme.{0})
    [D.Over (Spec (.of K))] [IsProper (D ↘ Spec (.of K))]
    (hdim : topologicalKrullDim D ≤ 1) : ℤ :=
  letI := (native_structure_cohomology K D hdim).1 0
  letI := (native_structure_cohomology K D hdim).1 1
  1 - Scheme.Modules.eulerCharBelow K D (SheafOfModules.unit D.ringCatSheaf) 2

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.arithmetic_genus_formula"]
theorem arithmetic_genus_formula (K : Type) [Field K] [IsAlgClosed K] (D : Scheme.{0})
    [D.Over (Spec (.of K))] [IsProper (D ↘ Spec (.of K))] [ConnectedSpace D]
    [AlgebraicGeometry.IsReduced D] (hD : TauCeti.IsPureDimensional 1 D) :
    letI := Scheme.Modules.cohomologyBaseModule K D (SheafOfModules.unit D.ringCatSheaf) 0
    letI := Scheme.Modules.cohomologyBaseModule K D (SheafOfModules.unit D.ringCatSheaf) 1
    let hdim := pure_dimension_one_bound D hD
    letI := (native_structure_cohomology K D hdim).1 1
    letI : FiniteDimensional K (Cohomology (X := D) (InvertibleSheaf.trivial D).obj 1) := by
      rw [InvertibleSheaf.trivial_obj]
      let := Scheme.Modules.cohomologyBaseModule K D
        (SheafOfModules.free (R := D.ringCatSheaf) PUnit) 1
      exact Module.Finite.equiv
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso K
          (TauCeti.SheafOfModules.freePUnitIsoUnit D.ringCatSheaf) 1).symm
    arithmeticGenus K D hdim =
        (finrank K (Cohomology (X := D) (SheafOfModules.unit D.ringCatSheaf) 1) : ℤ) ∧
      arithmeticGenus K D hdim = (Scheme.genus K D : ℤ) ∧
      (arithmeticGenus K D hdim = 0 ↔
        Subsingleton (Cohomology (X := D) (SheafOfModules.unit D.ringCatSheaf) 1)) := by
  dsimp only
  let := Scheme.Modules.cohomologyBaseModule K D (SheafOfModules.unit D.ringCatSheaf) 0
  let := Scheme.Modules.cohomologyBaseModule K D (SheafOfModules.unit D.ringCatSheaf) 1
  let hdim := pure_dimension_one_bound D hD
  have := (native_structure_cohomology K D hdim).1 1
  let F : D.Modules := SheafOfModules.unit D.ringCatSheaf
  let unit : K →ₗ[K] Γ(F, ⊤) :=
    { toFun := Scheme.Modules.baseRingToGlobalSections K D
      map_add' := (Scheme.Modules.baseRingToGlobalSections K D).map_add
      map_smul' := by
        intro c x
        change Scheme.Modules.baseRingToGlobalSections K D (c * x) = _
        change Scheme.Modules.baseRingToGlobalSections K D (c * x) =
          Scheme.Modules.baseRingToGlobalSections K D c *
            Scheme.Modules.baseRingToGlobalSections K D x
        exact map_mul _ c x }
  let unitH0 :=
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv K D F).symm.toLinearMap.comp unit
  have hb : Function.Bijective unitH0 :=
    proper_connected_reduced_curve_h0_unit_isomorphism K D hD
  let e : K ≃ₗ[K] Cohomology (X := D) (SheafOfModules.unit D.ringCatSheaf) 0 :=
    LinearEquiv.ofBijective unitH0 hb
  have h0 : finrank K (Cohomology (X := D) (SheafOfModules.unit D.ringCatSheaf) 0) = 1 := by
    rw [← e.finrank_eq, Module.finrank_self]
  have hpa : arithmeticGenus K D hdim =
      (finrank K (Cohomology (X := D) (SheafOfModules.unit D.ringCatSheaf) 1) : ℤ) := by
    unfold arithmeticGenus
    erw [Scheme.Modules.eulerCharBelow_two]
    rw [h0]
    push_cast
    ring
  refine ⟨hpa, ?_, ?_⟩
  · rw [hpa, Scheme.genus_def, InvertibleSheaf.trivial_obj,
      Scheme.Modules.finrank_cohomology_congr K (TauCeti.SheafOfModules.freePUnitIsoUnit _) 1]
  · rw [hpa, Nat.cast_eq_zero]
    exact Module.finrank_zero_iff

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

/-- A family `π : X ⟶ S` over a `ℂ`-scheme `S` has arithmetic genus zero when every geometric
fibre over an algebraically closed field containing `ℂ` has vanishing `H¹` of its structure
sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero", no_expose]
def GenusZero {X S : Scheme.{0}} (π : X ⟶ S) (sS : S ⟶ Spec (.of ℂ)) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S),
    s ≫ sS = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) →
    Subsingleton (Cohomology (SheafOfModules.unit (Limits.pullback π s).ringCatSheaf) 1)

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.family_fiber_agreement"]
theorem genusZero_iff_fiber_arithmeticGenus_zero {X S : Scheme.{0}} (π : X ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π] (sS : S ⟶ Spec (.of ℂ)) :
    GenusZero π sS ↔
      ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
        (s : Spec (.of K) ⟶ S) (_hs : s ≫ sS =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ K))),
        let D := Limits.pullback π s
        letI : D.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
        letI : IsProper (D ↘ Spec (.of K)) :=
          show IsProper (pullback.snd π s) from inferInstance
        arithmeticGenus K D
          ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field
            (pullback.snd π s)).mp inferInstance).2 = 0 := by
  have hfiber (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S) :
      let D := Limits.pullback π s
      letI : D.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      letI : IsProper (D ↘ Spec (.of K)) :=
        show IsProper (pullback.snd π s) from inferInstance
      arithmeticGenus K D
        ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field
          (pullback.snd π s)).mp inferInstance).2 = 0 ↔
        Subsingleton (Cohomology (X := D) (SheafOfModules.unit D.ringCatSheaf) 1) := by
    dsimp only
    let D : Scheme.{0} := Limits.pullback π s
    let : D.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    have : IsProper (D ↘ Spec (.of K)) :=
      show IsProper (pullback.snd π s) from inferInstance
    have : ConnectedSpace D :=
      GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd π s)
    have hnodal := prestableFamily_geometricFiber_nodal π K s
    have : AlgebraicGeometry.IsReduced D := hnodal.1
    have hpure : TauCeti.IsPureDimensional 1 D := by
      exact hnodal.2.1
    exact (arithmetic_genus_formula K D hpure).2.2
  constructor
  · intro h K _ _ _ s hs
    exact (hfiber K s).mpr (h K s hs)
  · intro h K _ _ _ s hs
    exact (hfiber K s).mp (h K s hs)

end

end HodgeAtoms

#print axioms HodgeAtoms.GenusZero
#print axioms HodgeAtoms.arithmeticGenus
#print axioms HodgeAtoms.native_structure_cohomology
#print axioms HodgeAtoms.arithmetic_genus_formula
#print axioms HodgeAtoms.genusZero_iff_fiber_arithmeticGenus_zero

#print axioms HodgeAtoms.pure_dimension_one_bound
#print axioms HodgeAtoms.proper_curve_cohomology

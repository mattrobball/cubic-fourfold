module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
public import StacksFrontier.AlgebraicGeometry.Chow.Gysin42.FlatPullback
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalenceDefs
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.RelativeDimension
public import StacksFrontier.Topology.Dimension.Equidimensional
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.AlgebraicGeometry.Fibers.Dimension
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Chow HodgeAtoms.Chow.StacksHomotopyBridge
open Topology TopologicalSpace
open scoped TensorProduct Classical

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace HodgeAtoms.Stack

universe u

/-- A morphism of pure relative dimension `r` has Stacks relative dimension `r`. -/
theorem stacksRelativeDimension_of_pureRelativeDimension
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (r : ℕ)
    [TauCeti.AlgebraicGeometry.PureRelativeDimension r f] :
    Stacks.AlgebraicGeometry.RelativeDimension f r := by
  intro y hy
  have hpure : TauCeti.IsPureDimensional r (f.fiber y) :=
    TauCeti.AlgebraicGeometry.PureRelativeDimension.isPureDimensional_fiber (d := r) f y
  have hcomp : ∀ Z ∈ irreducibleComponents (f.fiber y),
      topologicalKrullDim Z = (r : WithBot ℕ∞) :=
    TauCeti.isPureDimensional_iff.mp hpure
  refine ⟨fun Z hZ W hW => by rw [hcomp Z hZ, hcomp W hW], ?_⟩
  obtain ⟨z⟩ := hy
  let C : irreducibleComponents (f.fiber y) :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents (f.fiber y)]
  have hconst : (⨆ D : irreducibleComponents (f.fiber y), topologicalKrullDim D.val) =
      (⨆ _ : irreducibleComponents (f.fiber y), (r : WithBot ℕ∞)) :=
    iSup_congr fun D => hcomp D.val D.property
  rw [hconst]
  haveI : Nonempty (irreducibleComponents (f.fiber y)) := ⟨C⟩
  exact ciSup_const

/-- At a point where the relative dimension of a flat morphism is the base dimension plus the
relative dimension, the Stacks flat pullback weight is TauCeti's fibre multiplicity. -/
theorem flatPullbackWeight_eq_pullbackMultiplicity
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [Flat f]
    (r : ℕ) {m : ℤ} {x : X}
    (hdim_max : (∀ z : X, f.base z = f.base x → z ⤳ x → z = x) →
      Stacks.Chow.relativeDimension
        (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x = m + (r : ℤ)) :
    Stacks.Chow.flatPullbackWeight (Stacks.Chow.fieldChowSituation k) sX f (m + (r : ℤ)) x =
      (AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity f x : ℤ) := by
  classical
  have mem_genericPoints_of_maximal :
      ∀ {Z : Scheme.{u}} [IsLocallyNoetherian Z] {z : Z},
        (∀ w : Z, w ⤳ z → w = z) → z ∈ genericPoints Z := by
    intro Z _ z hmax
    let S : Set Z := irreducibleComponent z
    have hS : S ∈ irreducibleComponents Z := irreducibleComponent_mem_irreducibleComponents z
    have hzS : z ∈ S := mem_irreducibleComponent
    have hclosed : IsClosed S := isClosed_of_mem_irreducibleComponents S hS
    let g := hS.1.genericPoint
    have hg : IsGenericPoint g S := hS.1.isGenericPoint_genericPoint hclosed
    have hgz : g ⤳ z := by
      rw [specializes_iff_mem_closure, hg]
      exact hzS
    have hzeq : g = z := hmax g hgz
    change closure ({z} : Set Z) ∈ irreducibleComponents Z
    rw [← hzeq, hg]
    exact hS
  have hbridge :
      Stacks.Chow.flatPullbackWeight (Stacks.Chow.fieldChowSituation k) sX f (m + (r : ℤ)) x =
        (if ∀ z : X, f.base z = f.base x → z ⤳ x → z = x then
          ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
            Ideal.map (f.stalkMap x).hom
              (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.base x))))).toNat : ℤ)
        else 0) := by
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    let I : X.IdealSheafData :=
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({f.base x} : Set Y))).comap f
    have hrange : Set.range I.subschemeι.base = f.base ⁻¹' closure ({f.base x} : Set Y) := by
      have h1 : Set.range I.subschemeι.base = (I.support : Set X) := I.range_subschemeι
      rw [h1]
      change ((Scheme.IdealSheafData.support
        ((Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({f.base x} : Set Y))).comap f)) :
        Set X) = f.base ⁻¹' closure ({f.base x} : Set Y)
      rw [Scheme.IdealSheafData.support_comap]
      simp
    by_cases hmax : ∀ z : X, f.base z = f.base x → z ⤳ x → z = x
    · have hdim : Stacks.Chow.relativeDimension
          (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x = m + (r : ℤ) :=
        hdim_max hmax
      have hx_mem : x ∈ Set.range I.subschemeι.base := by
        rw [hrange, Set.mem_preimage]
        exact subset_closure (Set.mem_singleton _)
      obtain ⟨ξ, hξ⟩ := hx_mem
      have : IsLocallyNoetherian I.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ sX)
      have hξ_gen : ξ ∈ genericPoints I.subscheme := by
        refine mem_genericPoints_of_maximal fun w hw => ?_
        have hwx : I.subschemeι.base w ⤳ x := by
          rw [← hξ]
          exact hw.map I.subschemeι.continuous
        have hfw_spec : f.base (I.subschemeι.base w) ⤳ f.base x := hwx.map f.continuous
        have hfw_mem : f.base (I.subschemeι.base w) ∈ closure ({f.base x} : Set Y) := by
          have hw_range : I.subschemeι.base w ∈ Set.range I.subschemeι.base := ⟨w, rfl⟩
          rwa [hrange, Set.mem_preimage] at hw_range
        have hfx_spec : f.base x ⤳ f.base (I.subschemeι.base w) :=
          specializes_iff_mem_closure.mpr hfw_mem
        have hf_eq : f.base (I.subschemeι.base w) = f.base x :=
          (hfw_spec.antisymm hfx_spec).eq
        have hiw_eq : I.subschemeι.base w = x := hmax (I.subschemeι.base w) hf_eq hwx
        exact I.subschemeι.isClosedEmbedding.injective (hiw_eq.trans hξ.symm)
      have hex : ∃ ξ' : genericPoints I.subscheme, I.subschemeι.base ξ'.val = x :=
        ⟨⟨ξ, hξ_gen⟩, hξ⟩
      rw [Stacks.Chow.flatPullbackWeight_eq_length_quotient_extendedMaximalIdeal
        (Stacks.Chow.fieldChowSituation k) sX f (m + (r : ℤ)) x hex hdim, ite_eq_left hmax]
    · rw [ite_eq_right hmax]
      unfold Stacks.Chow.flatPullbackWeight Stacks.Chow.closedSubschemeCycleCoeff
      split_ifs with hex
      · exfalso
        apply hmax
        obtain ⟨⟨ξ, hξ_gen⟩, hξ_eq, -⟩ := hex
        intro z hfz hzx
        have hz_mem : z ∈ Set.range I.subschemeι.base := by
          rw [hrange, Set.mem_preimage, hfz]
          exact subset_closure (Set.mem_singleton _)
        obtain ⟨w, hw⟩ := hz_mem
        have hwξ : w ⤳ ξ := by
          rw [specializes_iff_mem_closure]
          have himg : I.subschemeι.base ξ ∈ closure ({I.subschemeι.base w} : Set X) := by
            rw [hξ_eq, hw]
            exact specializes_iff_mem_closure.mp hzx
          have hcl := I.subschemeι.isClosedEmbedding.closure_image_eq ({w} : Set I.subscheme)
          rw [Set.image_singleton] at hcl
          rw [hcl] at himg
          obtain ⟨u, hu, hu_eq⟩ := himg
          have := I.subschemeι.isClosedEmbedding.injective hu_eq
          rwa [← this]
        have hS : closure ({ξ} : Set I.subscheme) ∈ irreducibleComponents I.subscheme := hξ_gen
        have hw_eq : w = ξ := by
          have hSw : closure ({ξ} : Set I.subscheme) ⊆ closure ({w} : Set I.subscheme) :=
            closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hwξ))
              isClosed_closure
          have hcl_eq : closure ({w} : Set I.subscheme) = closure ({ξ} : Set I.subscheme) :=
            le_antisymm (hS.2 isIrreducible_singleton.closure hSw) hSw
          exact (isGenericPoint_closure (x := w)).eq (hcl_eq ▸ isGenericPoint_closure (x := ξ))
        rw [← hw, hw_eq, hξ_eq]
      · rfl
  rw [hbridge]
  by_cases hmax : ∀ z : X, f.base z = f.base x → z ⤳ x → z = x
  · have hgen : f.IsFiberGenericPoint x := (f.isFiberGenericPoint_iff_forall_specializes x).mpr hmax
    rw [ite_eq_left hmax, AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_of_isFiberGenericPoint f hgen]
  · have hgen : ¬ f.IsFiberGenericPoint x :=
      fun h => hmax ((f.isFiberGenericPoint_iff_forall_specializes x).mp h)
    rw [ite_eq_right hmax,
      AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_of_not_isFiberGenericPoint f hgen,
      Nat.cast_zero]

/-- The TauCeti–Stacks comparison of Chow groups is compatible with flat pullback. -/
theorem tauCeti_chowEquiv_flatPullback
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Flat f] [LocallyOfFiniteType f] (r : ℕ)
    [TauCeti.AlgebraicGeometry.PureRelativeDimension r f]
    (n : ℤ) (a : ChowGroup Y n) :
    tauCeti_chowEquiv (X ↘ Spec (.of k)) (n + r)
        (HodgeAtoms.Chow.ChowGroup.flatPullback k f r a) =
      Stacks.Chow.flatPullbackChowOfRelativeDimension (Stacks.Chow.fieldChowSituation k)
        (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) f
        (CategoryTheory.comp_over f (Spec (.of k))) r
        (stacksRelativeDimension_of_pureRelativeDimension f r) n
        (tauCeti_chowEquiv (Y ↘ Spec (.of k)) n a) := by
  have hfStacks : Stacks.AlgebraicGeometry.RelativeDimension f r :=
    stacksRelativeDimension_of_pureRelativeDimension f r
  classical
  have hHeight :
      ∀ {Z : Scheme.{u}} (sZ : Z ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sZ] (z : Z),
        Order.height z =
          ((Stacks.Chow.relativeDimension
            (Stacks.Chow.fieldChowSituation k).dimensionFunction sZ z).toNat : ℕ∞) := by
    intro Z sZ _ z
    let W := Stacks.Chow.integralComponentAt z
    haveI : AlgebraicGeometry.IsIntegral W.subscheme :=
      Stacks.Chow.isIntegral_integralComponentAt z
    have hgen : IsGenericPoint (genericPoint W.subscheme) (Set.univ : Set W.subscheme) :=
      genericPoint_spec W.subscheme
    have hr : Set.range W.subschemeι.base = closure ({z} : Set Z) := by
      simp [W]
    have hpt : W.subschemeι (genericPoint W.subscheme) = z := by
      have h1 : IsGenericPoint (W.subschemeι (genericPoint W.subscheme))
          (closure (W.subschemeι '' (Set.univ : Set W.subscheme))) :=
        (genericPoint_spec W.subscheme).image W.subschemeι.continuous
      rw [Set.image_univ, W.subschemeι.isClosedEmbedding.isClosed_range.closure_eq, hr] at h1
      exact h1.eq isGenericPoint_closure
    have h1 := HodgeAtoms.topologicalKrullDim_eq_height_of_isClosedImmersion W.subschemeι
    rw [hpt] at h1
    have h2 := Stacks.Chow.topologicalKrullDim_eq_relativeDimension_toNat
      (Stacks.Chow.fieldChowSituation k) (fun _ _ => rfl) sZ W.subschemeι
      (genericPoint W.subscheme) hgen
    rw [hpt] at h2
    exact WithBot.coe_injective (h1.symm.trans h2)
  obtain ⟨α, rfl⟩ := cycleClass_surjective a
  have hcycles :
      AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (X ↘ Spec (.of k)) (n + r))
          (cyclesPullback k f r α) =
        Stacks.Chow.flatPullback (Stacks.Chow.fieldChowSituation k)
          (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) f
          (CategoryTheory.comp_over f (Spec (.of k))) r hfStacks n
          (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (Y ↘ Spec (.of k)) n) α) := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro x
    have hL : (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (X ↘ Spec (.of k)) (n + r))
          (cyclesPullback k f r α) : AlgebraicCycle X ℤ) x =
        (α : AlgebraicCycle Y ℤ) (f x) * (AlgebraicCycle.pullbackMultiplicity f x : ℤ) := by
      rw [AddEquiv.addSubgroupCongr_apply]
      exact TauCeti.AlgebraicGeometry.Chow.cyclesPullback_apply f r α x
    have hR : (Stacks.Chow.flatPullback (Stacks.Chow.fieldChowSituation k)
          (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) f
          (CategoryTheory.comp_over f (Spec (.of k))) r hfStacks n
          (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (Y ↘ Spec (.of k)) n) α) :
          AlgebraicCycle X ℤ) x =
        (α : AlgebraicCycle Y ℤ) (f x) *
          Stacks.Chow.flatPullbackWeight (Stacks.Chow.fieldChowSituation k)
            (X ↘ Spec (.of k)) f (n + (r : ℤ)) x := by
      rw [Stacks.Chow.flatPullback_apply, AddEquiv.addSubgroupCongr_apply]
    rw [hL, hR]
    by_cases hα : (α : AlgebraicCycle Y ℤ) (f x) = 0
    · rw [hα, zero_mul, zero_mul]
    · congr 1
      have hmem : f x ∈ pointsOfDimension Y n :=
        (mem_cyclesOfDimension_iff.mp α.2) (Function.mem_support.mpr hα)
      obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp hmem
      have hdim_max : (∀ z : X, f.base z = f.base x → z ⤳ x → z = x) →
          Stacks.Chow.relativeDimension
            (Stacks.Chow.fieldChowSituation k).dimensionFunction
              (X ↘ Spec (.of k)) x = (m : ℤ) + (r : ℤ) := by
        intro hmax
        have hgen : f.IsFiberGenericPoint x :=
          (f.isFiberGenericPoint_iff_forall_specializes x).mpr hmax
        have hheight := TauCeti.AlgebraicGeometry.height_eq_height_add_of_isFiberGenericPoint
          (k := k) f r hgen
        have hx1 := hHeight (X ↘ Spec (.of k)) x
        rw [hm] at hheight
        have hcast : Order.height x = ((m + r : ℕ) : ℕ∞) := by
          rw [hheight, Nat.cast_add]
        have htoNat :
            (Stacks.Chow.relativeDimension
              (Stacks.Chow.fieldChowSituation k).dimensionFunction
                (X ↘ Spec (.of k)) x).toNat = m + r := by
          exact_mod_cast hx1.symm.trans hcast
        have hnn := Stacks.Chow.relativeDimension_nonneg
          (Stacks.Chow.fieldChowSituation k) (fun _ _ => rfl) (X ↘ Spec (.of k)) x
        omega
      have hrel :
          Stacks.Chow.flatPullbackWeight (Stacks.Chow.fieldChowSituation k)
              (X ↘ Spec (.of k)) f (n + (r : ℤ)) x =
            (AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity f x : ℤ) := by
        rw [← hmn]
        exact flatPullbackWeight_eq_pullbackMultiplicity (X ↘ Spec (.of k)) f r hdim_max
      exact hrel.symm
  calc
    tauCeti_chowEquiv (X ↘ Spec (.of k)) (n + r)
        (HodgeAtoms.Chow.ChowGroup.flatPullback k f r (cycleClass α))
      = tauCeti_chowEquiv (X ↘ Spec (.of k)) (n + r)
          (cycleClass (cyclesPullback k f r α)) := by
        rw [HodgeAtoms.Chow.ChowGroup.flatPullback_cycleClass]
    _ = QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences
          (Stacks.Chow.fieldChowSituation k) (X ↘ Spec (.of k)) (n + r))
          (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (X ↘ Spec (.of k)) (n + r))
            (cyclesPullback k f r α)) := by
        rw [tauCeti_chowEquiv_mk]
    _ = QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences
          (Stacks.Chow.fieldChowSituation k) (X ↘ Spec (.of k)) (n + r))
          (Stacks.Chow.flatPullback (Stacks.Chow.fieldChowSituation k)
            (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) f
            (CategoryTheory.comp_over f (Spec (.of k))) r hfStacks n
            (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (Y ↘ Spec (.of k)) n) α)) := by
        congr 1
    _ = Stacks.Chow.flatPullbackChowOfRelativeDimension (Stacks.Chow.fieldChowSituation k)
          (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) f
          (CategoryTheory.comp_over f (Spec (.of k))) r hfStacks n
          (tauCeti_chowEquiv (Y ↘ Spec (.of k)) n (cycleClass α)) := by
        rw [tauCeti_chowEquiv_mk, Stacks.Chow.flatPullbackChowOfRelativeDimension_mk]

end HodgeAtoms.Stack

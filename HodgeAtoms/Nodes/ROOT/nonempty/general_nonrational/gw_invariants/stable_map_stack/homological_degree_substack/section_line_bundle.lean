module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.pullback_dual_euler_degree_eq_finrank_comap
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import TauCeti.AlgebraicGeometry.BaseChangeSection
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import StacksFrontier.AlgebraicGeometry.AffineClosedUnion.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.EtaDerivedEmptySupport
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.ClosedImmersionBaseChange
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.HilbertCycleOfClosedImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms

/-- The line bundle of a section of a prestable family restricts to the fiber over a
field-valued point with Euler degree one: the comap of the section ideal along the fiber
inclusion is the ideal of the base-changed section, whose subscheme is the point. -/
theorem eulerDegree_pullback_fiber_dual_ker_section_eq_one
    {S C : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    (σ : S ⟶ C) (hσ : σ ≫ π = 𝟙 S) (hσclosed : IsClosedImmersion σ)
    (U : C.Opens) (hU : Set.range σ ⊆ U) [SmoothOfRelativeDimension 1 (U.ι ≫ π)]
    (hI : (Scheme.Hom.ker σ).IsEffectiveCartier)
    (K : Type) [Field K] (b : Spec (.of K) ⟶ S) :
    letI : (pullback π b).Over (Spec (.of K)) := ⟨pullback.snd π b⟩
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (pullback.fst π b)).obj hI.toInvertibleSheaf.dual) = 1 := by
  classical
  haveI := hσclosed
  letI : (pullback π b).Over (Spec (.of K)) := ⟨pullback.snd π b⟩
  have hrel : (Scheme.Hom.ker σ).IsRelativeEffectiveCartier π :=
    AlgebraicGeometry.Scheme.Hom.isRelativeEffectiveCartier_ker_of_comp_eq_id σ hσ U hU
  have hcomapI : ((Scheme.Hom.ker σ).comap (pullback.fst π b)).IsEffectiveCartier :=
    hrel.isEffectiveCartier_comap_of_field b
  have heq : (Scheme.Hom.ker σ).subschemeι ≫ π =
      (Stacks.Chow.HilbertCycleDatum.kerSubschemeIso σ).inv := by
    rw [Stacks.Chow.HilbertCycleDatum.ker_subschemeι_comp, hσ, Category.comp_id]
  have hiso : IsIso ((Scheme.Hom.ker σ).subschemeι ≫ π) := by
    rw [heq]
    infer_instance
  haveI : IsProper ((pullback π b) ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.snd π b))
  haveI : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback π b)).obj 0) :=
    finiteDimensional_cohomology_of_isProper K _ _ 0
  haveI : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback π b)).obj 1) :=
    finiteDimensional_cohomology_of_isProper K _ _ 1
  have hfin' : ((((Scheme.Hom.ker σ).comap (pullback.fst π b)).subschemeι ≫
      pullback.snd π b).finrank (IsLocalRing.closedPoint K) : ℤ) = 1 := by
    have h := AlgebraicGeometry.Scheme.IdealSheafData.finrank_comap_of_isPullback
      (Scheme.Hom.ker σ) π (pullback.fst π b) (pullback.snd π b) b
      ({ w := pullback.condition, isLimit' := ⟨pullbackIsPullback π b⟩ } : IsPullback (pullback.fst π b) (pullback.snd π b) π b)
      (IsLocalRing.closedPoint K)
    rw [h]
    have h1 : (((Scheme.Hom.ker σ).subschemeι ≫ π).finrank
        (b (IsLocalRing.closedPoint K))) = 1 :=
      congrFun (Scheme.Hom.finrank_eq_one_of_isIso ((Scheme.Hom.ker σ).subschemeι ≫ π))
        (b (IsLocalRing.closedPoint K))
    exact_mod_cast h1
  have hfin : ((((Scheme.Hom.ker σ).comap (pullback.fst π b)).subschemeι ≫
      ((pullback π b) ↘ Spec (.of K))).finrank (IsLocalRing.closedPoint K) : ℤ) = 1 := hfin'
  have hiso2 : IsIso (((Scheme.Hom.ker σ).comap (pullback.fst π b)).subschemeι ≫
      pullback.snd π b) :=
    AlgebraicGeometry.Scheme.IdealSheafData.isIso_comap_subschemeι_comp_of_isPullback
      (Scheme.Hom.ker σ)
      ({ w := pullback.condition, isLimit' := ⟨pullbackIsPullback π b⟩ } :
        IsPullback (pullback.fst π b) (pullback.snd π b) π b)
  haveI := hiso2
  haveI : IsFinite (((Scheme.Hom.ker σ).comap (pullback.fst π b)).subschemeι ≫
      ((pullback π b) ↘ Spec (.of K))) :=
    inferInstanceAs (IsFinite (((Scheme.Hom.ker σ).comap (pullback.fst π b)).subschemeι ≫
      pullback.snd π b))
  rw [HodgeAtoms.BlowupCoefficientRings.pullbackDualEulerDegreeEqFinrankComap
    (pullback.fst π b) (Scheme.Hom.ker σ) hI hcomapI (IsLocalRing.closedPoint K), hfin]

/-- The line bundle of a section of a prestable family pulls back trivially along a map
from an integral curve scheme whose image is disjoint from the section: the comap ideal
is the unit ideal. -/
theorem eulerDegree_pullback_dual_ker_section_eq_zero_of_disjoint
    {S C : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    (σ : S ⟶ C) (hσ : σ ≫ π = 𝟙 S) (hσclosed : IsClosedImmersion σ)
    (hI : (Scheme.Hom.ker σ).IsEffectiveCartier)
    (K : Type) [Field K] {X : Scheme.{0}} [X.Over (Spec (.of K))] [IsIntegral X] (s : X ⟶ C)
    (hsgen : s (genericPoint X) ∉ Set.range σ)
    (hsdisj : Disjoint (Set.range s) (Set.range σ)) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback s).obj
        hI.toInvertibleSheaf.dual) = 0 := by
  classical
  haveI := hσclosed
  have hsupp : s (genericPoint X) ∉ (Scheme.Hom.ker σ).support := by
    change s (genericPoint X) ∉ ((Scheme.Hom.ker σ).support : Set C)
    rw [Stacks.AffineClosedUnion.support_ker_eq_range]
    exact hsgen
  have hcomapI : ((Scheme.Hom.ker σ).comap s).IsEffectiveCartier :=
    hI.comap_of_isIntegral s hsupp
  have htop : (Scheme.Hom.ker σ).comap s = ⊤ := by
    apply Stacks.Divisors.Eta.eq_top_of_supportSet_eq_empty
    apply Stacks.Divisors.Eta.supportSet_comap_eq_empty
    intro y hy
    have hy' : s y ∈ ((Scheme.Hom.ker σ).support : Set C) := hy
    rw [Stacks.AffineClosedUnion.support_ker_eq_range] at hy'
    exact Set.disjoint_left.mp hsdisj (Set.mem_range_self y) hy'
  rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
  have hmk1 : TauCeti.AlgebraicGeometry.LineBundleClass.mk hcomapI.toInvertibleSheaf = 1 := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_top]
    congr 1
    congr 1
  have hclass : TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback s).obj
        hI.toInvertibleSheaf.dual) = 1 := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      ← TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_inv,
      AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.pullback_mk_toInvertibleSheaf
        hI hcomapI, hmk1, inv_one]
  rw [hclass]
  exact @TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_one K _ X _
end HodgeAtoms

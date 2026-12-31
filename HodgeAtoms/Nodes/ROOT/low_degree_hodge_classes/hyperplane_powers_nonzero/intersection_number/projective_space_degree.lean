module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.point_integral.projective_zero_unit_integral
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import all TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import all TauCeti.AlgebraicGeometry.LineBundle.Basic
import Hironaka.Algebra.Proj.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import all TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Algebra.MvPolynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_chart_fundamental_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_chart_fundamental_class.api
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Category.MonCat.Adjunctions
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Equiv.Finite
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
public import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Preradical.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Presentable.«Type»
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Combinatorics.Configuration
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
import Mathlib.Data.FinEnum.Option
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Rat.Denumerable
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.MonoidLocalization.Order
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Algebra.Rat
import Mathlib.Topology.Algebra.Localization
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.List
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Topology.Order.Separable
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.Closeds
import Std.Sat.CNF.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory MonoidalCategory TauCeti
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
attribute [local instance 2000] ModuleCat.Algebra.instLinear
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- Every global section of `O(-1)` on `Proj ℂ[x₀, …, x₅]` is zero. -/
private theorem proj_neg_one_global_sections_eq_zero
    (s : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (-1), ⊤)) :
    s = 0 := by
  let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hx : ∀ i : Fin 6, MvPolynomial.X (R := ℂ) i ∈ A 1 := fun i =>
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i)
  let η : ProjectiveSpectrum A :=
    { asHomogeneousIdeal := ⊥
      isPrime := ⟨bot_ne_top, fun {x y} h => by
        simpa [Ideal.mem_bot] using mul_eq_zero.mp (Ideal.mem_bot.mp h)⟩
      not_irrelevant_le := fun hle =>
        MvPolynomial.X_ne_zero (R := ℂ) (0 : Fin 6)
          (Ideal.mem_bot.mp (hle (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (hx 0)))) }
  have : η.asHomogeneousIdeal.toIdeal.IsPrime := η.isPrime
  have hη : ∀ i : Fin 6, η ∈ Proj.basicOpen A (MvPolynomial.X (R := ℂ) i) := fun i h =>
    MvPolynomial.X_ne_zero (R := ℂ) i (Ideal.mem_bot.mp h)
  have hfrac : ∀ i : Fin 6, ∃ (m : ℕ) (p : MvPolynomial (Fin 6) ℂ),
      p.IsHomogeneous m ∧
        s.val ⟨η, trivial⟩ =
          Localization.mk p ⟨MvPolynomial.X i ^ (m + 1),
            fun h => hη i (η.isPrime.mem_of_pow_mem (m + 1) h)⟩ := by
    intro i
    let Ui := Proj.basicOpen A (MvPolynomial.X (R := ℂ) i)
    let sUi : Γ(Proj.twistingSheaf A (-1), Ui) :=
      (Proj.twistingSheaf A (-1)).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op s
    let ai : Γ(Proj A, Ui) :=
      (Proj.twistingSheaf.chartSectionsLinearEquiv (-1) (MvPolynomial.X i) (hx i) Ui le_rfl).symm sUi
    let qi : HomogeneousLocalization.Away A (MvPolynomial.X (R := ℂ) i) :=
      (Proj.basicOpenIsoAway A (MvPolynomial.X (R := ℂ) i) (hx i) one_pos).inv ai
    have hqi_eq : Proj.awayToSection A (MvPolynomial.X (R := ℂ) i) qi = ai :=
      Iso.inv_hom_id_apply (Proj.basicOpenIsoAway A (MvPolynomial.X (R := ℂ) i) (hx i) one_pos) ai
    have hsUi_eq : ai • Proj.twistingSheaf.chartGenerator (-1) (MvPolynomial.X i) (hx i) Ui le_rfl = sUi :=
      (Proj.twistingSheaf.chartSectionsLinearEquiv (-1) (MvPolynomial.X i) (hx i) Ui le_rfl).apply_symm_apply sUi
    obtain ⟨q, hq_rep⟩ := Quot.exists_rep qi
    have hq_mk : HomogeneousLocalization.mk q = qi := hq_rep
    obtain ⟨m, hm⟩ := q.den_mem
    have hm' : MvPolynomial.X (R := ℂ) i ^ m = (q.den : MvPolynomial (Fin 6) ℂ) := hm
    have hm_deg : m = q.deg := by
      have h1 : (MvPolynomial.X (R := ℂ) i ^ m).IsHomogeneous m := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow m
      have h2 : (MvPolynomial.X (R := ℂ) i ^ m).IsHomogeneous q.deg := by
        rw [hm']
        exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp q.den.property
      exact h1.inj_right h2 (pow_ne_zero m (MvPolynomial.X_ne_zero (R := ℂ) i))
    have hp_hom : (q.num : MvPolynomial (Fin 6) ℂ).IsHomogeneous m := by
      rw [hm_deg]
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp q.num.property
    have hp_mem : (q.num : MvPolynomial (Fin 6) ℂ) ∈ A (m • 1) := by
      rw [smul_eq_mul, mul_one]
      exact (MvPolynomial.mem_homogeneousSubmodule m _).mpr hp_hom
    have hqi_mk : qi =
        HomogeneousLocalization.Away.mk A (hx i) m (q.num : MvPolynomial (Fin 6) ℂ) hp_mem := by
      rw [← hq_mk]
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
      congr 1
      exact Subtype.ext hm'.symm
    have hai_val : (ai.val ⟨η, hη i⟩).val =
        Localization.mk (q.num : MvPolynomial (Fin 6) ℂ) ⟨MvPolynomial.X i ^ m,
          fun h => hη i (η.isPrime.mem_of_pow_mem m h)⟩ := by
      rw [← hqi_eq, hqi_mk]
      exact Proj.val_awayToSection_mk_apply (hx i) m (q.num : MvPolynomial (Fin 6) ℂ) hp_mem ⟨η, hη i⟩
    refine ⟨m, q.num, hp_hom, ?_⟩
    have hpt := congrArg (fun t : Γ(Proj.twistingSheaf A (-1), Ui) => t.val ⟨η, hη i⟩) hsUi_eq.symm
    have hcg := Proj.twistingSheaf.chartGenerator_apply (-1) (MvPolynomial.X (R := ℂ) i) (hx i) Ui le_rfl ⟨η, hη i⟩
    change s.val ⟨η, trivial⟩ = (ai.val ⟨η, hη i⟩).val *
      (Proj.twistingSheaf.chartGenerator (-1) (MvPolynomial.X i) (hx i) Ui le_rfl).val ⟨η, hη i⟩ at hpt
    rw [hpt, hai_val]
    refine (congrArg (Localization.mk (q.num : MvPolynomial (Fin 6) ℂ)
      ⟨MvPolynomial.X i ^ m, fun h => hη i (η.isPrime.mem_of_pow_mem m h)⟩ * ·) hcg).trans ?_
    rw [Localization.mk_mul]
    congr 1
    · change (q.num : MvPolynomial (Fin 6) ℂ) * MvPolynomial.X (R := ℂ) i ^ 0 = q.num
      simp
    · apply Subtype.ext
      change MvPolynomial.X (R := ℂ) i ^ m * MvPolynomial.X i ^ 1 = MvPolynomial.X i ^ (m + 1)
      rw [pow_one, pow_succ]
  obtain ⟨m, p, hp_hom, hp_eq⟩ := hfrac 0
  obtain ⟨n, q, hq_hom, hq_eq⟩ := hfrac 1
  have hpq : MvPolynomial.X (R := ℂ) (1 : Fin 6) ^ (n + 1) * p =
      MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ (m + 1) * q := by
    have hmk := hp_eq.symm.trans hq_eq
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmk
    obtain ⟨⟨c, hc⟩, hc_eq⟩ := hmk
    have hc_ne : c ≠ 0 := fun h => hc (Ideal.mem_bot.mpr h)
    exact mul_left_cancel₀ hc_ne hc_eq
  have hp0 : p = 0 := by
    by_contra hp_ne
    obtain ⟨ν, hν⟩ := MvPolynomial.support_nonempty.mpr hp_ne
    let μ : Fin 6 →₀ ℕ := Finsupp.single 1 (n + 1) + ν
    have hcoeff_lhs : (MvPolynomial.X (R := ℂ) (1 : Fin 6) ^ (n + 1) * p).coeff μ ≠ 0 := by
      rw [MvPolynomial.X_pow_eq_monomial]
      dsimp only [μ]
      rw [MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hν
    have hμ0 : μ 0 ≤ m := by
      have hsum : ν.sum (fun _ k => k) = m := by
        have hwt := hp_hom (MvPolynomial.mem_support_iff.mp hν)
        simpa [Finsupp.weight_apply] using hwt
      have hle : ν 0 ≤ ν.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        by_cases h0s : (0 : Fin 6) ∈ ν.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0s
        · rw [Finsupp.notMem_support_iff.mp h0s]
          exact Nat.zero_le _
      have h10 : Finsupp.single (1 : Fin 6) (n + 1) 0 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      simpa [μ, h10, hsum] using hle
    have hcoeff_rhs : (MvPolynomial.X (R := ℂ) (0 : Fin 6) ^ (m + 1) * q).coeff μ = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
      have hnotle : ¬ Finsupp.single (0 : Fin 6) (m + 1) ≤ μ := by
        intro hle
        have h0le := hle 0
        rw [Finsupp.single_eq_same] at h0le
        omega
      simp only [hnotle, ↓reduceIte]
    rw [hpq] at hcoeff_lhs
    exact hcoeff_lhs hcoeff_rhs
  have hs_η : s.val ⟨η, trivial⟩ = 0 := by
    rw [hp_eq, hp0, Localization.mk_zero]
  apply Subtype.ext
  funext x
  obtain ⟨V, hxV, iV, i, j, hij, ⟨c, hc⟩, ⟨d, hd⟩, hd_mem, hw⟩ := s.property x
  have hηV : η ∈ V := by
    obtain ⟨g, hg_sub, hxg⟩ :=
      (ProjectiveSpectrum.isTopologicalBasis_basic_opens A).exists_subset_of_mem_open hxV V.isOpen
    rcases hg_sub with ⟨r, rfl⟩
    have hr_ne : r ≠ 0 := fun h0 => hxg.1 (h0 ▸ x.1.asHomogeneousIdeal.zero_mem)
    exact hxg.2 (fun hbot => hr_ne (Ideal.mem_bot.mp hbot))
  have hc0 : c = 0 := by
    let dη : η.asHomogeneousIdeal.toIdeal.primeCompl := ⟨d, hd_mem ⟨η, hηV⟩⟩
    have h1 : Localization.mk c dη = Localization.mk 0 dη := by
      rw [Localization.mk_zero]
      exact (hw ⟨η, hηV⟩).symm.trans hs_η
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h1
    obtain ⟨⟨u, hu⟩, hu0⟩ := h1
    have hu_ne : u ≠ 0 := fun h => hu (Ideal.mem_bot.mpr h)
    have hd_ne : d ≠ 0 := fun h => hd_mem ⟨η, hηV⟩ (Ideal.mem_bot.mpr h)
    have huc : u * (d * c) = 0 := by simpa [dη] using hu0.symm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp huc).resolve_left hu_ne)).resolve_left hd_ne
  have hx_eq := hw ⟨x.1, hxV⟩
  change s.val x = Localization.mk c ⟨d, hd_mem ⟨x.1, hxV⟩⟩ at hx_eq
  rw [hx_eq, hc0, Localization.mk_zero]
  rfl

/-- The two models of the Serre twisting sheaf `O(1)` on `ℙ⁵_ℂ` — one transported from
`Proj ℂ[x₀, …, x₅]` via `cubicAmbientProjectiveSpaceComparison` and one pulled back from
`Proj (ULift ℤ)[x₀, …, x₅]` — are isomorphic as sheaves of modules. -/
private theorem projective_space_o1_sheaf_iso :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let A_Z := MvPolynomial.homogeneousSubmodule (Fin 6) (ULift ℤ)
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    let e : Proj A ≅ P5.left := Classical.choose cubicAmbientProjectiveSpaceComparison
    let projMap : P5.left ⟶ Proj A_Z :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj A_Z))
    Nonempty ((Scheme.Modules.pullback e.inv).obj (Proj.twistingSheaf A 1) ≅
      (Scheme.Modules.pullback projMap).obj (Proj.twistingSheaf A_Z 1)) := by
  intro A A_Z P5 e projMap
  let RZ := ULift.{0, 0} ℤ
  let a : RZ →+* ℂ := RingHom.comp (Int.castRingHom ℂ) ULift.ringEquiv.toRingHom
  let _ : Algebra RZ ℂ := a.toAlgebra
  have hR : Limits.IsTerminal (Spec (.of RZ)) := specULiftZIsTerminal
  let tTerm : Spec (.of RZ) ≅ ⊤_ Scheme := hR.uniqueUpToIso Limits.terminalIsTerminal
  let hPB := @Proj.isPullback_projMap (Fin 6) RZ _ ℂ _ a.toAlgebra
  let hPB' := hPB.of_iso
    (P' := Proj A)
    (X' := Spec (.of ℂ))
    (Y' := Proj A_Z)
    (Z' := ⊤_ Scheme)
    (fst' := Proj.projToSpec (Fin 6) ℂ)
    (snd' := @Proj.projMap (Fin 6) RZ _ ℂ _ a.toAlgebra)
    (f' := Limits.terminal.from (Spec (.of ℂ)))
    (g' := Limits.terminal.from (Proj A_Z))
    (Iso.refl (Proj A)) (Iso.refl (Spec (.of ℂ))) (Iso.refl (Proj A_Z)) tTerm
    (by dsimp only [A]; simp)
    (by dsimp only [A, A_Z, RZ]; simp)
    (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)
  let eCanon : Proj A ≅ P5.left := hPB'.isoPullback
  have heCanon_snd : eCanon.hom ≫ projMap = @Proj.projMap (Fin 6) RZ _ ℂ _ a.toAlgebra :=
    hPB'.isoPullback_hom_snd
  let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
  let hpullTwist : (Scheme.Modules.pullback (@Proj.projMap (Fin 6) RZ _ ℂ _ a.toAlgebra)).obj
      (Proj.twistingSheaf A_Z 1) ≅ F1 :=
    Proj.pullbackTwistingSheafIso
      (@Proj.gradedMap (Fin 6) RZ _ ℂ _ a.toAlgebra)
      (@Proj.irrelevant_le_map_gradedMap (Fin 6) RZ _ ℂ _ a.toAlgebra)
      (fun i : Fin 6 => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (R := RZ) i))
      (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top 5) 1
  let N5 : P5.left.Modules := (Scheme.Modules.pullback projMap).obj (Proj.twistingSheaf A_Z 1)
  let isoN : (Scheme.Modules.pullback eCanon.hom).obj N5 ≅ F1 :=
    (Scheme.Modules.pullbackComp eCanon.hom projMap).app (Proj.twistingSheaf A_Z 1) ≪≫
      (Scheme.Modules.pullbackCongr heCanon_snd).app (Proj.twistingSheaf A_Z 1) ≪≫
      hpullTwist
  let φ : Proj A ≅ Proj A := e ≪≫ eCanon.symm
  have hAuto : Nonempty ((Scheme.Modules.pullback φ.hom).obj F1 ≅ F1) := by
    obtain ⟨ePic, hePic_mk, hePic_add⟩ := projectiveSpacePicard
    have hePic_zero : ePic 0 = 1 := by
      have h0 := hePic_add 0 0
      rw [add_zero] at h0
      simpa using h0.symm
    have hePic_neg : ∀ m : ℤ, ePic (-m) = (ePic m)⁻¹ := by
      intro m
      apply eq_inv_of_mul_eq_one_left
      rw [← hePic_add, neg_add_cancel, hePic_zero]
    have hePic_zpow : ∀ m : ℤ, ePic m = (ePic 1) ^ m := by
      intro m
      induction m using Int.induction_on with
      | zero => simpa using hePic_zero
      | succ n ih => rw [hePic_add, ih, zpow_add_one]
      | pred n ih =>
        rw [sub_eq_add_neg, hePic_add, ih, hePic_neg 1, ← zpow_neg_one (ePic 1), ← zpow_add]
    let k : ℤ := ePic.symm (TauCeti.AlgebraicGeometry.LineBundleClass.pullback φ.hom (ePic 1))
    let l : ℤ := ePic.symm (TauCeti.AlgebraicGeometry.LineBundleClass.pullback φ.inv (ePic 1))
    have hlk : l * k = 1 := by
      apply ePic.injective
      rw [hePic_zpow (l * k), zpow_mul, ← hePic_zpow l]
      dsimp only [l]
      rw [Equiv.apply_symm_apply, ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_zpow,
        ← hePic_zpow k]
      dsimp only [k]
      rw [Equiv.apply_symm_apply, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
        φ.inv_hom_id, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id]
    have hk_cases : k = 1 ∨ k = -1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlk with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    rcases hk_cases with hk1 | hkn1
    · have hpb : TauCeti.AlgebraicGeometry.LineBundleClass.pullback φ.hom (ePic 1) = ePic 1 :=
        (ePic.apply_symm_apply _).symm.trans (congrArg ePic hk1)
      rw [hePic_mk 1, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff] at hpb
      exact hpb
    · exfalso
      have hpb : TauCeti.AlgebraicGeometry.LineBundleClass.pullback φ.hom (ePic 1) = ePic (-1) :=
        (ePic.apply_symm_apply _).symm.trans (congrArg ePic hkn1)
      rw [hePic_mk 1, hePic_mk (-1), TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff] at hpb
      obtain ⟨isoNeg⟩ := hpb
      have hx0 : MvPolynomial.X (R := ℂ) (0 : Fin 6) ∈ A 1 :=
        (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ 0)
      let η : ProjectiveSpectrum A :=
        { asHomogeneousIdeal := ⊥
          isPrime := ⟨bot_ne_top, fun {x y} h => by
            simpa [Ideal.mem_bot] using mul_eq_zero.mp (Ideal.mem_bot.mp h)⟩
          not_irrelevant_le := fun hle =>
            MvPolynomial.X_ne_zero (R := ℂ) (0 : Fin 6)
              (Ideal.mem_bot.mp (hle (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos hx0))) }
      have : η.asHomogeneousIdeal.toIdeal.IsPrime := η.isPrime
      let s1 : Γ(F1, ⊤) := Proj.toTwistingSheaf A (j := 1) rfl ⊤ ⟨MvPolynomial.X 0, hx0⟩
      have hs1_ne : s1 ≠ 0 := by
        intro h0
        let oneη : η.asHomogeneousIdeal.toIdeal.primeCompl :=
          ⟨1, η.asHomogeneousIdeal.toIdeal.primeCompl.one_mem⟩
        have hval : Localization.mk (MvPolynomial.X (R := ℂ) (0 : Fin 6)) oneη =
            Localization.mk 0 oneη := by
          rw [Localization.mk_zero]
          have hv := congrArg (fun s : Γ(F1, ⊤) => s.val ⟨η, trivial⟩) h0
          have hv1 := Proj.toTwistingSheaf_apply_apply (𝒜 := A) (j := 1) rfl ⊤ ⟨MvPolynomial.X 0, hx0⟩ ⟨η, trivial⟩
          exact hv1.symm.trans hv
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
        obtain ⟨⟨c, hc⟩, hc0⟩ := hval
        have hc_ne : c ≠ 0 := fun h => hc (Ideal.mem_bot.mpr h)
        have hmul : c * MvPolynomial.X (R := ℂ) (0 : Fin 6) = 0 := by simpa [oneη] using hc0.symm
        exact mul_ne_zero hc_ne (MvPolynomial.X_ne_zero (R := ℂ) (0 : Fin 6)) hmul
      let U : (Proj A).Modules := SheafOfModules.unit (Proj A).ringCatSheaf
      let f1 : U ⟶ F1 := (Scheme.Modules.unitHomEquivTop F1).symm s1
      have hf1_ne : f1 ≠ 0 := by
        intro h0
        apply hs1_ne
        have := congrArg (Scheme.Modules.unitHomEquivTop F1) h0
        rw [Equiv.apply_symm_apply, AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero] at this
        exact this
      let fNeg : U ⟶ Proj.twistingSheaf A (-1) :=
        (Scheme.Modules.pullbackObjUnitIso φ.hom).inv ≫
          (Scheme.Modules.pullback φ.hom).map f1 ≫ isoNeg.hom
      have hfNeg_ne : fNeg ≠ 0 := by
        intro h0
        apply hf1_ne
        have hmap0 : (Scheme.Modules.pullback φ.hom).map f1 = 0 := by
          have h1 := congrArg (fun g => (Scheme.Modules.pullbackObjUnitIso φ.hom).hom ≫ g) h0
          dsimp only [fNeg] at h1
          rw [Iso.hom_inv_id_assoc, Limits.comp_zero] at h1
          exact (cancel_mono isoNeg.hom).mp (h1.trans Limits.zero_comp.symm)
        have hcomp0 : (Scheme.Modules.pullback φ.inv).map ((Scheme.Modules.pullback φ.hom).map f1) = 0 := by
          rw [hmap0, Functor.map_zero]
        let natIso : Scheme.Modules.pullback φ.hom ⋙ Scheme.Modules.pullback φ.inv ≅ 𝟭 _ :=
          Scheme.Modules.pullbackComp φ.inv φ.hom ≪≫
            Scheme.Modules.pullbackCongr φ.inv_hom_id ≪≫
            Scheme.Modules.pullbackId (Proj A)
        have hnat := natIso.hom.naturality f1
        change (Scheme.Modules.pullback φ.inv).map ((Scheme.Modules.pullback φ.hom).map f1) ≫
            natIso.hom.app F1 = natIso.hom.app U ≫ f1 at hnat
        rw [hcomp0, Limits.zero_comp] at hnat
        exact (cancel_epi (natIso.hom.app U)).mp (hnat.symm.trans (Limits.comp_zero).symm)
      let sNeg : Γ(Proj.twistingSheaf A (-1), ⊤) :=
        (Scheme.Modules.unitHomEquivTop (Proj.twistingSheaf A (-1))) fNeg
      have hsNeg_ne : sNeg ≠ 0 := by
        intro h0
        apply hfNeg_ne
        exact (Scheme.Modules.unitHomEquivTop (Proj.twistingSheaf A (-1))).injective
          (h0.trans (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero _).symm)
      exact hsNeg_ne (proj_neg_one_global_sections_eq_zero sNeg)
  obtain ⟨isoPhi⟩ := hAuto
  have hcomp : e.inv ≫ φ.hom = eCanon.inv := by
    dsimp only [φ]
    rw [Iso.trans_hom, Iso.inv_hom_id_assoc]
    rfl
  let iso1 : (Scheme.Modules.pullback e.inv).obj F1 ≅ (Scheme.Modules.pullback eCanon.inv).obj F1 :=
    (Scheme.Modules.pullback e.inv).mapIso isoPhi.symm ≪≫
      (Scheme.Modules.pullbackComp e.inv φ.hom).app F1 ≪≫
      (Scheme.Modules.pullbackCongr hcomp).app F1
  let iso2 : (Scheme.Modules.pullback eCanon.inv).obj F1 ≅ N5 :=
    (Scheme.Modules.pullback eCanon.inv).mapIso isoN.symm ≪≫
      (Scheme.Modules.pullbackComp eCanon.inv eCanon.hom).app N5 ≪≫
      (Scheme.Modules.pullbackCongr eCanon.inv_hom_id).app N5 ≪≫
      (Scheme.Modules.pullbackId P5.left).app N5
  exact ⟨iso1 ≪≫ iso2⟩

/-- Isomorphic invertible sheaves on a smooth complex scheme of relative dimension `d` induce
holomorphic analytic line bundles with equal classes in `H¹(Y(ℂ), O_Y^*)`. -/
private theorem lineBundleClass_eq_of_invertibleSheaf_iso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (M₁ M₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (α : M₁.obj ≅ M₂.obj) :
    letI : (generalAnalyticLineBundle Y M₁).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y M₁).1 d
    letI : (generalAnalyticLineBundle Y M₂).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y M₂).1 d
    lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y M₁).Fiber =
      lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y M₂).Fiber := by
  let L₁ := generalAnalyticLineBundle Y M₁
  let L₂ := generalAnalyticLineBundle Y M₂
  have : L₁.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := (algebraicLineBundleCore_isHolomorphic Y M₁).1 d
  have : L₂.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := (algebraicLineBundleCore_isHolomorphic Y M₂).1 d
  have : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) M₁.obj := M₁.property
  have : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) M₂.obj := M₂.property
  let t1 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M₁.obj
  let t2 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M₂.obj
  let t1' : TauCeti.SheafOfModules.LocalTrivializations M₂.obj :=
    { I := t1.I
      X := t1.X
      coversTop := t1.coversTop
      iso := fun i => t1.iso i ≪≫ (SheafOfModules.overFunctor Y.left.ringCatSheaf (t1.X i)).mapIso α }
  have hcoord_core : ∀ (M : Y.left.Modules) (t : TauCeti.SheafOfModules.LocalTrivializations M)
      (i j : t.I) (z : ComplexPoint Y), z ∈ Point.overOpen (t.X i ⊓ t.X j) →
      (topologicalLineBundleOnPoints Y M t).coordChange i j z =
        Point.evaluate (t.X i ⊓ t.X j)
          (Scheme.Modules.trivializationCoordinate M (t.iso j)
            (TopologicalSpace.Opens.infLERight (t.X i) (t.X j))
            (M.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X i) (t.X j)).op
              (Scheme.Modules.trivializationGenerator M (t.iso i)))) z •
          ContinuousLinearMap.id ℂ ℂ := by
    intro M t i j z _
    classical
    dsimp only [topologicalLineBundleOnPoints]
    congr 2
    have hg := (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M
      (t.iso i) (t.iso j) (TopologicalSpace.Opens.infLELeft (t.X i) (t.X j))
      (TopologicalSpace.Opens.infLERight (t.X i) (t.X j))).exists.choose_spec
    have happly := congrArg
      (Scheme.Modules.trivializationCoordinate M (t.iso j)
        (TopologicalSpace.Opens.infLERight (t.X i) (t.X j))) hg
    rw [LinearEquiv.map_smul,
      Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul, mul_one] at happly
    exact happly.symm
  have hcoord_eq : ∀ (i j : t1.I),
      Scheme.Modules.trivializationCoordinate M₂.obj (t1'.iso j)
          (TopologicalSpace.Opens.infLERight (t1.X i) (t1.X j))
          (M₂.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
            (Scheme.Modules.trivializationGenerator M₂.obj (t1'.iso i))) =
        Scheme.Modules.trivializationCoordinate M₁.obj (t1.iso j)
          (TopologicalSpace.Opens.infLERight (t1.X i) (t1.X j))
          (M₁.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
            (Scheme.Modules.trivializationGenerator M₁.obj (t1.iso i))) := by
    intro i j
    have hgen : Scheme.Modules.trivializationGenerator M₂.obj (t1'.iso i) =
        (α.hom.val.app (Opposite.op (t1.X i))).hom
          (Scheme.Modules.trivializationGenerator M₁.obj (t1.iso i)) := rfl
    have hcoord_app : ∀ (W : Y.left.Opens) (hw : W ⟶ t1.X j) (s : Γ(M₂.obj, W)),
        Scheme.Modules.trivializationCoordinate M₂.obj (t1'.iso j) hw s =
          Scheme.Modules.trivializationCoordinate M₁.obj (t1.iso j) hw
            ((α.inv.val.app (Opposite.op W)).hom s) := fun _ _ _ => rfl
    rw [hgen, hcoord_app]
    congr 1
    have hnat := α.hom.val.naturality (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
    have hnat_apply := congrArg
      (fun f => f.hom (Scheme.Modules.trivializationGenerator M₁.obj (t1.iso i))) hnat
    have hcomm : M₂.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
        ((α.hom.val.app (Opposite.op (t1.X i))).hom
          (Scheme.Modules.trivializationGenerator M₁.obj (t1.iso i))) =
        (α.hom.val.app (Opposite.op (t1.X i ⊓ t1.X j))).hom
          (M₁.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
            (Scheme.Modules.trivializationGenerator M₁.obj (t1.iso i))) :=
      hnat_apply.symm
    rw [hcomm]
    have hinv_app : α.hom.val.app (Opposite.op (t1.X i ⊓ t1.X j)) ≫
        α.inv.val.app (Opposite.op (t1.X i ⊓ t1.X j)) = 𝟙 _ := by
      have h := congrArg (fun f : M₁.obj ⟶ M₁.obj => f.val.app (Opposite.op (t1.X i ⊓ t1.X j))) α.hom_inv_id
      exact h
    have hinv := congrArg (fun f => f.hom
      (M₁.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t1.X i) (t1.X j)).op
        (Scheme.Modules.trivializationGenerator M₁.obj (t1.iso i)))) hinv_app
    exact hinv
  have hmap_id : ∀ z : ComplexPoint Y, Point.map (𝟙 Y) z = z := fun _ => by simp
  obtain ⟨φ, hφ, _⟩ := generalAnalyticLineBundle_trivialization_independence
    Y Y (𝟙 Y) d M₂.obj t1' t2 L₁ L₂
    (fun i => by
      ext z
      simp only [L₁, generalAnalyticLineBundle_eq]
      change z ∈ Point.overOpen (t1.X i) ↔ Point.map (𝟙 Y) z ∈ Point.overOpen (t1.X i)
      rw [hmap_id])
    (fun j => by
      ext z
      simp only [L₂, generalAnalyticLineBundle_eq]
      change z ∈ Point.overOpen (t2.X j) ↔ Point.map (𝟙 Y) z ∈ Point.overOpen (t2.X j)
      rw [hmap_id])
    (fun i j z hz => by
      dsimp only
      rw [hmap_id] at hz ⊢
      rw [hcoord_eq i j]
      simp only [L₁, generalAnalyticLineBundle_eq]
      exact hcoord_core M₁.obj t1 i j z hz)
    (fun i j z hz => by
      dsimp only
      rw [hmap_id] at hz ⊢
      simp only [L₂, generalAnalyticLineBundle_eq]
      exact hcoord_core M₂.obj t2 i j z hz)
  have hproj : ∀ p : Bundle.TotalSpace ℂ L₁.Fiber, (φ p).proj = p.proj := by
    intro p
    let i := L₁.indexAt p.proj
    let j := L₂.indexAt p.proj
    have hi : p.proj ∈ Point.overOpen (t1'.X i) := by
      have h := L₁.mem_baseSet_at p.proj; simp only [i, L₁, generalAnalyticLineBundle_eq] at h ⊢; exact h
    have hj : p.proj ∈ Point.overOpen (t2.X j) := by
      have h := L₂.mem_baseSet_at p.proj; simp only [j, L₂, generalAnalyticLineBundle_eq] at h ⊢; exact h
    have hloc := hφ i j p (by rw [hmap_id]; exact ⟨hi, hj⟩)
    simpa using congrArg Prod.fst hloc
  let ψ (x : ComplexPoint Y) (v : L₁.Fiber x) : L₂.Fiber x :=
    cast (congrArg L₂.Fiber (hproj ⟨x, v⟩)) (φ ⟨x, v⟩).2
  have hφ_eq : ∀ (x : ComplexPoint Y) (v : L₁.Fiber x),
      (⟨x, ψ x v⟩ : Bundle.TotalSpace ℂ L₂.Fiber) = φ ⟨x, v⟩ := by
    intro x v
    refine Bundle.TotalSpace.ext (hproj ⟨x, v⟩).symm ?_
    dsimp only [ψ]
    exact cast_heq _ _
  have hψ_smul : ∀ (x : ComplexPoint Y) (a : ℂ) (v : L₁.Fiber x), ψ x (a • v) = a • ψ x v := by
    intro x a v
    let i := L₁.indexAt x
    let j := L₂.indexAt x
    have hi_base : x ∈ L₁.baseSet i := L₁.mem_baseSet_at x
    have hj_base : x ∈ L₂.baseSet j := L₂.mem_baseSet_at x
    have hi : x ∈ Point.overOpen (t1'.X i) := by
      have h := hi_base; simp only [i, L₁, generalAnalyticLineBundle_eq] at h ⊢; exact h
    have hj : x ∈ Point.overOpen (t2.X j) := by
      have h := hj_base; simp only [j, L₂, generalAnalyticLineBundle_eq] at h ⊢; exact h
    have hp : Point.map (𝟙 Y) x ∈ Point.overOpen (t1'.X i ⊓ t2.X j) := by
      rw [hmap_id]; exact ⟨hi, hj⟩
    have h1 := congrArg Prod.snd (hφ i j ⟨x, a • v⟩ hp)
    have h2 := congrArg Prod.snd (hφ i j ⟨x, v⟩ hp)
    have htriv1 : (L₂.localTriv j ⟨x, ψ x (a • v)⟩).2 = (L₂.localTriv j ⟨x, a • ψ x v⟩).2 := by
      rw [hφ_eq x (a • v), h1]
      have hlin1 : (L₁.localTriv i ⟨x, a • v⟩).2 = a * (L₁.localTriv i ⟨x, v⟩).2 := by
        simpa [smul_eq_mul] using ((L₁.localTriv i).linear ℂ hi_base).map_smul a v
      have hlin2 : (L₂.localTriv j ⟨x, a • ψ x v⟩).2 = a * (L₂.localTriv j ⟨x, ψ x v⟩).2 := by
        simpa [smul_eq_mul] using ((L₂.localTriv j).linear ℂ hj_base).map_smul a (ψ x v)
      rw [hlin1, hlin2, hφ_eq x v, h2]
      ring
    have hsrc1 : (⟨x, ψ x (a • v)⟩ : Bundle.TotalSpace ℂ L₂.Fiber) ∈ (L₂.localTriv j).source :=
      (L₂.mem_localTriv_source j _).mpr hj_base
    have hsrc2 : (⟨x, a • ψ x v⟩ : Bundle.TotalSpace ℂ L₂.Fiber) ∈ (L₂.localTriv j).source :=
      (L₂.mem_localTriv_source j _).mpr hj_base
    have hpair : L₂.localTriv j ⟨x, ψ x (a • v)⟩ = L₂.localTriv j ⟨x, a • ψ x v⟩ :=
      Prod.ext rfl htriv1
    have htot : (⟨x, ψ x (a • v)⟩ : Bundle.TotalSpace ℂ L₂.Fiber) = ⟨x, a • ψ x v⟩ := by
      calc (⟨x, ψ x (a • v)⟩ : Bundle.TotalSpace ℂ L₂.Fiber)
          = (L₂.localTriv j).toOpenPartialHomeomorph.symm (L₂.localTriv j ⟨x, ψ x (a • v)⟩) :=
            ((L₂.localTriv j).toOpenPartialHomeomorph.left_inv hsrc1).symm
        _ = (L₂.localTriv j).toOpenPartialHomeomorph.symm (L₂.localTriv j ⟨x, a • ψ x v⟩) := by
            rw [hpair]
        _ = ⟨x, a • ψ x v⟩ := (L₂.localTriv j).toOpenPartialHomeomorph.left_inv hsrc2
    exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp htot).2
  have hψ_ne : ∀ (x : ComplexPoint Y) (v : L₁.Fiber x), v ≠ 0 → ψ x v ≠ 0 := by
    intro x v hv h0
    have hzero : ψ x 0 = 0 := by simpa using hψ_smul x 0 0
    have heq : φ ⟨x, v⟩ = φ ⟨x, 0⟩ := by rw [← hφ_eq x v, ← hφ_eq x 0, h0, hzero]
    exact hv (eq_of_heq (Bundle.TotalSpace.ext_iff.mp (φ.injective heq)).2)
  let pushFrame (U : TopologicalSpace.Opens (ComplexPoint Y)) (s : LocalFrame d (ComplexPoint Y) L₁.Fiber U) :
      LocalFrame d (ComplexPoint Y) L₂.Fiber U :=
    LocalFrame.mk (fun x => ψ x.1 (s.toSection x)) (
      LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) (E := L₂.Fiber) (fun x : U => ψ x.1 (s.toSection x))
        (fun x => hψ_ne x.1 (s.toSection x) (s.ne_zero x)) (by
        have hfun : (fun x : U => (⟨x.1, ψ x.1 (s.toSection x)⟩ : Bundle.TotalSpace ℂ L₂.Fiber)) =
            fun x : U => φ ⟨x.1, s.toSection x⟩ := funext fun x => hφ_eq x.1 (s.toSection x)
        rw [hfun]
        exact φ.contMDiff.comp s.contMDiff))
  let F2 : FrameExtension d (ComplexPoint Y) L₂.Fiber :=
    Classical.choice (frameExtension_class_well_defined d (ComplexPoint Y) L₂.Fiber).1
  let F1 : FrameExtension d (ComplexPoint Y) L₁.Fiber :=
    { extension := F2.extension
      frameSection := fun U s => F2.frameSection U (pushFrame U s)
      degree_one := fun U s => F2.degree_one U (pushFrame U s)
      restrict_frame := fun U V hUV s t hst =>
        F2.restrict_frame U V hUV (pushFrame U s) (pushFrame V t) (fun x => congrArg (ψ x.1) (hst x))
      scale_frame := fun U s t u hstu =>
        F2.scale_frame U (pushFrame U s) (pushFrame U t) u (fun x => by
          dsimp only [pushFrame]
          rw [hstu x, hψ_smul])
      manifold := inferInstance
      vectorBundle := inferInstance
      holomorphicVectorBundle := inferInstance }
  exact (lineBundleClass_eq_extClass d (ComplexPoint Y) L₁.Fiber F1).trans
    (lineBundleClass_eq_extClass d (ComplexPoint Y) L₂.Fiber F2).symm

/-- Public wrapper exposing the analytic line-bundle class invariance used by other files. -/
theorem analyticLineBundleClass_eq_of_invertibleSheaf_iso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (M₁ M₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (α : M₁.obj ≅ M₂.obj) :
    letI : (generalAnalyticLineBundle Y M₁).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y M₁).1 d
    letI : (generalAnalyticLineBundle Y M₂).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y M₂).1 d
    lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y M₁).Fiber =
      lineBundleClass d (ComplexPoint Y) (generalAnalyticLineBundle Y M₂).Fiber := by
  exact lineBundleClass_eq_of_invertibleSheaf_iso Y d M₁ M₂ α

/-- Let `P = Proj ℂ[x₀, …, x₅]` with its total-degree grading, with complex points identified
with `ℙ⁵(ℂ)` by the comparison isomorphism over `Spec ℂ`. Let `h ∈ H²(ℙ⁵(ℂ), ℚ)` be the
exponential-sequence first Chern class of the holomorphic analytic line bundle of the Serre
twisting sheaf `O_P(1)`, passed to singular cohomology and then to rational coefficients. For the
Alexander-Whitney cup product and the Kronecker pairing with the complex-oriented fundamental
class, `∫_{ℙ⁵} h ∪ h ∪ h ∪ h ∪ h = 1` and `∫_{ℙ⁵} (3h) ∪ h ∪ h ∪ h ∪ h = 3`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree"]
theorem projective_space_degree :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    let e : Proj A ≅ P5.left := Classical.choose cubicAmbientProjectiveSpaceComparison
    let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F1 :=
      projectiveSpaceTwistInvertible 1
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      ⟨(Scheme.Modules.pullback e.inv).obj F1, inferInstance⟩
    let L := generalAnalyticLineBundle P5 O1
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    let X : Type := ComplexPoint P5
    let T : TopCat := TopCat.of X
    letI : SecondCountableTopology X :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) X
    letI : L.IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
    let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let res : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
      ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let coeff : Z ⟶ res.obj R :=
      ModuleCat.ofHom
        ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
          ULift.moduleEquiv.toLinearMap)
    let H (k : ℕ) := T.singularCohomology R ℚ R k
    let h : H 2 :=
      (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom
          (sheafSingularComparisonWithChernClass 5 X L.Fiber).2)
    let pToCP : TopCat.of (Projectivization ℂ (Fin 6 → ℂ)) ⟶ T :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := 5)⟩
    let fundInt : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).obj T :=
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).obj Z).map pToCP).hom
        (projectiveChartFundamentalClass 5)
    let fundRat : ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * 5)).obj R).obj T :=
      ((Functor.singularHomologyFunctorObjCompIso res R (2 * 5)).inv.app T).hom
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 5)).map coeff).app T |>.hom fundInt)
    let cup (p : ℕ) (a : H p) (b : H 2) : H (p + 2) :=
      T.singularCup ℚ (λ_ R).inv (λ_ R).hom p 2 (p + 2) rfl a b
    let integral (c : H (2 * 5)) : ℚ := (T.singularKronecker (R := R) (M := R) ℚ (2 * 5) c).hom fundRat
    integral (cup 8 (cup 6 (cup 4 (cup 2 h h) h) h) h) = 1 ∧
      integral (cup 8 (cup 6 (cup 4 (cup 2 ((3 : ℚ) • h) h) h) h) h) = 3 := by
  intro A P5 e F1 O1 L X T R Z res coeff H h pToCP fundInt fundRat cup integral
  have hFirst : integral (cup 8 (cup 6 (cup 4 (cup 2 h h) h) h) h) = 1 := by
    let A_Z (d : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift ℤ)
    let Y (d : ℕ) : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
    have (d : ℕ) : SmoothOfRelativeDimension d (Y d).hom :=
      projective_space_smooth_relative_dimension d
    let P (d : ℕ) : Type := ComplexPoint (Y d)
    let Td (d : ℕ) : TopCat := TopCat.of (P d)
    have (d : ℕ) : SecondCountableTopology (P d) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (P d)
    let projMap (d : ℕ) : (Y d).left ⟶ Proj (A_Z d) :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (A_Z d)))
    have (d : ℕ) : TauCeti.SheafOfModules.IsInvertible (R := (Proj (A_Z d)).ringCatSheaf)
        (Proj.twistingSheaf (A_Z d) 1) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : Fin (d + 1) => MvPolynomial.X i)
        (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X (R := ULift ℤ) i))
        (ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top d) 1
    let N (d : ℕ) : TauCeti.AlgebraicGeometry.InvertibleSheaf (Y d).left :=
      ⟨(Scheme.Modules.pullback (projMap d)).obj (Proj.twistingSheaf (A_Z d) 1),
        TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
          (projMap d) (Proj.twistingSheaf (A_Z d) 1)⟩
    let LN (d : ℕ) := generalAnalyticLineBundle (Y d) (N d)
    have (d : ℕ) : (LN d).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic (Y d) (N d)).1 d
    let Hd (d k : ℕ) := (Td d).singularCohomology R ℚ R k
    let hN (d : ℕ) : Hd d 2 :=
      (integralCoefficientMap (Td d) 2).hom
        ((cochainModelComparison ℤ (Td d) 2).hom
          (sheafSingularComparisonWithChernClass d (P d) (LN d).Fiber).2)
    let pToCPd (d : ℕ) : TopCat.of (Projectivization ℂ (Fin (d + 1) → ℂ)) ⟶ Td d :=
      TopCat.ofHom
        ⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := d),
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint (n := d)⟩
    let fundIntd (d : ℕ) :
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).obj Z).obj (Td d) :=
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).obj Z).map (pToCPd d)).hom
        (projectiveChartFundamentalClass d)
    let fundRatd (d : ℕ) :
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * d)).obj R).obj (Td d) :=
      ((Functor.singularHomologyFunctorObjCompIso res R (2 * d)).inv.app (Td d)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).map coeff).app (Td d)).hom
          (fundIntd d))
    let intd (d : ℕ) (c : Hd d (2 * d)) : ℚ :=
      ((Td d).singularKronecker (R := R) (M := R) ℚ (2 * d) c).hom (fundRatd d)
    have hEq : h = hN 5 := by
      have : SmoothOfRelativeDimension 5 P5.hom := projective_space_smooth_relative_dimension 5
      have : SecondCountableTopology X :=
        ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) X
      have : L.IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
        (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
      obtain ⟨α⟩ := projective_space_o1_sheaf_iso
      have hLBC : lineBundleClass 5 X L.Fiber = lineBundleClass 5 X (LN 5).Fiber :=
        lineBundleClass_eq_of_invertibleSheaf_iso P5 5 O1 (N 5) α
      dsimp only [h, hN, sheafSingularComparisonWithChernClass, integralFirstChernClass,
        exponentialChernClass]
      rw [hLBC]
    have hPow5 : cup 8 (cup 6 (cup 4 (cup 2 (hN 5) (hN 5)) (hN 5)) (hN 5)) (hN 5) =
        (singularCohomologyCupPower (Td 5) (hN 5)).1 5 := by
      have h1 : (singularCohomologyCupPower (Td 5) (hN 5)).1 1 = hN 5 := by
        rw [(singularCohomologyCupPower (Td 5) (hN 5)).2.2.1 0,
          (singularCohomologyCupPower (Td 5) (hN 5)).2.1]
        exact TopCat.singularCup_constSingularCocycle_left (Td 5) ℚ
          (e := 𝟙 R) (η := 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) rfl
          (by change (𝟙 (𝟙_ _) ▷ R) ≫ (λ_ R).hom = (λ_ R).hom; simp)
          (Nat.zero_add 2) (hN 5)
      rw [(singularCohomologyCupPower (Td 5) (hN 5)).2.2.1 4,
        (singularCohomologyCupPower (Td 5) (hN 5)).2.2.1 3,
        (singularCohomologyCupPower (Td 5) (hN 5)).2.2.1 2,
        (singularCohomologyCupPower (Td 5) (hN 5)).2.2.1 1, h1]
    have hStep (n : ℕ) :
        intd (n + 1) ((singularCohomologyCupPower (Td (n + 1)) (hN (n + 1))).1 (n + 1)) =
        intd n ((singularCohomologyCupPower (Td n) (hN n)).1 n) := by
      have hpow := (singularCohomologyCupPower (Td (n + 1)) (hN (n + 1))).2.2.1 n
      have hcomm :
          (Td (n + 1)).singularCup ℚ (λ_ R).inv (λ_ R).hom (2 * n) 2 (2 * (n + 1)) (by omega)
              ((singularCohomologyCupPower (Td (n + 1)) (hN (n + 1))).1 n) (hN (n + 1)) =
          (Td (n + 1)).singularCup ℚ (λ_ R).inv (λ_ R).hom 2 (2 * n) (2 * (n + 1)) (by omega)
              (hN (n + 1)) ((singularCohomologyCupPower (Td (n + 1)) (hN (n + 1))).1 n) := by
        have hμ : (β_ R R).hom ≫ (λ_ R).hom = (λ_ R).hom := by
          change (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ (λ_ _).hom = (λ_ _).hom
          rw [braiding_tensorUnit_left, unitors_equal]
          simp
        have hc := TopCat.singularCup_gradedComm_tensorUnit (Td (n + 1)) ℚ hμ
          (p := 2) (q := 2 * n) (n := 2 * (n + 1)) (by omega)
          (hN (n + 1)) ((singularCohomologyCupPower (Td (n + 1)) (hN (n + 1))).1 n)
        have hsign : (-1 : ℤ) ^ (2 * (2 * n)) = 1 := by
          rw [pow_mul]
          norm_num
        rw [hsign, one_zsmul] at hc
        exact hc
      rw [hpow, hcomm]
      have hint := (projectiveHyperplaneIntegral n).1
        ((singularCohomologyCupPower (Td (n + 1)) (hN (n + 1))).1 n)
      have hrest := (projectiveHyperplaneRestriction n).2.2.2.2 n
      exact hint.trans (congrArg (intd n) hrest)
    have hBase : intd 0 ((singularCohomologyCupPower (Td 0) (hN 0)).1 0) = 1 := by
      dsimp only [intd]
      rw [(singularCohomologyCupPower (Td 0) (hN 0)).2.1]
      simpa only [fundRatd, fundIntd, projectiveChartFundamentalClass_def, pow_zero,
        one_smul] using projective_zero_unit_integral
    have hInd (n : ℕ) : intd n ((singularCohomologyCupPower (Td n) (hN n)).1 n) = 1 := by
      induction n with
      | zero => exact hBase
      | succ n ih => exact (hStep n).trans ih
    rw [hEq]
    change intd 5 (cup 8 (cup 6 (cup 4 (cup 2 (hN 5) (hN 5)) (hN 5)) (hN 5)) (hN 5)) = 1
    rw [hPow5]
    exact hInd 5
  refine ⟨hFirst, ?_⟩
  have hLin : integral (cup 8 (cup 6 (cup 4 (cup 2 ((3 : ℚ) • h) h) h) h) h) =
      (3 : ℚ) * integral (cup 8 (cup 6 (cup 4 (cup 2 h h) h) h) h) := by
    simp only [cup, integral, map_smul, LinearMap.smul_apply, ModuleCat.hom_smul, smul_eq_mul]
  rw [hLin, hFirst, mul_one]

end HodgeAtoms

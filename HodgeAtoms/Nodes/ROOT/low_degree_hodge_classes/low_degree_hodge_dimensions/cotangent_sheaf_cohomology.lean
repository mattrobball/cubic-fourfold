module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.Ring.FilteredColimitsLocal
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.GCDMonoid.PUnit
import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Comma.Final
import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.Range
import Mathlib.Data.Nat.Upto
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Grade
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.List
import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Closeds
import Std.Sat.CNF.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.Topology.Sheaves.Cohomology.Instances

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

section CohomologyOfSequences

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

/-- Cohomology of the last term of a conormal-type sequence, computed from an Euler-type sequence
whose middle term is a finite direct sum of copies of an acyclic sheaf. -/
theorem cohomology_of_euler_and_conormal {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {J : Type} [Finite J] {B B' M O L Ω : X.Modules}
    {ρ : B ⟶ ∐ fun _ : J => M} {ε : (∐ fun _ : J => M) ⟶ O} (hρε : ρ ≫ ε = 0)
    (hE : (ShortComplex.mk ρ ε hρε).ShortExact) (eB : B ≅ B') {δ : L ⟶ B'} {π : B' ⟶ Ω}
    (hδπ : δ ≫ π = 0)
    (hC : (ShortComplex.mk δ π hδπ).ShortExact)
    (hM : ∀ q, Subsingleton (Cohomology M q))
    (hO0 : Nonempty (Cohomology O 0 ≃ₗ[k] k))
    (hO : ∀ q, 0 < q → Subsingleton (Cohomology O q))
    (hL4 : Nonempty (Cohomology L 4 ≃ₗ[k] k))
    (hL : ∀ q, q ≠ 4 → Subsingleton (Cohomology L q)) :
    (Nonempty (Cohomology Ω 1 ≃ₗ[k] k) ∧
      ∀ q, q ≠ 1 → q ≠ 3 → Subsingleton (Cohomology Ω q)) ∧
      Nonempty (Cohomology Ω 3 ≃ₗ[k] k) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  have : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteCoproducts
  have hS : ∀ q, Subsingleton (Cohomology (∐ fun _ : J => M) q) := by
    intro q
    have := hM q
    have : Subsingleton (Cohomology (⨁ fun _ : J => M) q) :=
      (Scheme.Modules.cohomologyBiproductLinearEquiv k (fun _ : J => M) q).toEquiv.subsingleton
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      (biproduct.isoCoproduct fun _ : J => M) q).symm.toEquiv.subsingleton
  have : Mono ρ := hE.mono_f
  have hB0 : Subsingleton (Cohomology B 0) := by
    have := hS 0
    exact (cohomologyMap_injective ρ).subsingleton
  have hB : ∀ q, q ≠ 1 → Subsingleton (Cohomology B q) := by
    intro q hq
    rcases q with _ | _ | q
    · exact hB0
    · exact absurd rfl hq
    · exact subsingleton_cohomology_X₁ hE (q + 1) (q + 2) rfl (hO (q + 1) (by omega)) (hS (q + 2))
  have hB' : ∀ q, q ≠ 1 → Subsingleton (Cohomology B' q) := by
    intro q hq
    have := hB q hq
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eB q).symm.toEquiv.subsingleton
  have hδE : Function.Bijective (cohomologyδBaseLinear k X hE 0 1 rfl) := by
    rw [coe_cohomologyδBaseLinear]
    exact cohomologyδ_bijective hE 0 1 rfl (hS 0) (hS 1)
  have hπ : Function.Bijective (Scheme.Modules.cohomologyMapBaseLinear k X π 1) := by
    rw [coe_cohomologyMapBaseLinear]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := (exact_cohomologyMap_cohomologyMap hC 1 x).1 hx
      have := hL 1 (by norm_num)
      rw [Subsingleton.elim y 0, map_zero]
    · exact cohomologyMap_surjective hC 1 2 rfl (hL 2 (by norm_num))
  have hδC : Function.Bijective (cohomologyδBaseLinear k X hC 3 4 rfl) := by
    rw [coe_cohomologyδBaseLinear]
    exact cohomologyδ_bijective hC 3 4 rfl (hB' 3 (by norm_num)) (hB' 4 (by norm_num))
  obtain ⟨eO⟩ := hO0
  obtain ⟨eL⟩ := hL4
  refine ⟨⟨⟨(((LinearEquiv.ofBijective _ hδE).trans
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k eB 1)).trans
      (LinearEquiv.ofBijective _ hπ)).symm.trans eO⟩, ?_⟩,
    ⟨(LinearEquiv.ofBijective _ hδC).trans eL⟩⟩
  intro q hq1 hq3
  exact subsingleton_cohomology_X₃ hC q (q + 1) rfl (hB' q hq1) (hL (q + 1) (by omega))

end CohomologyOfSequences

/-- The cotangent sheaf cohomology of a smooth cubic fourfold. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology"]
theorem cubicHypersurface_cotangent_sheaf_cohomology :
    ∀ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
      (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
      (hSmooth : Smooth
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom),
      let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
      letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
      let ΩX : X.left.Modules := X.left.relativeDifferentials ℂ
      (Nonempty
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology ΩX 1 ≃ₗ[ℂ] ℂ) ∧
        (∀ q : ℕ, q ≠ 1 → q ≠ 3 →
          Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology ΩX q))) ∧
        Nonempty
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology ΩX 3 ≃ₗ[ℂ] ℂ) := by
  intro F hF hhom hSmooth X ΩX
  letI : X.left.Over (Spec (.of ℂ)) := ⟨X.hom⟩
  obtain ⟨hO0, hOpos, hneg1, hL4, hL⟩ :=
    cubicHypersurface_lineBundle_cohomology F hF hhom hSmooth
  obtain ⟨⟨_, _, _, -, -, -, _, -, hρε, hEuler⟩, _, -, _, _, -, hδπ, hConormal⟩ :=
    euler_and_conormal_sequences F hF hhom hSmooth
  let i := cubicHypersurfaceInclusion F hF hhom
  let eO := (Scheme.Modules.pullback i).mapIso
      (Proj.unitIsoTwistingSheafZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).symm ≪≫
    Scheme.Modules.pullbackObjUnitIso i
  let P : Scheme := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
  have hring : (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom =
      algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0) :=
    RingHom.ext fun _ => Subtype.ext rfl
  have hq : CategoryTheory.CategoryStruct.comp
      (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
      (Spec.map (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)) =
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom := by
    rw [hring]
    change _ = Proj.toSpecCoeff _
    rw [Proj.toSpecCoeff_def]
  have hΩ := congrArg (fun p : Quiver.Hom P (Spec (CommRingCat.of ℂ)) =>
    letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨p⟩
    P.relativeDifferentials ℂ) hq
  let eB := (Scheme.Modules.pullback i).mapIso (CategoryTheory.eqToIso hΩ)
  exact cohomology_of_euler_and_conormal (k := ℂ) hρε hEuler eB hδπ hConormal hneg1
    (hO0.map fun e => (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ eO 0).symm.trans e)
    (fun q hq => by
      have := hOpos q hq
      exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ eO q).symm.toEquiv.subsingleton)
    hL4 hL

end HodgeAtoms

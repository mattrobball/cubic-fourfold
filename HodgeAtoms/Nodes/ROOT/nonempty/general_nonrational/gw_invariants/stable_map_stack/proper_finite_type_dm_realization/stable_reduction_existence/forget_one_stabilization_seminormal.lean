module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.stable_map_family_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map
import TauCeti.AlgebraicGeometry.ResidueField
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Vertex
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.StructureSheaf
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Proper
public import StacksFrontier.AlgebraicGeometry.SeminormalizationIsoIff.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.StableContraction.AcyclicContractionGenus
public import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.SpecialFibreIso.FibreCohomology
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CompletelyDecomposedCover
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Affine.ResidueField
public import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.StructureSheafSplitting
public import StacksFrontier.AlgebraicGeometry.Blowup.StructureSheafPushforward
public import StacksFrontier.AlgebraicGeometry.Curves.NodeAffineLocalizations
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.DimensionLayerStructureSheafClass
public import TauCeti.AlgebraicGeometry.Normalization.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionCoherentImage.Basic
public import StacksFrontier.AlgebraicGeometry.SchemeIsoStructureSheafCohomology
public import StacksFrontier.AlgebraicGeometry.Curves.NodeBranchResidues
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesStableOpenOfDualizing
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.FiberMaximalSpectrum
public import StacksFrontier.AlgebraicGeometry.Curves.NodalDichotomy
public import StacksFrontier.AlgebraicGeometry.Curves.NodalOverFieldCriterion
public import StacksFrontier.AlgebraicGeometry.Curves.NodeNormalizationExactSequence
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.TotalFractionRing
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Separable
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.SeminormalLift
public import StacksFrontier.AlgebraicGeometry.Seminormalization.Defs
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import StacksFrontier.AlgebraicGeometry.Seminormalization.LocalProperty
public import StacksFrontier.AlgebraicGeometry.Morphisms.WeakNormalization.Ring
public import StacksFrontier.AlgebraicGeometry.SeminormalizationIsoIff.Affine
public import StacksFrontier.AlgebraicGeometry.Morphisms.WeakNormalization.SeminormalCriterion
public import StacksFrontier.RingTheory.Module.LocallyFree.FiniteProjective
public import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.DualizingComplexGeometricStalk
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.SituationProjective
public import StacksFrontier.AlgebraicGeometry.SeminormalizationGluing.BaseChange
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.FibreDimensionOneCohomologyVanishing

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open Stacks Stacks.RingTheory.Seminormal

universe u

namespace HodgeAtoms.Stack

/-- A root in a localization at a prime spreads to a localization away from one element outside
that prime. -/
private theorem exists_root_away_of_root_atPrime
    {R : Type u} [CommRing R] {x y : R}
    (p : Ideal R) [p.IsPrime]
    (hroot : ∃ a : Localization.AtPrime p,
      algebraMap R (Localization.AtPrime p) x = a ^ 2 ∧
        algebraMap R (Localization.AtPrime p) y = a ^ 3) :
    ∃ f : R, f ∉ p ∧ ∃ b : Localization.Away f,
      algebraMap R (Localization.Away f) x = b ^ 2 ∧
        algebraMap R (Localization.Away f) y = b ^ 3 := by
  classical
  obtain ⟨a, hax, hay⟩ := hroot
  let S := Localization.AtPrime p
  obtain ⟨⟨n, s⟩, hs⟩ := IsLocalization.surj p.primeCompl a
  -- hs : a * algebraMap s.1 = algebraMap n
  have hsx : algebraMap R S x = a ^ 2 := hax
  have hsy : algebraMap R S y = a ^ 3 := hay
  have heq2 : algebraMap R S (x * s.1 ^ 2) = algebraMap R S (n ^ 2) := by
    calc
      algebraMap R S (x * s.1 ^ 2) =
          algebraMap R S x * (algebraMap R S s.1) ^ 2 := by
        rw [map_mul, map_pow]
      _ = a ^ 2 * (algebraMap R S s.1) ^ 2 := by rw [hsx]
      _ = (a * algebraMap R S s.1) ^ 2 := by ring
      _ = (algebraMap R S n) ^ 2 := by rw [hs]
      _ = algebraMap R S (n ^ 2) := by rw [map_pow]
  have heq3 : algebraMap R S (y * s.1 ^ 3) = algebraMap R S (n ^ 3) := by
    calc
      algebraMap R S (y * s.1 ^ 3) =
          algebraMap R S y * (algebraMap R S s.1) ^ 3 := by
        rw [map_mul, map_pow]
      _ = a ^ 3 * (algebraMap R S s.1) ^ 3 := by rw [hsy]
      _ = (a * algebraMap R S s.1) ^ 3 := by ring
      _ = (algebraMap R S n) ^ 3 := by rw [hs]
      _ = algebraMap R S (n ^ 3) := by rw [map_pow]
  obtain ⟨c₂, hc₂⟩ := IsLocalization.exists_of_eq (M := p.primeCompl) (S := S) heq2
  obtain ⟨c₃, hc₃⟩ := IsLocalization.exists_of_eq (M := p.primeCompl) (S := S) heq3
  let f : R := s.1 * (c₂.1 * c₃.1)
  have hp : p.IsPrime := inferInstance
  have hfp : f ∉ p := by
    intro hf
    rcases hp.mem_or_mem hf with hs0 | h23
    · exact s.2 hs0
    · rcases hp.mem_or_mem h23 with h2 | h3
      · exact c₂.2 h2
      · exact c₃.2 h3
  let Af := Localization.Away f
  letI : IsLocalization.Away f Af := inferInstance
  have hfunit : IsUnit (algebraMap R Af f) := IsLocalization.Away.algebraMap_isUnit (x := f) (S := Af)
  have hunit_of_dvd (u : R) (hdiv : u ∣ f) : IsUnit (algebraMap R Af u) := by
    rw [IsLocalization.Away.algebraMap_isUnit_iff (S := Af) f]
    exact ⟨1, by simpa using hdiv⟩
  have hsunit : IsUnit (algebraMap R Af s.1) :=
    hunit_of_dvd s.1 ⟨c₂.1 * c₃.1, rfl⟩
  have hc₂unit : IsUnit (algebraMap R Af c₂.1) :=
    hunit_of_dvd c₂.1 ⟨s.1 * c₃.1, by simp [f, mul_assoc, mul_comm, mul_left_comm]⟩
  have hc₃unit : IsUnit (algebraMap R Af c₃.1) :=
    hunit_of_dvd c₃.1 ⟨s.1 * c₂.1, by simp [f, mul_assoc, mul_comm, mul_left_comm]⟩
  let us : Afˣ := hsunit.unit
  let b : Af := algebraMap R Af n * ↑(us⁻¹)
  have hus : (us : Af) = algebraMap R Af s.1 := by
    simpa [us] using hsunit.unit_spec
  have hbs : b * algebraMap R Af s.1 = algebraMap R Af n := by
    dsimp [b]
    rw [← hus]
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hdiff2 : algebraMap R Af (x * s.1 ^ 2 - n ^ 2) = 0 := by
    have hmap : algebraMap R Af (c₂.1 * (x * s.1 ^ 2 - n ^ 2)) = 0 := by
      have h := congrArg (algebraMap R Af) (show c₂.1 * (x * s.1 ^ 2 - n ^ 2) = 0 by linear_combination hc₂)
      simpa using h
    rw [map_mul] at hmap
    exact (IsUnit.mul_right_eq_zero hc₂unit).mp hmap
  have hdiff3 : algebraMap R Af (y * s.1 ^ 3 - n ^ 3) = 0 := by
    have hmap : algebraMap R Af (c₃.1 * (y * s.1 ^ 3 - n ^ 3)) = 0 := by
      have h := congrArg (algebraMap R Af) (show c₃.1 * (y * s.1 ^ 3 - n ^ 3) = 0 by linear_combination hc₃)
      simpa using h
    rw [map_mul] at hmap
    exact (IsUnit.mul_right_eq_zero hc₃unit).mp hmap
  have hxprod : algebraMap R Af x * (algebraMap R Af s.1) ^ 2 =
      (algebraMap R Af n) ^ 2 := by
    have h := hdiff2
    simp only [map_sub, map_mul, map_pow, map_zero, sub_eq_zero] at h
    exact h
  have hyprod : algebraMap R Af y * (algebraMap R Af s.1) ^ 3 =
      (algebraMap R Af n) ^ 3 := by
    have h := hdiff3
    simp only [map_sub, map_mul, map_pow, map_zero, sub_eq_zero] at h
    exact h
  refine ⟨f, hfp, b, ?_, ?_⟩
  · have hbprod : b ^ 2 * (algebraMap R Af s.1) ^ 2 = (algebraMap R Af n) ^ 2 := by
      have h := congrArg (fun z => z ^ 2) hbs
      simpa [mul_pow] using h
    have hsub : (b ^ 2 - algebraMap R Af x) * (algebraMap R Af s.1) ^ 2 = 0 := by
      linear_combination hbprod - hxprod
    have hzero := (IsUnit.mul_left_eq_zero (hsunit.pow 2)).mp hsub
    exact (sub_eq_zero.mp hzero).symm
  · have hbprod : b ^ 3 * (algebraMap R Af s.1) ^ 3 = (algebraMap R Af n) ^ 3 := by
      have h := congrArg (fun z => z ^ 3) hbs
      simpa [mul_pow] using h
    have hsub : (b ^ 3 - algebraMap R Af y) * (algebraMap R Af s.1) ^ 3 = 0 := by
      linear_combination hbprod - hyprod
    have hzero := (IsUnit.mul_left_eq_zero (hsunit.pow 3)).mp hsub
    exact (sub_eq_zero.mp hzero).symm

/-- A reduced ring all of whose localizations at primes are seminormal is seminormal. -/
theorem isSeminormalRing_of_localizationAtPrime
    {R : Type u} [CommRing R] [IsReduced R]
    (h : ∀ (p : Ideal R) [p.IsPrime], Stacks.IsSeminormalRing (Localization.AtPrime p)) :
    Stacks.IsSeminormalRing R := by
  classical
  rw [Stacks.RingTheory.Seminormal.isSeminormalRing_iff_exists]
  intro x y hxy
  let P : R → Prop := fun g => ∃ b : Localization.Away g,
    algebraMap R (Localization.Away g) x = b ^ 2 ∧
      algebraMap R (Localization.Away g) y = b ^ 3
  have hP : ∀ m : Ideal R, m.IsMaximal → ∃ g ∉ m, P g := by
    intro m hm
    haveI : m.IsPrime := hm.isPrime
    have hroot : ∃ a : Localization.AtPrime m,
        algebraMap R (Localization.AtPrime m) x = a ^ 2 ∧
          algebraMap R (Localization.AtPrime m) y = a ^ 3 := by
      have hsem := h m
      rw [Stacks.RingTheory.Seminormal.isSeminormalRing_iff_exists] at hsem
      obtain ⟨a, ha2, ha3⟩ := hsem (algebraMap R (Localization.AtPrime m) x)
        (algebraMap R (Localization.AtPrime m) y) (by
          simpa only [map_pow] using congrArg (algebraMap R (Localization.AtPrime m)) hxy)
      exact ⟨a, ha2, ha3⟩
    exact exists_root_away_of_root_atPrime m hroot
  obtain ⟨s, hspan, hsP⟩ :=
    Stacks.LocallyFree.FiniteProjective.exists_span_eq_top_of_forall_maximal P hP
  let b : (g : s) → Localization.Away g.val := fun g => (hsP g.val g.property).choose
  have hb : ∀ g : s, algebraMap R (Localization.Away g.val) x = (b g) ^ 2 ∧
      algebraMap R (Localization.Away g.val) y = (b g) ^ 3 :=
    fun g => (hsP g.val g.property).choose_spec
  have hcompat : ∀ a b' : s,
      IsLocalization.Away.awayToAwayRight (P := Localization.Away (a.val * b'.val))
          a.val b'.val (b a) =
        IsLocalization.Away.awayToAwayLeft b'.val a.val (b b') := by
    intro a b'
    let T := Localization.Away (a.val * b'.val)
    haveI : IsReduced T :=
      isReduced_localizationPreserves (Submonoid.powers (a.val * b'.val)) T inferInstance
    apply Stacks.RingTheory.Seminormal.eq_of_sq_eq_of_cube_eq
    · rw [← map_pow, ← map_pow, ← (hb a).1, ← (hb b').1,
        IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]
    · rw [← map_pow, ← map_pow, ← (hb a).2, ← (hb b').2,
        IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]
  obtain ⟨z, hz, _⟩ :=
    Localization.existsUnique_algebraMap_eq_of_span_eq_top s hspan b hcompat
  have hx : x = z ^ 2 := by
    apply Localization.algebraMap_injective_of_span_eq_top s hspan
    funext g
    change algebraMap R (Localization.Away g.val) x =
      algebraMap R (Localization.Away g.val) (z ^ 2)
    rw [map_pow, hz g, (hb g).1]
  have hy : y = z ^ 3 := by
    apply Localization.algebraMap_injective_of_span_eq_top s hspan
    funext g
    change algebraMap R (Localization.Away g.val) y =
      algebraMap R (Localization.Away g.val) (z ^ 3)
    rw [map_pow, hz g, (hb g).2]
  exact ⟨z, hx, hy⟩

/-- A nodal local algebra over an algebraically closed field carrying the two branch residues is
seminormal. -/
theorem isSeminormalRing_of_isNodalAlgebra_branchResidues
    {k : Type u} [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A]
    (hA : Stacks.Curves.IsNodalAlgebra k A)
    (ε₁ ε₂ : ↥(integralClosure A (FractionRing A)) →ₐ[k] k)
    (hres : ∀ a : A, ε₁ (algebraMap A ↥(integralClosure A (FractionRing A)) a) =
      ε₂ (algebraMap A ↥(integralClosure A (FractionRing A)) a))
    (hne : ε₁ ≠ ε₂) :
    Stacks.IsSeminormalRing A := by
  classical
  haveI : IsReduced A := hA.2.1
  have hmin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  letI : (p : minimalPrimes A) → Algebra A
      (integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A)))) :=
    fun p => ((algebraMap (A ⧸ (p : Ideal A))
      (integralClosure (A ⧸ (p : Ideal A))
        (FractionRing (A ⧸ (p : Ideal A))))).comp
      (Ideal.Quotient.mk (p : Ideal A))).toAlgebra
  have hprod : Stacks.IsSeminormalRing
      (∀ p : minimalPrimes A,
        integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A)))) := by
    rw [Stacks.isSeminormalRing_iff]
    intro x y hxy
    have hx : ∀ p : minimalPrimes A, (x p) ^ 3 = (y p) ^ 2 := fun p =>
      congrArg (fun z => z p) hxy
    have hroot : ∀ p : minimalPrimes A,
        ∃ a : integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A))),
          x p = a ^ 2 ∧ y p = a ^ 3 := by
      intro p
      letI : IsDomain (A ⧸ (p : Ideal A)) := Ideal.Quotient.isDomain _
      letI : IsDomain (integralClosure (A ⧸ (p : Ideal A))
          (FractionRing (A ⧸ (p : Ideal A)))) := by infer_instance
      have hint : IsIntegrallyClosed (integralClosure (A ⧸ (p : Ideal A))
          (FractionRing (A ⧸ (p : Ideal A)))) :=
        Stacks.isIntegrallyClosed_integralClosure_of_isDomain
          (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A)))
      have hsem := Stacks.isSeminormalRing_of_isIntegrallyClosed
        (integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A))))
      obtain ⟨a, ha, -⟩ := (Stacks.isSeminormalRing_iff _).1 hsem (x p) (y p) (hx p)
      exact ⟨a, ha⟩
    choose a ha using hroot
    refine ⟨a, ⟨funext fun p => (ha p).1, funext fun p => (ha p).2⟩, ?_⟩
    intro b hb
    funext p
    haveI : IsReduced (integralClosure (A ⧸ (p : Ideal A))
        (FractionRing (A ⧸ (p : Ideal A)))) := by infer_instance
    have hb2p : (b p) ^ 2 = (a p) ^ 2 := by
      have h := congrArg (fun z => z p) hb.1.symm
      simpa only [Pi.pow_apply] using h.trans (ha p).1
    have hb3p : (b p) ^ 3 = (a p) ^ 3 := by
      have h := congrArg (fun z => z p) hb.2.symm
      simpa only [Pi.pow_apply] using h.trans (ha p).2
    exact Stacks.RingTheory.Seminormal.eq_of_sq_eq_of_cube_eq hb2p hb3p
  have hA' : Stacks.IsSeminormalRing (integralClosure A (FractionRing A)) := by
    obtain ⟨e⟩ := Stacks.minimalPrimes.integralClosure_fractionRing_algEquiv_pi_quotient
      (A := A) hmin
    rw [Stacks.RingTheory.Seminormal.isSeminormalRing_iff_exists]
    intro x y hxy
    have hxy' : (e x) ^ 3 = (e y) ^ 2 := by
      have h := congrArg e hxy
      simpa only [map_pow] using h
    obtain ⟨c, hc2, hc3⟩ :=
      (Stacks.RingTheory.Seminormal.isSeminormalRing_iff_exists).1 hprod (e x) (e y) hxy'
    refine ⟨e.symm c, ?_, ?_⟩
    · apply e.injective
      rw [map_pow, e.apply_symm_apply, hc2]
    · apply e.injective
      rw [map_pow, e.apply_symm_apply, hc3]
  obtain ⟨hinj, _, hker⟩ :=
    Stacks.Curves.exact_integralClosure_of_isNodalAlgebra k A hA ε₁ ε₂ hres hne
  rw [Stacks.isSeminormalRing_iff]
  intro x y hxy
  have hmapxy : (algebraMap A ↥(integralClosure A (FractionRing A)) x) ^ 3 =
      (algebraMap A ↥(integralClosure A (FractionRing A)) y) ^ 2 := by
    simpa only [map_pow] using congrArg (algebraMap A ↥(integralClosure A (FractionRing A))) hxy
  obtain ⟨t, ht2, ht3⟩ :=
    (Stacks.RingTheory.Seminormal.isSeminormalRing_iff_exists).1 hA' _ _ hmapxy
  have hε2 : (ε₁ t) ^ 2 = (ε₂ t) ^ 2 := by
    have hx := hres x
    rw [ht2, map_pow, map_pow] at hx
    exact hx
  have hε3 : (ε₁ t) ^ 3 = (ε₂ t) ^ 3 := by
    have hy := hres y
    rw [ht3, map_pow, map_pow] at hy
    exact hy
  have hε : ε₁ t = ε₂ t :=
    Stacks.RingTheory.Seminormal.eq_of_sq_eq_of_cube_eq hε2 hε3
  have htmem : t ∈ Set.range (algebraMap A ↥(integralClosure A (FractionRing A))) :=
    (hker t).mp (sub_eq_zero.mpr hε)
  obtain ⟨a, ha⟩ := htmem
  have hxa : x = a ^ 2 := by
    apply hinj
    rw [map_pow, ha, ht2]
  have hya : y = a ^ 3 := by
    apply hinj
    rw [map_pow, ha, ht3]
  refine ⟨a, ⟨hxa, hya⟩, ?_⟩
  intro b hb
  exact Stacks.RingTheory.Seminormal.eq_of_sq_eq_of_cube_eq
    (hb.1.symm.trans hxa) (hb.2.symm.trans hya)

/-- A closed point of a nodal curve over an algebraically closed field has seminormal stalk. -/
theorem isSeminormalRing_stalk_of_prestableFamily_field
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    (pY : Y ⟶ Spec (.of K)) [TauCeti.AlgebraicGeometry.PrestableFamily pY] (y : Y) :
    Stacks.IsSeminormalRing (Y.presheaf.stalk y) := by
  letI : Y.Over (Spec (.of K)) := ⟨pY⟩
  haveI : IsReduced Y :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.isReduced
      (inferInstance : TauCeti.AlgebraicGeometry.PrestableFamily pY).atWorstNodalOfRelativeDimensionOne
  haveI : ConnectedSpace Y :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pY)
  have : UniversallyClosed (Y ↘ Spec (.of K)) := inferInstanceAs (UniversallyClosed pY)
  have hglob : Function.Bijective pY.appTop :=
    Scheme.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace Y K
  have hnd : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne pY :=
    (inferInstance : TauCeti.AlgebraicGeometry.PrestableFamily pY).atWorstNodalOfRelativeDimensionOne
  have hnodSt : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne (Y ↘ Spec (.of K)) :=
    (HodgeAtoms.Stack.atWorstNodal_spec_iff pY).mp hnd
  obtain ⟨hdim, hnod⟩ :=
    Stacks.AlgebraicGeometry.topologicalKrullDim_eq_one_and_hasAtWorstNodalSingularities_of_isAtWorstNodal
      K (Y ↘ Spec (.of K)) hnodSt hglob
  haveI : IsLocallyNoetherian Y :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isLocallyNoetherian_of_isProper_over_field K pY
  have hfam : TauCeti.AlgebraicGeometry.FamilyOfCurves pY := inferInstance
  haveI : LocallyOfFinitePresentation pY := hfam.toLocallyOfFinitePresentation
  haveI : LocallyOfFiniteType pY := inferInstance
  haveI : LocallyOfFiniteType (Y ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType pY)
  rcases @Stacks.Curves.isRegularLocalRing_stalk_or_isNode_of_hasAtWorstNodalSingularities
      K inferInstance inferInstance Y inferInstance inferInstance
      (inferInstanceAs (LocallyOfFiniteType pY)) hdim hnod y with hreg | hnode
  · haveI : IsDomain (Y.presheaf.stalk y) := Stacks.IsRegularLocalRing.isDomain (Y.presheaf.stalk y)
    haveI : IsIntegrallyClosed (Y.presheaf.stalk y) :=
      Stacks.isIntegrallyClosed_of_isRegularLocalRing (Y.presheaf.stalk y)
    exact Stacks.isSeminormalRing_of_isIntegrallyClosed (Y.presheaf.stalk y)
  · letI : Algebra K (Y.presheaf.stalk y) :=
      (AlgebraicGeometry.fieldToStalk (Y ↘ Spec (.of K)) y).hom.toAlgebra
    obtain ⟨hA, ε₁, ε₂, hres, hne⟩ :=
      Stacks.Curves.isNodalAlgebra_stalk_and_exists_branch_residues_of_isNode
        (X := Y) (k := K) hdim y hnode
    exact @isSeminormalRing_of_isNodalAlgebra_branchResidues
      K inferInstance inferInstance (Y.presheaf.stalk y)
      inferInstance inferInstance inferInstance
      ((AlgebraicGeometry.fieldToStalk (Y ↘ Spec (.of K)) y).hom.toAlgebra)
      hA ε₁ ε₂ hres hne

/-- The total space of a prestable family over an algebraically closed field is seminormal. -/
theorem isSeminormal_of_prestableFamily_field
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    (pY : Y ⟶ Spec (.of K)) [TauCeti.AlgebraicGeometry.PrestableFamily pY] :
    Stacks.AlgebraicGeometry.IsSeminormal Y := by
  letI : Y.Over (Spec (.of K)) := ⟨pY⟩
  have hred : AlgebraicGeometry.IsReduced Y :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.isReduced
      (inferInstance : TauCeti.AlgebraicGeometry.PrestableFamily pY).atWorstNodalOfRelativeDimensionOne
  rw [Stacks.AlgebraicGeometry.isSeminormal_iff_forall_affineOpens]
  intro U
  haveI : _root_.IsReduced Γ(Y, U.val) := inferInstance
  apply isSeminormalRing_of_localizationAtPrime
  intro p hp
  haveI : p.IsPrime := hp
  obtain ⟨x, -, ⟨e⟩⟩ :=
    Stacks.Curves.exists_mem_nonempty_ringEquiv_stalk_localization U.property p
  have hstalk : IsSeminormalRing (Y.presheaf.stalk x) :=
    isSeminormalRing_stalk_of_prestableFamily_field pY x
  exact Stacks.RingTheory.Seminormal.IsSeminormalRing.of_ringEquiv e hstalk


attribute [local instance] HasDerivedCategory.standard



/-- On a geometric fibre, the first higher direct image of the structure sheaf along a
forgotten-mark fibre contraction vanishes, assuming genus zero for the source family: the
fibres of the contraction have dimension at most one (they lie in the source curve) and
vanishing `H^1` (a point off the contracted point, where the contraction is an isomorphism,
and at the contracted point by the ideal sequence of the fibre as a closed subscheme of the
genus-zero source curve, using `H^1` of the source and dimension-one vanishing of `H^2`). -/
theorem isZero_firstDirectImage_pullback_of_isForgottenMarkFiberContraction
    {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (hF : GenusZero F.curve.toBase)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    IsZero (Stacks.AlgebraicGeometry.TopDegreeBaseChange.firstDirectImageStructureSheaf
      (Limits.pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp) :
        (F.pullback t).curve.total ⟶ (G.pullback t).curve.total)) := by
  set r : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total :=
    Limits.pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hrdef
  have hcomp : r ≫ (G.pullback t).curve.toBase = (F.pullback t).curve.toBase :=
    (Stacks.CategoryTheory.Limits.pullback.map_snd F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp)).trans (Category.comp_id _)
  haveI : IsProper r := by
    haveI : IsProper (r ≫ (G.pullback t).curve.toBase) := by
      rw [hcomp]; infer_instance
    exact IsProper.of_comp r (G.pullback t).curve.toBase
  haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (F.pullback t).curve.toBase := by
    have hnd := PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := (F.pullback t).curve.toBase)
    haveI : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (F.pullback t).curve.toBase := hnd.syntomic
    infer_instance
  have hdimX : topologicalKrullDim (F.pullback t).curve.total ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
      (F.pullback t).curve.toBase).mp inferInstance
  haveI : TopologicalSpace.NoetherianSpace (F.pullback t).curve.total := by
    haveI : AlgebraicGeometry.IsNoetherian (F.pullback t).curve.total := by
      change AlgebraicGeometry.IsNoetherian (pullback F.curve.toBase t : Scheme.{u})
      haveI : CompactSpace (pullback F.curve.toBase t : Scheme.{u}) :=
        QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd F.curve.toBase t)
      exact {}
    infer_instance
  have hfiberι_apply : ∀ (y : (G.pullback t).curve.total) (z : r.fiber y),
      r (r.fiberι y z) = y := fun y z => (r.fiberHomeo y z).property
  refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_firstDirectImageStructureSheaf_of_isProper
    r (fun y => ?_) (fun y => ?_)
  · exact (Topology.IsInducing.topologicalKrullDim_le
      (r.fiberι y).isEmbedding.isInducing).trans hdimX
  · obtain ⟨hcases, -, hthird⟩ := (isForgottenMarkFiberContraction_iff F G x ρ hρ).1 hfiber K t
    rcases hcases with hiso | hexc
    · haveI : IsIso r := hiso
      have hinj : Function.Injective r := by
        intro a b hab
        have hinv : ∀ w : (F.pullback t).curve.total,
            (CategoryTheory.inv r) (r w) = w := by
          intro w
          rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
          rfl
        exact (hinv a).symm.trans ((congrArg (⇑(CategoryTheory.inv r)) hab).trans (hinv b))
      have hsub : Subsingleton (r.fiber y) := ⟨fun z₁ z₂ => by
        apply (r.fiberι y).isEmbedding.injective
        apply hinj
        rw [hfiberι_apply, hfiberι_apply]⟩
      haveI := hsub
      have hdim0 : topologicalKrullDim (r.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
        haveI : DiscreteTopology (r.fiber y) := inferInstance
        exact_mod_cast topologicalKrullDim_zero_of_discreteTopology _
      exact Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_moduleGlobalSections_of_topologicalKrullDim_le
        (r.fiber y) _ hdim0 (by norm_num)
    · obtain ⟨E, hE, hmark, hcount⟩ := hexc
      obtain ⟨p, hp, hpre, -, hisoU₀⟩ := hthird E hE hmark hcount
      by_cases hyp : y = p
      · subst hyp
        haveI : IsClosedImmersion (r.fiberι y) := by
          change IsClosedImmersion
            (Limits.pullback.fst r ((G.pullback t).curve.total.fromSpecResidueField y))
          haveI : IsClosedImmersion
              ((G.pullback t).curve.total.fromSpecResidueField y) :=
            AlgebraicGeometry.isClosed_singleton_iff_isClosedImmersion.mp hp
          infer_instance
        set ι := r.fiberι y with hιdef
        set φ : Stacks.AlgebraicGeometry.Scheme.unitModule (F.pullback t).curve.total ⟶
            Stacks.AlgebraicGeometry.Scheme.Modules.pushforwardUnit ι :=
          Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ι with hφdef
        haveI : Epi φ := by
          rw [hφdef]
          exact Stacks.AlgebraicGeometry.ClosedImmersionCoherentImage.epi_unitToPushforwardUnit ι
        set Sι := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ) with hSιdef
        have hS : Sι.ShortExact := {
          exact := ShortComplex.exact_of_f_is_kernel Sι (kernelIsKernel φ)
          mono_f := inferInstanceAs (Mono (kernel.ι φ))
          epi_g := inferInstanceAs (Epi φ) }
        have hz2 : CategoryTheory.Limits.IsZero
            ((Stacks.CategoryTheory.Functor.rightDerivedPlus (Stacks.Cohomology.AffineBase.moduleGlobalSections
              (F.pullback t).curve.total) ((2 : ℕ) : ℤ)).obj
              (kernel φ)) :=
          Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_moduleGlobalSections_of_topologicalKrullDim_le
            (F.pullback t).curve.total _ hdimX (by norm_num)
        have hH2 : Subsingleton
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (kernel φ) 2) := by
          rw [Stacks.Cohomology.AffineBase.isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup] at hz2
          exact (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
            (F.pullback t).curve.total 2 (kernel φ)).mp hz2
        have hH1 : Subsingleton
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Sι.X₂ 1) :=
          HodgeAtoms.Stack.GenusZero.cohomology_fiber hF K t
        have hX3 : Subsingleton
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Sι.X₃ 1) :=
          TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₃ hS 1 2 rfl hH1 hH2
        have hZ : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (SheafOfModules.unit (r.fiber y).ringCatSheaf) 1) := by
          haveI := hX3
          have e := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso ι
            (SheafOfModules.unit (r.fiber y).ringCatSheaf) 1
          refine ⟨fun a b => ?_⟩
          obtain ⟨a', ha'⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective a
          obtain ⟨b', hb'⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective b
          rw [← ha', ← hb']
          congr 1
          exact Subsingleton.elim a' b'
        show CategoryTheory.Limits.IsZero
          (((Stacks.CategoryTheory.Functor.rightDerivedPlus (Stacks.Cohomology.AffineBase.moduleGlobalSections (r.fiber y)))
            ((1 : ℕ) : ℤ)).obj (SheafOfModules.unit (r.fiber y).ringCatSheaf))
        exact (Stacks.Cohomology.AffineBase.isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup
          (r.fiber y) (SheafOfModules.unit (r.fiber y).ringCatSheaf) 1).mpr
          ((Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
            (r.fiber y) 1 (SheafOfModules.unit (r.fiber y).ringCatSheaf)).mpr hZ)
      · set U : (G.pullback t).curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩ with hUdef
        haveI : IsIso (Limits.pullback.snd r U.ι) := hisoU₀
        haveI : IsIso (r ∣_ U) := by
          show IsIso ((pullbackRestrictIsoRestrict r U).inv ≫ Limits.pullback.snd r U.ι)
          infer_instance
        have hinjU : Function.Injective (r ∣_ U) := by
          intro u v huv
          have hinv : ∀ w : (r ⁻¹ᵁ U).toScheme,
              (CategoryTheory.inv (r ∣_ U)) ((r ∣_ U) w) = w := by
            intro w
            rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
            rfl
          exact (hinv u).symm.trans
            ((congrArg (⇑(CategoryTheory.inv (r ∣_ U))) huv).trans (hinv v))
        have hsub : Subsingleton (r.fiber y) := ⟨fun z₁ z₂ => by
          have h1 : r (r.fiberι y z₁) = y := hfiberι_apply y z₁
          have h2 : r (r.fiberι y z₂) = y := hfiberι_apply y z₂
          have hx₁U : r.fiberι y z₁ ∈ r ⁻¹ᵁ U := by
            show r (r.fiberι y z₁) ∈ U
            rw [h1]
            exact Set.mem_compl_singleton_iff.mpr hyp
          have hx₂U : r.fiberι y z₂ ∈ r ⁻¹ᵁ U := by
            show r (r.fiberι y z₂) ∈ U
            rw [h2]
            exact Set.mem_compl_singleton_iff.mpr hyp
          have heqU : (r ∣_ U) (⟨r.fiberι y z₁, hx₁U⟩ : ↥((r ⁻¹ᵁ U).toScheme)) =
              (r ∣_ U) (⟨r.fiberι y z₂, hx₂U⟩ : ↥((r ⁻¹ᵁ U).toScheme)) := by
            apply Subtype.ext
            exact (morphismRestrict_base_coe r U
              (⟨r.fiberι y z₁, hx₁U⟩ : ↥((r ⁻¹ᵁ U).toScheme))).trans
              ((h1.trans h2.symm).trans
                (morphismRestrict_base_coe r U
                  (⟨r.fiberι y z₂, hx₂U⟩ : ↥((r ⁻¹ᵁ U).toScheme))).symm)
          have hx : r.fiberι y z₁ = r.fiberι y z₂ :=
            congrArg Subtype.val (hinjU heqU)
          exact (r.fiberι y).isEmbedding.injective hx⟩
        haveI := hsub
        have hdim0 : topologicalKrullDim (r.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
          haveI : DiscreteTopology (r.fiber y) := inferInstance
          exact_mod_cast topologicalKrullDim_zero_of_discreteTopology _
        exact Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_moduleGlobalSections_of_topologicalKrullDim_le
          (r.fiber y) _ hdim0 (by norm_num)

theorem subsingleton_cohomology_one_of_isIso_unitToPushforwardObjUnit
    {X Y : Scheme.{u}} (r : X ⟶ Y)
    (hO : IsIso (SheafOfModules.unitToPushforwardObjUnit r.toRingCatSheafHom))
    (hR : ∀ m : ℕ, 0 < m → IsZero (((Scheme.Modules.pushforward r).rightDerived m).obj
      (SheafOfModules.unit X.ringCatSheaf)))
    (hX : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit X.ringCatSheaf) 1)) :
    Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit Y.ringCatSheaf) 1) := by
  letI : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{u + 1} (ModuleCat.{u} Γ(X, ⊤)) := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{u + 1} (ModuleCat.{u} Γ(Y, ⊤)) := HasDerivedCategory.standard _
  have hZ_HX : IsZero (Stacks.Hgroup X.ringCatSheaf ⊤ 1
      (SheafOfModules.unit X.ringCatSheaf)) :=
    (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
      (X := X) 1 (SheafOfModules.unit X.ringCatSheaf)).mpr hX
  have hZ_PX : IsZero (((CategoryTheory.Functor.rightDerivedPlus
      (Stacks.Cohomology.AffineBase.moduleGlobalSections X) ((1 : ℕ) : ℤ)).obj
      (SheafOfModules.unit X.ringCatSheaf))) :=
    (Stacks.Cohomology.AffineBase.isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup
      X (SheafOfModules.unit X.ringCatSheaf) 1).mpr hZ_HX
  have hZ_X : IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived 1).obj
      (SheafOfModules.unit X.ringCatSheaf)) :=
    (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff
      (Stacks.Cohomology.AffineBase.moduleGlobalSections X) 1
      (SheafOfModules.unit X.ringCatSheaf)).mpr hZ_PX
  let e := Stacks.Curves.acyclicCohomologyObjIso r hO hR 1
  have hsubA0 : Subsingleton
      (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived 1).obj
        (SheafOfModules.unit X.ringCatSheaf)) :=
    ModuleCat.subsingleton_of_isZero hZ_X
  have hsubA : Subsingleton ((ModuleCat.restrictScalars r.appTop.hom).obj
      (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived 1).obj
        (SheafOfModules.unit X.ringCatSheaf))) := hsubA0
  have hsubB : Subsingleton (((Stacks.Cohomology.AffineBase.moduleGlobalSections Y).rightDerived 1).obj
      (SheafOfModules.unit Y.ringCatSheaf)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', ha'⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective a
    obtain ⟨b', hb'⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective b
    rw [← ha', ← hb']
    congr 1
    exact Subsingleton.elim a' b'
  have hZ_B : IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections Y).rightDerived 1).obj
      (SheafOfModules.unit Y.ringCatSheaf)) :=
    ModuleCat.isZero_iff_subsingleton.mpr hsubB
  have hZ_PY : IsZero (((CategoryTheory.Functor.rightDerivedPlus
      (Stacks.Cohomology.AffineBase.moduleGlobalSections Y) ((1 : ℕ) : ℤ)).obj
      (SheafOfModules.unit Y.ringCatSheaf))) :=
    (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff
      (Stacks.Cohomology.AffineBase.moduleGlobalSections Y) 1
      (SheafOfModules.unit Y.ringCatSheaf)).mp hZ_B
  have hZ_HY : IsZero (Stacks.Hgroup Y.ringCatSheaf ⊤ 1
      (SheafOfModules.unit Y.ringCatSheaf)) :=
    (Stacks.Cohomology.AffineBase.isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup
      Y (SheafOfModules.unit Y.ringCatSheaf) 1).mp hZ_PY
  exact (Stacks.Cohomology.ModuleComparison.isZero_schemeHgroupTop_iff_subsingleton_sheafH
    (X := Y) 1 (SheafOfModules.unit Y.ringCatSheaf)).mp hZ_HY

end HodgeAtoms.Stack

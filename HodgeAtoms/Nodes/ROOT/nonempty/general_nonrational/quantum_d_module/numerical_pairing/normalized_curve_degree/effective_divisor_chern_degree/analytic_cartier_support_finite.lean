module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Mathlib.Analysis.Analytic.Order

import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.divisor_finite

@[expose] public section

open AlgebraicGeometry CategoryTheory Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

private theorem cartier_of_complex_generators
    (C : Over (Spec ↧ℂ)) [LocallyOfFiniteType C.hom]
    (I : C.left.IdealSheafData)
    (U : ComplexPoint C → C.left.affineOpens)
    (g : ∀ p, Γ(C.left, U p))
    (hpU : ∀ p, p.underlying ∈ (U p).1)
    (hg : ∀ p, g p ∈ nonZeroDivisors Γ(C.left, U p))
    (hIg : ∀ p, I.ideal (U p) = Ideal.span {g p}) : I.IsEffectiveCartierIdeal := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  have hcover : (⋃ p : ComplexPoint C, ((U p).1 : Set C.left)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have hc : IsClosed (⋃ p : ComplexPoint C, ((U p).1 : Set C.left))ᶜ :=
      (isOpen_iUnion fun p => (U p).1.isOpen).isClosed_compl
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints ⟨x, hx⟩ hc.isLocallyClosed
    obtain ⟨p, hp⟩ := (pointEquivClosedPoint C.hom).surjective ⟨y, hyc⟩
    let z : ComplexPoint C := Over.homMk p.1 p.2
    have hz : z.underlying = y := congrArg Subtype.val hp
    apply hy
    exact Set.mem_iUnion.mpr ⟨z, hz ▸ hpU z⟩
  intro x
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hcover ▸ Set.mem_univ x)
  exact ⟨U p, hp, g p, hg p, hIg p⟩

private theorem finite_complex_support
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    {p : ComplexPoint C | p.underlying ∈ I.support}.Finite := by
  let : C.left.Over (Spec ↧ℂ) := ⟨C.hom⟩
  have : IsProper (C.left ↘ Spec ↧ℂ) := inferInstanceAs (IsProper C.hom)
  have hdim : topologicalKrullDim C.left ≤ 1 := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_le_complex (f := C.hom) (d := 1)
  have hfin : IsFinite (I.subschemeι ≫ C.hom) :=
    (HodgeAtoms.divisor_finite C.left hdim I hI).1
  have hu : (Set.univ : Set I.subscheme).Finite := by
    simpa only [Set.preimage_univ] using
      (I.subschemeι ≫ C.hom).finite_preimage (Set.finite_univ : (Set.univ : Set (Spec ↧ℂ)).Finite)
  have hs : (I.support : Set C.left).Finite := by
    rw [← I.range_subschemeι]
    simpa only [Set.image_univ] using hu.image I.subschemeι
  exact hs.preimage (ComplexPoint.underlying_injective_of_locallyOfFiniteType (X := C)).injOn

private theorem evaluate_zero_iff_support
    (C : Over (Spec ↧ℂ)) (I : C.left.IdealSheafData) (p : ComplexPoint C)
    (U : C.left.affineOpens) (g : Γ(C.left, U))
    (hpU : p.underlying ∈ U.1) (hIg : I.ideal U = Ideal.span {g}) :
    Point.evaluate U.1 g p = 0 ↔ p.underlying ∈ I.support := by
  rw [I.mem_support_iff_of_mem hpU, hIg, C.left.zeroLocus_span, C.left.zeroLocus_singleton]
  change Point.evaluate U.1 g p = 0 ↔ ¬ p ∈ Point.overOpen (C.left.basicOpen g)
  rw [Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g p hpU]
  exact (not_not).symm

private theorem order_ne_top_of_finite_zeros
    {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (Fin 1 → ℂ)) (p : M) (hp : p ∈ e.source)
    (s : M → ℂ) (Z : Set M) (hZ : Z.Finite)
    (heq : ∀ᶠ q in 𝓝 p, s q = 0 → q ∈ Z) :
    analyticOrderAt (fun z : ℂ => s (e.symm (fun _ => z))) (e p 0) ≠ ⊤ := by
  have hconst : (fun _ : Fin 1 => e p 0) = e p := by
    ext i
    exact congrArg (e p) (Subsingleton.elim 0 i)
  have hc : ContinuousAt (fun z : ℂ => fun _ : Fin 1 => z) (e p 0) :=
    continuousAt_pi.mpr fun _ => continuousAt_id
  have hto : Tendsto (fun z : ℂ => e.symm (fun _ => z)) (𝓝 (e p 0)) (𝓝 p) := by
    have ht := (e.continuousAt_symm (e.map_source hp)).tendsto.comp
      (by simpa only [hconst] using hc.tendsto)
    simpa only [Function.comp_def, e.left_inv hp] using ht
  let S : Set ℂ := {z | (fun _ : Fin 1 => z) ∈ e.target ∧ e.symm (fun _ => z) ∈ Z}
  have hS : S.Finite := by
    apply hZ.of_injOn (s := S) (f := fun z : ℂ => e.symm (fun _ : Fin 1 => z))
      (fun _ hz => hz.2)
    intro z hz w hw hzw
    have h := e.symm.injOn hz.1 hw.1 hzw
    exact congrFun h 0
  intro htop
  have hz := analyticOrderAt_eq_top.mp htop
  have ht : ∀ᶠ z in 𝓝 (e p 0), (fun _ : Fin 1 => z) ∈ e.target :=
    hc (by simpa only [hconst] using e.open_target.mem_nhds (e.map_source hp))
  have hn : S ∈ 𝓝 (e p 0) := by
    filter_upwards [hz, ht, hto.eventually heq] with z hsz hzt hq
    exact ⟨hzt, hq hsz⟩
  exact infinite_of_mem_nhds (e p 0) hn hS

/-- The analytic orders of actual local non-zero-divisor generators of an
effective Cartier ideal on a smooth connected projective complex curve are
finite. Their nonzero locus is exactly the inverse image of the scheme divisor
support on the actual complex-point space, and that locus is finite.
In particular, the empty scheme divisor has no nonzero analytic coefficients. -/
@[blueprint "change.66f750f429b7e72c7aa09d22"]
theorem analyticCartierSupportFinite
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData)
    (U : ComplexPoint C → C.left.affineOpens)
    (g : ∀ p, Γ(C.left, U p))
    (hpU : ∀ p, p.underlying ∈ (U p).1)
    (hg : ∀ p, g p ∈ nonZeroDivisors Γ(C.left, U p))
    (hIg : ∀ p, I.ideal (U p) = Ideal.span {g p}) :
    let F := fun p : ComplexPoint C => fun z : ℂ =>
      Point.evaluate (U p).1 (g p) ((ComplexPoint.localChart C 1 p).symm (fun _ => z))
    let a := fun p : ComplexPoint C => ComplexPoint.localChart C 1 p p 0
    let m := fun p : ComplexPoint C => (analyticOrderNatAt (F p) (a p) : ℤ)
    (Function.support m).Finite ∧
      (Function.support m = {p | p.underlying ∈ I.support}) ∧
      ∀ p, analyticOrderAt (F p) (a p) ≠ ⊤ := by
  let F := fun p : ComplexPoint C => fun z : ℂ =>
    Point.evaluate (U p).1 (g p) ((ComplexPoint.localChart C 1 p).symm (fun _ => z))
  let a := fun p : ComplexPoint C => ComplexPoint.localChart C 1 p p 0
  let m := fun p : ComplexPoint C => (analyticOrderNatAt (F p) (a p) : ℤ)
  change (Function.support m).Finite ∧
    (Function.support m = {p | p.underlying ∈ I.support}) ∧
    ∀ p, analyticOrderAt (F p) (a p) ≠ ⊤
  have hI := cartier_of_complex_generators C I U g hpU hg hIg
  have hZ := finite_complex_support C I hI
  have htop : ∀ p, analyticOrderAt (F p) (a p) ≠ ⊤ := by
    intro p
    apply order_ne_top_of_finite_zeros (ComplexPoint.localChart C 1 p) p
      (ComplexPoint.mem_localChart_source C 1 p) (Point.evaluate (U p).1 (g p))
      {q : ComplexPoint C | q.underlying ∈ I.support} hZ
    have hn : ∀ᶠ q in 𝓝 p, q ∈ Point.overOpen (U p).1 :=
      (Point.isOpen_overOpen (U p).1).mem_nhds (hpU p)
    filter_upwards [hn] with q hq hzero
    exact (evaluate_zero_iff_support C I q (U p) (g p) hq (hIg p)).mp hzero
  have hm : Function.support m = {p | p.underlying ∈ I.support} := by
    ext p
    have hpe := ComplexPoint.mem_localChart_source C 1 p
    have hc : (fun _ : Fin 1 => a p) = ComplexPoint.localChart C 1 p p := by
      ext i
      exact congrArg (ComplexPoint.localChart C 1 p p) (Subsingleton.elim 0 i)
    have hFa : AnalyticAt ℂ (F p) (a p) := by
      have hloc := ComplexPoint.analyticAt_localChart_symm_evaluate C 1 p
        ((ComplexPoint.localChart C 1 p).map_source hpe) (U p).1 (g p) (by
          change ((ComplexPoint.localChart C 1 p).symm
            (ComplexPoint.localChart C 1 p p)).underlying ∈ (U p).1
          rw [(ComplexPoint.localChart C 1 p).left_inv hpe]
          exact hpU p)
      exact hloc.comp_of_eq (AnalyticAt.pi fun _ => analyticAt_id) hc
    have hnat : analyticOrderNatAt (F p) (a p) ≠ 0 ↔ analyticOrderAt (F p) (a p) ≠ 0 := by
      have heq := Nat.cast_analyticOrderNatAt (htop p)
      constructor
      · intro hn hz
        have hn' : (analyticOrderNatAt (F p) (a p) : ℕ∞) = 0 := heq.trans hz
        exact hn (by exact_mod_cast hn')
      · intro hn hz
        apply hn
        rw [← heq, hz]
        rfl
    change m p ≠ 0 ↔ p.underlying ∈ I.support
    have hm0 : m p ≠ 0 ↔ analyticOrderNatAt (F p) (a p) ≠ 0 := by
      dsimp [m]
      exact_mod_cast (Iff.rfl : analyticOrderNatAt (F p) (a p) ≠ 0 ↔ _)
    rw [hm0, hnat, hFa.analyticOrderAt_ne_zero]
    change F p (a p) = 0 ↔ p.underlying ∈ I.support
    change Point.evaluate (U p).1 (g p)
      ((ComplexPoint.localChart C 1 p).symm (fun _ => a p)) = 0 ↔ _
    rw [hc, (ComplexPoint.localChart C 1 p).left_inv hpe]
    exact evaluate_zero_iff_support C I p (U p) (g p) (hpU p) (hIg p)
  exact ⟨hm ▸ hZ, hm, htop⟩


end HodgeAtoms

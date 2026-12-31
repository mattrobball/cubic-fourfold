module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.kirwan
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.chart
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.loop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.api
import Mathlib.Tactic

public noncomputable section

open scoped Classical DirectSum
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms.BlowupCoefficientRings

variable {L J : Type} [AddCommGroup L] [LinearOrder J]
    (C : AddSubmonoid L) (deg : L →+ ℤ) (wt : C →+ ℝ)
    (e : J ≃ {a : ℕ // 0 < a}) (d : J → ℕ)
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ)
      C (deg.comp C.subtype) wt (d ∘ e.symm))
variable [TopologicalSpace (coneBulkCompletedAlgebra data)] [ContinuousAdd (coneBulkCompletedAlgebra data)]
    {G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)} {P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)} {F : ℕ → Ideal (coneBulkCompletedAlgebra data)}
    (hG : IsActualConeBulkStructure data AlgEquiv.refl G P F)
    (hpos : ∀ c, c ≠ 0 → 0 < wt c) (hfin : ∀ B : ℝ, {c | wt c < B}.Finite)
    (hF : ∀ U ∈ nhds (0 : (coneBulkCompletedAlgebra data)), ∃ n, (F n : Set (coneBulkCompletedAlgebra data)) ⊆ U)

include hG hpos hfin hF in
theorem chamber_geometric_novikov_map (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (H : InvertibleSheaf Y.scheme) (hH : IsAmple Y.scheme H)
    (k : effectiveNumericalCurveClasses Y.structureMap → L)
    (hm : ∀ a, k a ∈ C) (hz : k 0 = 0) (ha : ∀ a b, k (a+b) = k a + k b)
    (hi : Function.Injective k)
    (hd : ∀ a, deg (k a) = novikov_ring.actualNovikovGrading Y.over N a)
    (t : ℝ) (ht : 0 < t) (hb : ∀ a, t * energyOnEffectiveNumericalClasses Y.structureMap H a ≤
      wt ⟨k a,hm a⟩) :
    ∃! κ : ↥(novikovRing ℂ Y.over N H hH) →ₐ[ℂ] (coneBulkCompletedAlgebra data),
      Continuous κ ∧ (∀ w r, (∀ a, r.val.coeff a ≠ 0 →
        novikov_ring.actualNovikovGrading Y.over N a = w) → κ r ∈ G (w,0)) ∧
      ∀ r (c : C) m, chamberBulkCoefficient e d data (κ r) c m =
        if m = 0 then ∑ᶠ a, if k a = c.val then r.val.coeff a else 0 else 0 := by
  let j : effectiveNumericalCurveClasses Y.structureMap →+ C :=
    { toFun := fun a => ⟨k a,hm a⟩
      map_zero' := Subtype.ext hz
      map_add' := fun a b => Subtype.ext (ha a b) }
  have hj : Function.Injective j := fun _ _ he => hi (congrArg Subtype.val he)
  have he (a) (c : C) : k a = c.val ↔ j a = c :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [novikovRing_eq_finiteDegreeSubalgebra]
  simp_rw [he]
  have h0 := exists_chamberNovikovMap e d data hpos hfin hG hF
    (novikov_ring.actualNovikovGrading Y.over N) (energyOnEffectiveNumericalClasses Y.structureMap H)
    j hj hd t ht hb
  refine (existsUnique_congr fun κ => and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun r =>
    forall_congr' fun c => forall_congr' fun m => Eq.congr rfl (by
      split_ifs
      · exact finsum_congr fun a => by congr
      · rfl)))).mp h0

include hG hpos hfin hF in
theorem chamber_chart_coordinates {X I : Type} [TopologicalSpace X] [Finite I]
    (heven : ∀ c : C, Even (deg c.val))
    (φ : Module.Basis I ℂ (⨁ j, OrdinaryPiece X j)) (degree : I → ℕ)
    (hφ : ∀ i q, q ≠ degree i → (φ i) q = 0)
    (one : I) (hone : φ one = (1 : OrdinaryCohomologyRing X ℂ))
    (Q : FourierChartFactors X L J C deg (fun j => 2 - (d j : ℤ)))
    (hp : Q.primary 0 0 = 0) (hr : Q.regular 0 0 = 1) :
    let coeff := fun (x : (coneBulkCompletedAlgebra data)) l m =>
      if h : l ∈ C then chamberBulkCoefficient e d data x ⟨l,h⟩ m else 0
    let completed := fun v : ℤ → I → (coneBulkCompletedAlgebra data) =>
      (∀ U ∈ nhds (0 : (coneBulkCompletedAlgebra data)), {j : ℤ × I | v j.1 j.2 ∉ U}.Finite) ∧
      ∃ W : Finset (ℤ × ZMod 2), ∀ n i, v n i ∈
        ⨆ w ∈ W, G (w.1 - degree i - 2 * n, w.2 - degree i)
    ∃ (τ : I → (coneBulkCompletedAlgebra data)) (v : ℕ → I → (coneBulkCompletedAlgebra data)),
      (∀ i l m, coeff (τ i) l m = φ.repr (Q.primary l m) i) ∧
      (∀ n i l m, coeff (v n i) l m = φ.repr ((Q.regular l m).coeff n) i) ∧
      (∀ j, {ni : ℕ × I | v ni.1 ni.2 ∉ F j}.Finite) ∧
      let u := fun (n : ℤ) i => if n = 0 then τ i else 0
      let z := fun (n : ℤ) i => if n < 0 then 0 else v n.toNat i
      (completed u ∧ (fun n i => if n < 0 then 0 else u n i) = u ∧
        (∀ n i, u n i ∈ G (2 - degree i - 2 * n, 0 - (degree i : ZMod 2))) ∧
        ∀ n i, IsTopologicallyNilpotent (u n i)) ∧
      (completed z ∧ (fun n i => if n < 0 then 0 else z n i) = z ∧
        (∀ n i, z n i ∈ G (0 - degree i - 2 * n, 0 - (degree i : ZMod 2))) ∧
        ∀ n i, IsTopologicallyNilpotent (z n i - if n = 0 ∧ i = one then 1 else 0)) := by
  intro coeff completed
  choose τ hτ hτc using chamber_primary_realize C deg wt e d data hG hfin heven φ degree hφ Q
  choose v hv hvc using chamber_regular_realize C deg wt e d data hG hfin heven φ degree hφ Q
  have hfinite := chamber_regular_finite C deg wt e d data hG hfin φ Q v hvc
  refine ⟨τ,v,?_,?_,hfinite,?_⟩
  · intro i l m
    by_cases h : l ∈ C
    · exact (dif_pos h).trans (hτc i ⟨l,h⟩ m)
    simp [coeff,h,(Q.support l m (.inl h)).1]
  · intro n i l m
    by_cases h : l ∈ C
    · exact (dif_pos h).trans (hvc n i ⟨l,h⟩ m)
    simp [coeff,h,(Q.support l m (.inl h)).2]
  have htwo : (2 : ZMod 2) = 0 := by decide
  let a := fun (n : ℕ) i => if n = 0 then τ i else 0
  have hag (n : ℕ) (i : I) : a n i ∈ G (2 - degree i - 2 * (n : ℤ), 0 - (degree i : ZMod 2)) := by
    by_cases h : n = 0
    · subst n
      simpa [a, Int.cast_sub, htwo] using hτ i
    rw [show a n i = 0 from if_neg h]
    exact (G _).zero_mem
  have hac (n : ℕ) (i : I) : chamberBulkCoefficient e d data (a n i) 0 0 =
      if n = 0 ∧ False then 1 else 0 := by
    by_cases h : n = 0
    · rw [show a n i = τ i from if_pos h, hτc]
      simp [hp]
    rw [show a n i = 0 from if_neg h, chamberBulkCoefficient_def]
    simp
  have haf (j) : {p : ℕ × I | a p.1 p.2 ∉ F j}.Finite := by
    refine ((Set.finite_singleton (0 : ℕ)).prod (Set.finite_univ : (Set.univ : Set I).Finite)).subset ?_
    rintro ⟨n,i⟩ hn
    exact ⟨Classical.byContradiction fun h => hn (by
      change a n i ∈ F j
      rw [show a n i = 0 from if_neg h]
      exact (F j).zero_mem), Set.mem_univ _⟩
  have hvg (n : ℕ) (i : I) : v n i ∈ G (0 - degree i - 2 * (n : ℤ), 0 - (degree i : ZMod 2)) := by
    simpa [Int.cast_sub, Int.cast_mul, htwo] using hv n i
  have hv0 (n : ℕ) (i : I) : chamberBulkCoefficient e d data (v n i) 0 0 =
      if n = 0 ∧ i = one then 1 else 0 := by
    rw [hvc]
    change φ.repr ((Q.regular 0 0).coeff n) i = _
    rw [hr, Polynomial.coeff_one]
    by_cases h : n = 0
    · rw [if_pos h, ← hone, φ.repr_self, Finsupp.single_apply]
      simp [h, eq_comm]
    simp [h]
  have he : (fun (n : ℤ) i => if n < 0 then 0 else a n.toNat i) =
      (fun (n : ℤ) i => if n = 0 then τ i else 0) := by
    funext n i
    unfold a
    split_ifs <;> first | rfl | omega
  have key : ∀ b : ℤ → I → (coneBulkCompletedAlgebra data),
      (fun (n : ℤ) i => if n < 0 then 0 else a n.toNat i) = b →
      completed b ∧ (fun n i => if n < 0 then 0 else b n i) = b ∧
        (∀ n i, b n i ∈ G (2 - degree i - 2 * n, 0 - (degree i : ZMod 2))) ∧
        ∀ n i, IsTopologicallyNilpotent (b n i) := by
    rintro _ rfl
    have hu := chamber_positive_loop C e d data hG hpos hfin hF 2 degree (fun _ => False) a hag
      (fun n i => (hac n i).trans (by congr)) haf
    exact ⟨hu.1, hu.2.1, hu.2.2.1, fun n i => by simpa using hu.2.2.2 n i⟩
  exact ⟨key _ he,
    chamber_positive_loop C e d data hG hpos hfin hF 0 degree (fun i => i = one) v hvg hv0 hfinite⟩

end HodgeAtoms.BlowupCoefficientRings

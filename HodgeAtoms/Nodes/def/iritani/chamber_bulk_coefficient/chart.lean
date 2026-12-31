module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.realize
import HodgeAtoms.Nodes.«def».iritani.chamber_bulk_coefficient.convergence
import HodgeAtoms.Nodes.«def».iritani.graded_basis_component
import Mathlib.Tactic

public noncomputable section
open scoped Classical DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

variable {L J I X : Type} [AddCommMonoid L] [LinearOrder J] [TopologicalSpace X]
    (C : AddSubmonoid L) (deg : L →+ ℤ) (wt : C →+ ℝ)
    (e : J ≃ {a : ℕ // 0 < a}) (d : J → ℕ)
    (data : ConeBulkCompletionData ℂ ℂ (TauCeti.trivialGrading ℂ ℂ)
      C (deg.comp C.subtype) wt (d ∘ e.symm))
    {G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra data)}
    {F : ℕ → Ideal (coneBulkCompletedAlgebra data)}
    (hG : IsActualConeBulkStructure data AlgEquiv.refl G P F)
    (hfin : ∀ B : ℝ, {c | wt c < B}.Finite)
    (heven : ∀ c : C, Even (deg c.val))
    (φ : Module.Basis I ℂ (⨁ j, OrdinaryPiece X j)) (degree : I → ℕ)
    (hφ : ∀ i q, q ≠ degree i → (φ i) q = 0)
    (Q : FourierChartFactors X L J C deg (fun j => 2 - (d j : ℤ)))

include hG hfin heven hφ in
theorem chamber_primary_realize (i : I) :
    ∃ x ∈ G (2 - (degree i : ℤ), Int.cast (2 - (degree i : ℤ))),
      ∀ (c : C) m, chamberBulkCoefficient e d data x c m = φ.repr (Q.primary c.val m) i := by
  refine chamberBulk_realize e d data hfin heven hG (2 - (degree i : ℤ))
    (fun c m => φ.repr (Q.primary c.val m) i) ?_ ?_
  · rintro c m ⟨j,hj,hgt⟩
    have ho : Odd (2 - (d j : ℤ)) := by
      simpa [Int.odd_sub, show ¬ Odd (2 : ℤ) by decide, Int.even_natCast] using hj
    rw [(Q.support c.val m (.inr ⟨j,ho,hgt⟩)).1, map_zero, Finsupp.zero_apply]
  · intro c m hn
    have hd := Q.primary_degree c.val m (degree i)
      (directSum_component_ne_zero_of_repr_ne_zero φ degree hφ (Q.primary c.val m) i hn)
    rw [AddMonoidHom.comp_apply, AddSubmonoid.subtype_apply]
    omega

include hG hfin heven hφ in
theorem chamber_regular_realize (n : ℕ) (i : I) :
    ∃ x ∈ G (-(degree i : ℤ) - 2 * (n : ℤ), Int.cast (-(degree i : ℤ) - 2 * (n : ℤ))),
      ∀ (c : C) m, chamberBulkCoefficient e d data x c m =
        φ.repr ((Q.regular c.val m).coeff n) i := by
  refine chamberBulk_realize e d data hfin heven hG (-(degree i : ℤ) - 2 * (n : ℤ))
    (fun c m => φ.repr ((Q.regular c.val m).coeff n) i) ?_ ?_
  · rintro c m ⟨j,hj,hgt⟩
    have ho : Odd (2 - (d j : ℤ)) := by
      simpa [Int.odd_sub, show ¬ Odd (2 : ℤ) by decide, Int.even_natCast] using hj
    rw [(Q.support c.val m (.inr ⟨j,ho,hgt⟩)).2, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply]
  · intro c m hn
    have hd := Q.regular_degree c.val m n (degree i)
      (directSum_component_ne_zero_of_repr_ne_zero φ degree hφ ((Q.regular c.val m).coeff n) i hn)
    rw [AddMonoidHom.comp_apply, AddSubmonoid.subtype_apply]
    omega

include hG hfin in
theorem chamber_regular_finite [Finite I] (v : ℕ → I → coneBulkCompletedAlgebra data)
    (hv : ∀ n i (c : C) m, chamberBulkCoefficient e d data (v n i) c m =
      φ.repr ((Q.regular c.val m).coeff n) i) (j : ℕ) :
    {p : ℕ × I | v p.1 p.2 ∉ F j}.Finite := by
  obtain ⟨U,hU,htest⟩ := chamberBulk_finite_level_test e d data hG hfin j
  let S := fun p : C × (J →₀ ℕ) => (Q.regular p.1.val p.2).support
  have hs : (⋃ p ∈ U, (S p : Set ℕ)).Finite := hU.biUnion fun p _ => (S p).finite_toSet
  refine (hs.prod (Set.finite_univ : (Set.univ : Set I).Finite)).subset ?_
  rintro ⟨n,i⟩ hn
  refine ⟨?_,Set.mem_univ _⟩
  by_contra h
  apply hn
  refine htest (v n i) fun p hp => ?_
  have hzero : (Q.regular p.1.val p.2).coeff n = 0 := Classical.byContradiction fun hne =>
    h (Set.mem_iUnion₂.mpr ⟨p,hp,Polynomial.mem_support_iff.mpr hne⟩)
  rw [hv, hzero, map_zero, Finsupp.zero_apply]

end HodgeAtoms.BlowupCoefficientRings

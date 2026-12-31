module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.split_curve_class
public noncomputable section

open scoped Classical DirectSum BigOperators
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

/-- Finite support in the raw curve index, uniformly in the Laurent
exponent, transfers to the projected fibers of a split solution column. -/
theorem split_column_fiber_bound
    (Xt : SmoothProjectiveComplexVariety)
    {NX K : Type} [AddCommGroup NX] [LinearOrder K]
    (DX : AddSubmonoid NX) (deg : K → ℤ) :
    let NXt := oneCycleGroup Xt.scheme ⧸
      (⨅ L : InvertibleSheaf Xt.scheme, (oneCyclePairing Xt.structureMap L).ker)
    let DXt := effectiveNumericalCurveClasses Xt.structureMap
    let H := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    ∀ (P : NXt →+ NX × ℤ) (_ : ∀ β : DXt, (P β.val).1 ∈ DX)
      (bulk : NX × ℤ → (K →₀ ℕ) → H)
      (v : NX × ℤ → (K →₀ ℕ) → Polynomial H)
      (out : NXt × (NX × ℤ) → (K →₀ ℕ) → ℤ → H)
      (C : DX × (K →₀ ℕ) → ℕ)
      (_ : OrdinaryFourierSolutionValue Xt deg (fun β => (β.1, (0 : NX × ℤ))) (fun _ => 1)
        (fun q n => if q.1 = 0 then bulk q.2 n else 0)
        (fun q n => if q.1 = 0 then v q.2 n else 0) out)
      (_ : ∀ μ d k m z, out (μ,(d,k)) m z ≠ 0 →
        μ ∈ DXt ∧ ∃ hd : d ∈ DX, -(C (⟨d,hd⟩,m) : ℤ) ≤ k)
      {N : ℕ} (b₀ : Module.Basis (Fin N) ℂ H) (deg₀ : Fin N → ℕ)
      (_ : ∀ a, ∃ c, b₀ a = DirectSum.of _ (deg₀ a) c)
      (d : NX) (m : K →₀ ℕ) (z : ℤ),
      (∀ B cor, OrdinaryFundamentalSolutionInputs Xt B cor →
        {β : DXt | ∃ k k' a l₀ factors,
          ordinaryFourierSolutionRawTerm deg (fun β : DXt => P β.val) (fun _ => 1)
            b₀ deg₀ B cor bulk v (d,k) m z (β,k',a,l₀,factors) ≠ 0}.Finite) →
      ∃ (S : Set NXt) (k₀ : ℤ), S.Finite ∧ ∀ t k, out (t,(d,k) - P t) m z ≠ 0 →
        t ∈ S ∧ d ∈ DX ∧ k₀ ≤ k := by
  intro NXt DXt H P hP bulk v out C hout hsupp N b₀ deg₀ hb₀ d m z hfin
  let expo : DXt → NX × ℤ := fun β => P β.val
  obtain ⟨B₀, cor₀, hIn, ht⟩ := (ordinaryFourierSolutionValue_def_rawTerm Xt deg
    (fun β => (β.1, (0 : NX × ℤ))) (fun _ => 1)
    (fun q n => if q.1 = 0 then bulk q.2 n else 0)
    (fun q n => if q.1 = 0 then v q.2 n else 0) out).mp hout
  have hSβ := hfin B₀ cor₀ hIn
  let Sβ : Finset DXt := hSβ.toFinset
  let lb : DXt → ℤ := fun β =>
    if hsub : d - (expo β).1 ∈ DX then
      (expo β).2 - (C (⟨d - (expo β).1, hsub⟩, m) : ℤ)
    else 0
  let k₀ : ℤ := -((Sβ.sup fun β => (-lb β).toNat : ℕ) : ℤ)
  refine ⟨Subtype.val '' (↑Sβ : Set DXt), k₀, Sβ.finite_toSet.image _, ?_⟩
  intro t k hne
  obtain ⟨htmem,hsub,hk⟩ := hsupp t (d - (P t).1) (k - (P t).2) m z hne
  let β : DXt := ⟨t,htmem⟩
  have hβ : β ∈ Sβ := by
    by_contra hβ
    apply hne
    change out (β.1,(d,k) - expo β) m z = 0
    rw [(ht N b₀ deg₀ hb₀ (β.1, (d,k) - expo β) m z).2]
    refine finsum_eq_zero_of_forall_eq_zero fun t' => ?_
    by_contra hne'
    have hnot : ¬ (t'.1.1 ≠ β.1 ∨ t'.2.2.2.1.1.1 ≠ 0 ∨ ∃ x ∈ t'.2.2.2.2, x.2.1.1 ≠ 0) := by
      intro hbad
      refine hne' ?_
      convert ordinaryFourierSolutionRawTerm_splitCurveClass_eq_zero deg Subtype.val
        (fun _ => 1) b₀ deg₀ B₀ cor₀ bulk v
        β.1 ((d, k) - expo β) m z t' hbad
    push Not at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    have hd_eq : t'.1 = β := Subtype.ext h1
    rcases t' with ⟨d', k', a', ⟨⟨μ₀, l₀⟩, m₀⟩, factors'⟩
    dsimp only at hd_eq h2 h3
    subst hd_eq
    subst h2
    let factors := factors'.map fun x => (x.1, (x.2.1.2, x.2.2))
    have hfac_eq : factors' = factors.map fun x => (x.1, (((0 : NXt), x.2.1), x.2.2)) := by
      dsimp only [factors]
      rw [List.map_map]
      conv_lhs => rw [← List.map_id factors']
      refine (List.map_congr_left fun x hx => ?_).symm
      rcases x with ⟨i, ⟨μx, lx⟩, mx⟩
      have hμx : μx = 0 := h3 (i, (μx, lx), mx) hx
      subst hμx
      rfl
    rw [hfac_eq] at hne'
    have hap := ordinaryFourierSolutionRawTerm_splitCurveClass_apply deg expo Subtype.val
      (fun _ => 1) b₀ deg₀ B₀ cor₀ bulk v
      (d, k) m z β k' a' l₀ m₀ factors
    apply hβ
    rw [Set.Finite.mem_toFinset]
    refine ⟨k, k', a', (l₀, m₀), factors, fun h0 => hne' ?_⟩
    convert hap.trans h0
  refine ⟨⟨β,hβ,rfl⟩, ?_, ?_⟩
  · have hp : (P t).1 ∈ DX := hP β
    simpa only [sub_add_cancel] using DX.add_mem hsub hp
  · have hle : lb β ≤ k := by
      change (if h : d - (P t).1 ∈ DX then
        (P t).2 - (C (⟨d - (P t).1,h⟩,m) : ℤ) else 0) ≤ k
      rw [dite_eq_left hsub]
      omega
    have hsup : (-lb β).toNat ≤ Sβ.sup fun β => (-lb β).toNat :=
      Finset.le_sup (f := fun β => (-lb β).toNat) hβ
    unfold k₀
    omega

end HodgeAtoms

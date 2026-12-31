module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type

/-!
# Points of an étale chart of a normalization have integral affine neighbourhoods

Step of `chartRationalPullback_regularRepresentative`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a representable étale morphism `p : h_U ⟶ S` from a scheme to the source `S` of a
normalization datum, every point `u` of `U` lies in an affine open `Ω` of `U` that is an integral
scheme. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_integral_nbhd"]
theorem chartRegularRep_integralNbhd {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) p) (u : U) :
    ∃ Ω : U.Opens, IsAffineOpen Ω ∧ IsIntegral Ω.toScheme ∧ u ∈ Ω := by
  classical
  -- Normality of the chart, and local Noetherianness from finite type over `B`.
  have : IsNormalScheme U := N.normal_etale_chart U p _hEt
  let φ : U ⟶ B := N.source.str ((p.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  have hLFT : LocallyOfFiniteType φ :=
    chart_locallyOfFiniteType N.source N.sourceWhole.isFiniteType U p _hEt
  have hNoeth : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian φ
  obtain ⟨V, hV, huV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : U.Opens)) (x := u) trivial
  -- Sections on `V` are Noetherian. The stalk at `u` is a domain, so the kernel `q` of
  -- `Γ(V) → 𝒪_{U,u}` is a prime contained in the prime of `u`, and one element outside that
  -- prime kills `q`. The corresponding basic open is affine with domain global sections.
  let R := Γ(U, V)
  have : IsNoetherianRing R := hNoeth.component_noetherian ⟨V, hV⟩
  let P := hV.primeIdealOf ⟨u, huV⟩
  let p := P.asIdeal
  have : p.IsPrime := P.isPrime
  let S := U.presheaf.stalk u
  let := U.presheaf.algebra_section_stalk ⟨u, huV⟩
  have : IsLocalization.AtPrime S p := hV.isLocalization_stalk ⟨u, huV⟩
  have : IsDomain S := IsNormalScheme.isDomain_stalk u
  let q : Ideal R := RingHom.ker (algebraMap R S)
  have hq : q.IsPrime := RingHom.ker_isPrime (algebraMap R S)
  have hq_le : q ≤ p := by
    intro x hx
    by_contra hxp
    have hx0 : algebraMap R S x = 0 := RingHom.mem_ker.mp hx
    have hunit : IsUnit (algebraMap R S x) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (S := S) (I := p) x).mpr hxp
    exact not_isUnit_zero (hx0 ▸ hunit)
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian q
  have hkill : ∀ a ∈ t, ∃ c : p.primeCompl, (c : R) * a = 0 := by
    intro a ha
    have haq : a ∈ q := ht ▸ Submodule.subset_span (by simpa using ha)
    have : algebraMap R S a = algebraMap R S 0 := by simpa [q, RingHom.mem_ker] using haq
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl S).mp this
    exact ⟨c, by simpa using hc⟩
  choose c hc using hkill
  let f : R := ∏ a ∈ t.attach, (c a.1 a.2 : R)
  have hf_not_p : f ∉ p := by
    intro hf
    obtain ⟨a, -, hca⟩ :=
      (Ideal.IsPrime.prod_mem_iff (p := p) (s := t.attach)
        (x := fun a => (c a.1 a.2 : R))).mp hf
    exact (c a.1 a.2).property hca
  have hfq : ∀ x ∈ q, f * x = 0 := by
    let K : Submodule R R :=
      { carrier := {x | f * x = 0}
        add_mem' := fun hx hy => by
          dsimp at hx hy ⊢
          rw [mul_add, hx, hy, add_zero]
        zero_mem' := by
          dsimp
          exact mul_zero _
        smul_mem' := fun r x hx => by
          dsimp at hx ⊢
          rw [mul_left_comm, hx, mul_zero] }
    have hle : Submodule.span R (t : Set R) ≤ K := by
      refine Submodule.span_le.mpr ?_
      intro a ha
      change f * a = 0
      have ha' : a ∈ t := by simpa using ha
      have hcz : (c a ha' : R) * a = 0 := hc a ha'
      have hmem : (⟨a, ha'⟩ : {a // a ∈ t}) ∈ t.attach := Finset.mem_attach t ⟨a, ha'⟩
      have hprod : (c a ha' : R) *
          ∏ i ∈ t.attach.erase ⟨a, ha'⟩, (c i.1 i.2 : R) = f := by
        simpa [f] using Finset.mul_prod_erase t.attach (fun i => (c i.1 i.2 : R)) hmem
      rw [← hprod, mul_assoc, mul_left_comm, hcz, mul_zero]
    intro x hx
    have : x ∈ K := hle (by simpa [ht] using hx)
    simpa [K] using this
  have hf_not_q : f ∉ q := fun h => hf_not_p (hq_le h)
  have huf : u ∈ U.basicOpen f :=
    (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨u, huV⟩ f).mpr hf_not_p
  have : IsLocalization.Away f Γ(U, U.basicOpen f) := hV.isLocalization_basicOpen f
  have hDomΓ : IsDomain Γ(U, U.basicOpen f) := by
    let T := Γ(U, U.basicOpen f)
    have : Nontrivial T := by
      refine ⟨1, 0, ?_⟩
      intro h10
      have : algebraMap R T (1 : R) = algebraMap R T 0 := by simpa using h10
      obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) T).mp this
      have hm0 : (m : R) = 0 := by simpa using hm
      obtain ⟨n, hn⟩ := m.property
      have hfn : f ^ n = 0 := by simpa [hn] using hm0
      have hfnq : f ^ n ∈ q := by simp [hfn]
      rcases n.eq_zero_or_pos with rfl | hnpos
      · have h1q : (1 : R) ∈ q := by simpa using hfnq
        exact Ideal.IsPrime.ne_top P.isPrime ((Ideal.eq_top_iff_one (I := p)).mpr (hq_le h1q))
      · exact hf_not_q ((Ideal.IsPrime.pow_mem_iff_mem hq n hnpos).mp hfnq)
    have : NoZeroDivisors T := by
      refine ⟨fun {a b} hab => ?_⟩
      obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (S := T) (M := Submonoid.powers f) a
      obtain ⟨y, t, rfl⟩ := IsLocalization.exists_mk'_eq (S := T) (M := Submonoid.powers f) b
      rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hab
      obtain ⟨m, hm⟩ := hab
      obtain ⟨n, hn⟩ := m.property
      have hxy0 : f ^ n * (x * y) = 0 := by simpa [hn, mul_assoc] using hm
      have hmem : (f ^ n * x) * y ∈ q := by simp [hxy0, mul_assoc]
      have hsplit : x ∈ q ∨ y ∈ q := by
        rcases hq.mem_or_mem hmem with hfx | hy
        · rcases n.eq_zero_or_pos with rfl | hnpos
          · exact Or.inl (by simpa using hfx)
          · have hfn : f ^ n ∉ q := fun h =>
              hf_not_q ((Ideal.IsPrime.pow_mem_iff_mem hq n hnpos).mp h)
            exact Or.inl ((hq.mem_or_mem hfx).resolve_left hfn)
        · exact Or.inr hy
      rcases hsplit with hx | hy
      · exact Or.inl (by
          rw [IsLocalization.mk'_eq_zero_iff]
          exact ⟨⟨f, Submonoid.mem_powers f⟩, hfq x hx⟩)
      · exact Or.inr (by
          rw [IsLocalization.mk'_eq_zero_iff]
          exact ⟨⟨f, Submonoid.mem_powers f⟩, hfq y hy⟩)
    exact NoZeroDivisors.to_isDomain T
  have hΩaff : IsAffineOpen (U.basicOpen f) := hV.basicOpen f
  have : IsAffine (U.basicOpen f).toScheme := hΩaff
  have : Nonempty (U.basicOpen f).toScheme :=
    (Scheme.Opens.nonempty_iff _).mpr ⟨u, huf⟩
  have : IsDomain Γ((U.basicOpen f).toScheme, ⊤) :=
    MulEquiv.isDomain Γ(U, U.basicOpen f)
      (U.basicOpen f).topIso.commRingCatIsoToRingEquiv.toMulEquiv
  exact ⟨U.basicOpen f, hΩaff,
    isIntegral_of_isAffine_of_isDomain (X := (U.basicOpen f).toScheme), huf⟩

end HodgeAtoms.Stack.IntegralSubstack

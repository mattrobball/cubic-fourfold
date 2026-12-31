module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.Regular
public import Mathlib.RingTheory.RegularLocalRing.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.class_representatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.regular_cone_of_generators
import TauCeti.Algebra.Module.Torsion.Hom
import StacksFrontier.RingTheory.CompleteLocalRing.PowerSeriesMaps
import TauCeti.Algebra.MonoidAlgebra.Ideal
import TauCeti.Algebra.MonoidAlgebra.KrullDimension
import TauCeti.Algebra.Module.Primitive.Basic
import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
import TauCeti.Geometry.Toric.Algebraic.Cone.Finiteness
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

public section

open TauCeti.Toric

namespace HodgeAtoms

/-- If `S` is a localization of `R` at `M` and is a regular ring, and a prime `q` of `S`
contracts to `p0` in `R`, then the localization of `R` at `p0` is a regular local ring: it is
the localization of `S` at `q`. -/
private theorem isRegularLocalRing_atPrime_of_comap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {M : Submonoid R} [IsLocalization M S] [IsRegularRing S]
    (q : Ideal S) [q.IsPrime] (p0 : Ideal R) [p0.IsPrime]
    (hcomap : q.comap (algebraMap R S) = p0) :
    IsRegularLocalRing (Localization.AtPrime p0) := by
  have htower : IsLocalization.AtPrime (Localization.AtPrime q)
      (q.comap (algebraMap R S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime q) q
  have htower2 : IsLocalization.AtPrime (Localization.AtPrime q) p0 := by
    convert htower using 2
    exact hcomap.symm
  have := htower2
  have : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p0.primeCompl (Localization.AtPrime p0)
      (Localization.AtPrime q)).toRingEquiv.symm

/-- If the localization at a prime of the complex monoid algebra of the dual semigroup of a
toric cone is regular, and the prime contains exactly the monomials that are not part of a unit
of the semigroup, then the cone is regular. The proof: the monomial prime `P₀` spanned by the
non-unit monomials localizes to a regular local ring; the classes of the monomials of atoms of
the dual semigroup modulo its units are linearly independent in its cotangent space, and the
dimension bound `height P₀ ≤ rank M - rank Sˣ` forces the atoms to be a basis of `M / Sˣ`,
whence the dual basis of `N` extends the primitive ray generators. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.regular_cone"]
theorem isRegularCone_of_isRegularLocalRing {N V : Type} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : TauCeti.Toric.IsToricCone i σ)
    (p : Ideal (TauCeti.Toric.affineCoordinateRing hi σ)) [p.IsPrime]
    (hp : ∀ m : TauCeti.Toric.dualSemigroup hi σ,
      MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) ∈ p ↔
        -m.1 ∉ TauCeti.Toric.dualSemigroup hi σ)
    (h : IsRegularLocalRing (Localization.AtPrime p)) :
    TauCeti.Toric.IsRegularCone i σ := by
  classical
  set S : AddSubmonoid (N →+ ℤ) := TauCeti.Toric.dualSemigroup hi σ with hSdef
  set U : AddSubgroup (N →+ ℤ) :=
    { carrier := {m | m ∈ S ∧ -m ∈ S}
      add_mem' := by
        intro a b ha hb
        exact ⟨S.add_mem ha.1 hb.1, by rw [neg_add]; exact S.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨S.zero_mem, by simp⟩
      neg_mem' := by
        intro a ha
        exact ⟨ha.2, by simpa using ha.1⟩ } with hUdef
  have hUmem : ∀ m : N →+ ℤ, m ∈ U ↔ m ∈ S ∧ -m ∈ S := fun _ ↦ Iff.rfl
  set P0 : Ideal (TauCeti.Toric.affineCoordinateRing hi σ) :=
    Ideal.span {x | ∃ s : S, s.1 ∉ U ∧
      x = MonoidAlgebra.single (Multiplicative.ofAdd s) (1 : ℂ)} with hP0def
  obtain ⟨gens, hgens⟩ := TauCeti.Toric.isLatticeRational_iff.mp hσ.rational
  have hfacebot : (⊥ : PointedCone ℝ V).IsFaceOf σ := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hx0 : x = 0 := by simpa using hx
      rw [hx0]
      exact zero_mem σ
    · intro x y a hx hy ha hxy
      have hxy0 : a • x + y = 0 := by simpa using hxy
      have hax : a • x ∈ σ := σ.smul_mem ha.le hx
      have hneg : -(a • x) ∈ σ := by
        have h2 : y = -(a • x) := eq_neg_of_add_eq_zero_left (add_comm (a • x) y ▸ hxy0)
        rw [← h2]
        exact hy
      by_contra hx0
      exact hσ.salient _ hax
        (smul_ne_zero (ne_of_gt ha) (fun h ↦ hx0 (h.symm ▸ zero_mem ⊥))) hneg
  have hσmem : ∀ g : gens, i g.1 ∈ σ := fun g ↦
    hgens ▸ PointedCone.subset_hull ⟨g.1, g.2, rfl⟩
  have hUadd : ∀ {a b : N →+ ℤ}, a ∈ S → b ∈ S → a + b ∈ U → a ∈ U ∧ b ∈ U := by
    intro a b ha hb hab
    have hab2 : -(a + b) ∈ S := ((hUmem _).mp hab).2
    refine ⟨(hUmem a).2 ⟨ha, ?_⟩, (hUmem b).2 ⟨hb, ?_⟩⟩
    · have h : -a = b + (-(a + b)) := by abel
      rw [h]
      exact S.add_mem hb hab2
    · have h : -b = a + (-(a + b)) := by abel
      rw [h]
      exact S.add_mem ha hab2
  let F0 : Multiplicative S → AddMonoidAlgebra ℂ U := fun s ↦
    if hs : (Multiplicative.toAdd s).1 ∈ U then
      AddMonoidAlgebra.single (⟨(Multiplicative.toAdd s).1, hs⟩ : U) 1
    else
      0
  have hF0 : ∀ s : Multiplicative S, F0 s =
      if hs : (Multiplicative.toAdd s).1 ∈ U then
        AddMonoidAlgebra.single (⟨(Multiplicative.toAdd s).1, hs⟩ : U) 1 else 0 := fun s ↦ rfl
  let F : Multiplicative S →* AddMonoidAlgebra ℂ U := by
    refine { toFun := F0, map_one' := ?_, map_mul' := ?_ }
    · rw [hF0]
      have h0 : (Multiplicative.toAdd (1 : Multiplicative S)).1 ∈ U := by
        rw [toAdd_one]
        exact zero_mem U
      simp only [dif_pos h0]
      rw [show (⟨(Multiplicative.toAdd (1 : Multiplicative S)).1, h0⟩ : U) = 0 from
        Subtype.ext rfl]
      rfl
    · intro x y
      simp only [hF0]
      by_cases hx : (Multiplicative.toAdd x).1 ∈ U <;>
        by_cases hy : (Multiplicative.toAdd y).1 ∈ U
      · have hxy : (Multiplicative.toAdd (x * y)).1 ∈ U := by
          rw [toAdd_mul]
          exact U.add_mem hx hy
        simp only [dif_pos hx, dif_pos hy, dif_pos hxy]
        simp only [AddMonoidAlgebra.single_mul_single, mul_one, toAdd_mul,
          AddSubmonoid.coe_add]
        exact congrArg (fun u : U ↦ AddMonoidAlgebra.single u 1) (Subtype.ext rfl)
      · have hxy : (Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1 ∉ U := fun h ↦
          hy ((hUadd (Multiplicative.toAdd x).2 (Multiplicative.toAdd y).2 h).2)
        simp [dif_pos hx, dif_neg hy, dif_neg hxy]
      · have hxy : (Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1 ∉ U := fun h ↦
          hx ((hUadd (Multiplicative.toAdd x).2 (Multiplicative.toAdd y).2 h).1)
        simp [dif_neg hx, dif_pos hy, dif_neg hxy]
      · have hxy : (Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1 ∉ U := fun h ↦
          hx ((hUadd (Multiplicative.toAdd x).2 (Multiplicative.toAdd y).2 h).1)
        simp [dif_neg hx, dif_neg hy, dif_neg hxy]
  have hF : ∀ s : Multiplicative S, F s =
      if hs : (Multiplicative.toAdd s).1 ∈ U then
        AddMonoidAlgebra.single ⟨(Multiplicative.toAdd s).1, hs⟩ 1 else 0 := fun s ↦ rfl
  let ψ : TauCeti.Toric.affineCoordinateRing hi σ →ₐ[ℂ] AddMonoidAlgebra ℂ U :=
    MonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ U) (Multiplicative S) F
  have hψsingle : ∀ (s : Multiplicative S) (c : ℂ),
      ψ (MonoidAlgebra.single s c) = c • F s := fun s c ↦ by
    show MonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ U) (Multiplicative S) F
      (MonoidAlgebra.single s c) = c • F s
    rw [MonoidAlgebra.lift_apply]
    simp
  let G0 : Multiplicative U → (TauCeti.Toric.affineCoordinateRing hi σ ⧸ P0) := fun u ↦
    Ideal.Quotient.mk P0 (MonoidAlgebra.single (Multiplicative.ofAdd (⟨(Multiplicative.toAdd u).1,
      ((hUmem _).mp (Multiplicative.toAdd u).2).1⟩ : S)) 1)
  have hG0 : ∀ u : Multiplicative U, G0 u = Ideal.Quotient.mk P0
      (MonoidAlgebra.single (Multiplicative.ofAdd (⟨(Multiplicative.toAdd u).1,
        ((hUmem _).mp (Multiplicative.toAdd u).2).1⟩ : S)) 1) := fun u ↦ rfl
  let G : Multiplicative U →* (TauCeti.Toric.affineCoordinateRing hi σ ⧸ P0) := by
    refine { toFun := G0, map_one' := ?_, map_mul' := ?_ }
    · simp only [hG0]
      have hidx : (⟨(Multiplicative.toAdd (1 : Multiplicative U)).1,
          ((hUmem _).mp (Multiplicative.toAdd (1 : Multiplicative U)).2).1⟩ : S) = 0 :=
        Subtype.ext rfl
      simp only [hidx]
      exact map_one _
    · intro x y
      simp only [hG0]
      have hidx : (⟨(Multiplicative.toAdd (x * y)).1,
            ((hUmem _).mp (Multiplicative.toAdd (x * y)).2).1⟩ : S) =
          ⟨(Multiplicative.toAdd x).1, ((hUmem _).mp (Multiplicative.toAdd x).2).1⟩ +
          ⟨(Multiplicative.toAdd y).1, ((hUmem _).mp (Multiplicative.toAdd y).2).1⟩ :=
        Subtype.ext rfl
      rw [hidx, ofAdd_add, ← map_mul (Ideal.Quotient.mk P0),
        MonoidAlgebra.single_mul_single]
      simp
  have hG : ∀ u : Multiplicative U, G u = Ideal.Quotient.mk P0
      (MonoidAlgebra.single (Multiplicative.ofAdd ⟨(Multiplicative.toAdd u).1,
        ((hUmem _).mp (Multiplicative.toAdd u).2).1⟩) 1) := fun u ↦ rfl
  let e' : AddMonoidAlgebra ℂ U →ₐ[ℂ] (TauCeti.Toric.affineCoordinateRing hi σ ⧸ P0) :=
    AddMonoidAlgebra.lift ℂ (TauCeti.Toric.affineCoordinateRing hi σ ⧸ P0) U G
  have he'single : ∀ (u : U) (c : ℂ), e' (AddMonoidAlgebra.single u c) =
      c • G (Multiplicative.ofAdd u) := fun u c ↦ by
    show AddMonoidAlgebra.lift ℂ (TauCeti.Toric.affineCoordinateRing hi σ ⧸ P0) U G
      (AddMonoidAlgebra.single u c) = c • G (Multiplicative.ofAdd u)
    rw [AddMonoidAlgebra.lift_apply]
    simp
  have hπe' : e'.comp ψ = Ideal.Quotient.mkₐ ℂ P0 := by
    apply MonoidAlgebra.algHom_ext
    · intro s
      simp only [AlgHom.comp_apply]
      rw [hψsingle s 1, one_smul, hF s]
      by_cases hs : (Multiplicative.toAdd s).1 ∈ U
      · rw [dif_pos hs, he'single]
        simp only [one_smul]
        rw [hG]
        have hidx2 : (⟨(Multiplicative.toAdd
              (Multiplicative.ofAdd (⟨(Multiplicative.toAdd s).1, hs⟩ : U))).1,
              ((hUmem _).mp (Multiplicative.toAdd
                (Multiplicative.ofAdd (⟨(Multiplicative.toAdd s).1, hs⟩ : U))).2).1⟩ : S) =
            Multiplicative.toAdd s := Subtype.ext rfl
        rw [hidx2, ofAdd_toAdd]
        rfl
      · rw [dif_neg hs, map_zero]
        have hmem : MonoidAlgebra.single s (1 : ℂ) ∈ P0 := by
          rw [hP0def]
          apply Ideal.subset_span
          exact ⟨Multiplicative.toAdd s, hs, by rw [ofAdd_toAdd]⟩
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hmem).symm
    · ext r <;> simp [AlgHom.commutes]
  have hleker : P0 ≤ RingHom.ker ψ.toRingHom := by
    rw [hP0def, Ideal.span_le]
    rintro x ⟨s, hsU, rfl⟩
    show ψ (MonoidAlgebra.single (Multiplicative.ofAdd s) 1) = 0
    rw [hψsingle, one_smul, hF]
    simp only [toAdd_ofAdd]
    rw [dif_neg hsU]
  let ψbar : (TauCeti.Toric.affineCoordinateRing hi σ ⧸ P0) →ₐ[ℂ]
      AddMonoidAlgebra ℂ U :=
    Ideal.Quotient.liftₐ P0 ψ hleker
  have hbarmk : ∀ x : TauCeti.Toric.affineCoordinateRing hi σ,
      ψbar (Ideal.Quotient.mk P0 x) = ψ x := fun x ↦ rfl
  have hψbare' : ψbar.comp e' = AlgHom.id ℂ (AddMonoidAlgebra ℂ U) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro u
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [he'single u 1, one_smul, hG (Multiplicative.ofAdd u), hbarmk, hψsingle]
      simp only [one_smul, hF, toAdd_ofAdd]
      rw [dif_pos u.2]
    · ext r <;> simp [AlgHom.commutes]
  have heψbar : e'.comp ψbar =
      AlgHom.id ℂ (TauCeti.Toric.affineCoordinateRing hi σ ⧸ P0) := by
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [hbarmk]
    exact AlgHom.congr_fun hπe' x
  have hquotEquiv : Nonempty ((TauCeti.Toric.affineCoordinateRing hi σ ⧸ P0) ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ U) :=
    ⟨AlgEquiv.ofAlgHom ψbar e' hψbare' heψbar⟩
  have hkerψ : RingHom.ker ψ.toRingHom = P0 := by
    ext x
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    constructor
    · intro hx
      have h1 : e' (ψ x) = 0 := by rw [hx, map_zero]
      have h2 : Ideal.Quotient.mkₐ ℂ P0 x = 0 := by
        rw [← AlgHom.congr_fun hπe' x]
        exact h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h2
    · intro hx
      have h1 : Ideal.Quotient.mkₐ ℂ P0 x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have h2 : e' (ψ x) = 0 := by
        have h3 := AlgHom.congr_fun hπe' x
        rw [← h1]
        exact h3
      have hinj : Function.Injective e' := by
        refine Function.LeftInverse.injective (g := ψbar) ?_
        intro t
        have h4 := AlgHom.congr_fun hψbare' t
        simpa using h4
      exact hinj (by rw [h2, map_zero])
  have hP0prime : P0.IsPrime := by
    rw [← hkerψ]
    exact RingHom.ker_isPrime _
  have : P0.IsPrime := hP0prime
  have hP0le : P0 ≤ p := by
    rw [hP0def, Ideal.span_le]
    rintro x ⟨s, hsU, rfl⟩
    exact (hp s).2 (fun hneg ↦ hsU ((hUmem s.1).2 ⟨s.2, hneg⟩))
  have hBreg : IsRegularLocalRing (Localization.AtPrime P0) := by
    have := h
    set P0p : Ideal (Localization.AtPrime p) :=
      P0.map (algebraMap (TauCeti.Toric.affineCoordinateRing hi σ)
        (Localization.AtPrime p)) with hP0pdef
    have : P0p.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime p hP0le
    have : IsRegularRing (Localization.AtPrime p) := inferInstance
    have hcomap : P0p.comap (algebraMap (TauCeti.Toric.affineCoordinateRing hi σ)
        (Localization.AtPrime p)) = P0 :=
      Ideal.under_map_of_isLocalizationAtPrime p hP0le
    exact isRegularLocalRing_atPrime_of_comap (M := p.primeCompl) P0p P0 hcomap
  have hSfg : S.FG := (AddMonoid.fg_iff_addSubmonoid_fg S).mp (hσ.fg_dualSemigroup hi)
  have hchoose : ∀ _g : gens, ∃ m ∈ S,
      σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m)) = ⊥ :=
    fun _ ↦ TauCeti.Toric.IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi
      hσ.rational hfacebot
  choose mof hmofS hmofcut using hchoose
  have hnn : ∀ g' g : gens, 0 ≤ mof g' g.1 := fun g' g ↦ by
    have h1 := (TauCeti.Toric.mem_dualSemigroup hi (mof g')).mp (hmofS g') (hσmem g)
    rw [hi.realCharacter_apply] at h1
    exact_mod_cast h1
  set s0 : N →+ ℤ := ∑ g : gens, mof g with hs0def
  have hs0S : s0 ∈ S := S.sum_mem fun g _ ↦ hmofS g
  have hs0apply : ∀ g : gens, s0 g.1 = ∑ g' : gens, mof g' g.1 := fun g ↦ by
    simp [hs0def]
  have htermpos : ∀ g : gens, i g.1 ≠ 0 → 0 < mof g g.1 := by
    intro g hg
    refine lt_of_le_of_ne (hnn g g) (fun h0 ↦ hg ?_)
    have hmem : i g.1 ∈ σ ⊓ PointedCone.ofSubmodule
        (LinearMap.ker (hi.realCharacter (mof g))) :=
      ⟨hσmem g, by
        show i g.1 ∈ LinearMap.ker (hi.realCharacter (mof g))
        rw [LinearMap.mem_ker, hi.realCharacter_apply, ← h0]
        simp⟩
    rw [hmofcut g] at hmem
    simpa using hmem
  have hs0nn : ∀ g : gens, 0 ≤ s0 g.1 := fun g ↦ by
    rw [hs0apply g]
    exact Finset.sum_nonneg fun g' _ ↦ hnn g' g
  have hshift : ∀ m : N →+ ℤ, ∃ Nn : ℕ, m + Nn • s0 ∈ S := by
    intro m
    refine ⟨∑ g : gens, (m g.1).natAbs + 1, ?_⟩
    rw [hSdef, hgens, TauCeti.Toric.mem_dualSemigroup_hull_image]
    intro g hg
    set gg : gens := ⟨g, hg⟩ with hgg
    have hvalue : (m + (∑ g' : gens, (m g'.1).natAbs + 1) • s0) g =
        m g + ((∑ g' : gens, (m g'.1).natAbs + 1 : ℕ) : ℤ) * s0 g := by
      simp
    rw [hvalue]
    rcases (hs0nn gg).eq_or_lt with h0 | hpos
    · have hg0 : g = 0 := by
        have hterm : mof gg g = 0 := by
          have hsum0 : ∑ g' : gens, mof g' g = 0 := by
            have h0' : s0 g = 0 := h0.symm
            rwa [hs0apply gg] at h0'
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ ↦ hnn g' gg)).mp
            hsum0 gg (Finset.mem_univ gg)
        have hmem : i g ∈ σ ⊓ PointedCone.ofSubmodule
            (LinearMap.ker (hi.realCharacter (mof gg))) :=
          ⟨hσmem gg, by
            show i g ∈ LinearMap.ker (hi.realCharacter (mof gg))
            rw [LinearMap.mem_ker, hi.realCharacter_apply, hterm]
            simp⟩
        rw [hmofcut gg] at hmem
        have hig0 : i g = 0 := by simpa using hmem
        exact hi.injective (by simpa using hig0)
      rw [hg0]
      simp
    · have hle1 : (m g).natAbs ≤ ∑ g' : gens, (m g'.1).natAbs :=
        Finset.single_le_sum (f := fun g' : gens ↦ (m g'.1).natAbs)
          (fun g' _ ↦ Nat.zero_le _) (Finset.mem_univ gg)
      have hNge : (m g).natAbs ≤ ∑ g' : gens, (m g'.1).natAbs + 1 := by omega
      have h2 : ((m g).natAbs : ℤ) ≤ ((∑ g' : gens, (m g'.1).natAbs + 1 : ℕ) : ℤ) := by
        exact_mod_cast hNge
      have h3 : -((m g).natAbs : ℤ) ≤ m g := by omega
      have hpos1 : (1 : ℤ) ≤ s0 g := hpos
      have hN0 : (0 : ℤ) ≤ ((∑ g' : gens, (m g'.1).natAbs + 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.zero_le _
      have hmul : ((∑ g' : gens, (m g'.1).natAbs + 1 : ℕ) : ℤ) * 1 ≤
          ((∑ g' : gens, (m g'.1).natAbs + 1 : ℕ) : ℤ) * s0 g :=
        mul_le_mul_of_nonneg_left hpos1 hN0
      rw [mul_one] at hmul
      linarith
  have hSgen : AddSubgroup.closure (S : Set (N →+ ℤ)) = ⊤ := by
    apply eq_top_iff.mpr
    intro m _
    obtain ⟨Nn, hNn⟩ := hshift m
    have hmem1 : m + Nn • s0 ∈ AddSubgroup.closure (S : Set (N →+ ℤ)) :=
      AddSubgroup.subset_closure hNn
    have hmem2 : Nn • s0 ∈ AddSubgroup.closure (S : Set (N →+ ℤ)) :=
      nsmul_mem (AddSubgroup.subset_closure hs0S) Nn
    have hmeq : m = (m + Nn • s0) - Nn • s0 := by rw [add_sub_cancel_right]
    rw [hmeq]
    exact sub_mem hmem1 hmem2
  have hdimA : ringKrullDim (TauCeti.Toric.affineCoordinateRing hi σ) =
      Module.finrank ℤ (N →+ ℤ) := by
    have h1 := hSfg.ringKrullDim_addMonoidAlgebra (k := ℂ)
    rw [hSgen, LinearEquiv.finrank_eq AddSubgroup.topEquiv.toIntLinearEquiv] at h1
    rwa [ringKrullDim_eq_of_ringEquiv
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ S).toRingEquiv] at h1
  have hdimQ0 : ringKrullDim (TauCeti.Toric.affineCoordinateRing hi σ ⧸ P0) =
      Module.finrank ℤ U := by
    obtain ⟨e⟩ := hquotEquiv
    have hMfg : AddGroup.FG (N →+ ℤ) := by
      have hfree := hi.free
      have hfin := hi.finite
      let b := Module.Free.chooseBasis ℤ N
      have hfg : AddMonoid.FG (N →+ ℤ) :=
        (isAddFG_congr ((addMonoidHomLequivInt ℤ).trans b.dualBasis.equivFun)).mpr
          inferInstance
      exact AddGroup.fg_iff_addMonoid_fg.1 hfg
    have : Module.Finite ℤ (N →+ ℤ) := Module.Finite.iff_addGroup_fg.2 hMfg
    have : Module.Finite ℤ U := by
      have hfinU : Module.Finite ℤ U.toIntSubmodule := inferInstance
      exact hfinU
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
    exact TauCeti.AddMonoidAlgebra.ringKrullDim_eq_finrank ℂ U
  have hheightle : ringKrullDim (Localization.AtPrime P0) + Module.finrank ℤ U ≤
      Module.finrank ℤ (N →+ ℤ) := by
    have h1 := Ideal.height_add_ringKrullDim_quotient_le
      (R := TauCeti.Toric.affineCoordinateRing hi σ) P0
    rw [hdimQ0, hdimA] at h1
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P0 (Localization.AtPrime P0)]
    exact h1
  have hMfg : AddGroup.FG (N →+ ℤ) := by
    have hfree := hi.free
    have hfin := hi.finite
    let b := Module.Free.chooseBasis ℤ N
    have hfg : AddMonoid.FG (N →+ ℤ) :=
      (isAddFG_congr ((addMonoidHomLequivInt ℤ).trans b.dualBasis.equivFun)).mpr
        inferInstance
    exact AddGroup.fg_iff_addMonoid_fg.1 hfg
  have : Module.Finite ℤ (N →+ ℤ) := Module.Finite.iff_addGroup_fg.2 hMfg
  have : Module.Finite ℤ U := by
    have hfinU : Module.Finite ℤ U.toIntSubmodule := inferInstance
    exact hfinU
  set φ : (N →+ ℤ) → ℤ := fun m ↦ ∑ g ∈ gens, m g with hφdef
  have hφadd : ∀ a b : N →+ ℤ, φ (a + b) = φ a + φ b := by
    intro a b
    simp [hφdef, Finset.sum_add_distrib]
  have hφnn : ∀ m ∈ S, 0 ≤ φ m := by
    intro m hm
    rw [hφdef]
    apply Finset.sum_nonneg
    intro g hg
    have h1 := (TauCeti.Toric.mem_dualSemigroup hi m).mp hm
      (hσmem ⟨g, hg⟩)
    rw [hi.realCharacter_apply] at h1
    exact_mod_cast h1
  have hφzero : ∀ m ∈ S, φ m = 0 → m ∈ U := by
    intro m hm hφm
    have hterm : ∀ g ∈ gens, m g = 0 := by
      have hnn' : ∀ g ∈ gens, 0 ≤ m g := fun g hg ↦ by
        have h1 := (TauCeti.Toric.mem_dualSemigroup hi m).mp hm
          (hσmem ⟨g, hg⟩)
        rw [hi.realCharacter_apply] at h1
        exact_mod_cast h1
      have hsum0 : ∑ g ∈ gens, m g = 0 := hφm
      exact fun g hg ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun g' hg' ↦ hnn' g' hg')).mp hsum0 g hg
    refine (hUmem m).2 ⟨hm, ?_⟩
    rw [hSdef, hgens, TauCeti.Toric.mem_dualSemigroup_hull_image]
    intro g hg
    simp [hterm g hg]
  have hφpos : ∀ m ∈ S, m ∉ U → 0 < φ m := by
    intro m hm hmU
    exact lt_of_le_of_ne (hφnn m hm) (fun h0 ↦ hmU (hφzero m hm h0.symm))
  have hφU : ∀ u ∈ U, φ u = 0 := by
    intro u hu
    have huS : u ∈ S := ((hUmem u).mp hu).1
    have hnuS : -u ∈ S := ((hUmem u).mp hu).2
    have h1 : φ u + φ (-u) = 0 := by
      rw [← hφadd u (-u)]
      simp [hφdef]
    have h2 := hφnn u huS
    have h3 := hφnn (-u) hnuS
    linarith
  set Atoms : Set (N →+ ℤ) := {s | s ∈ S ∧ s ∉ U ∧ ∀ a b : N →+ ℤ, a ∈ S → b ∈ S →
    (∃ u ∈ U, a + b = s + u) → a ∈ U ∨ b ∈ U} with hAtomsdef
  have hAtomsmem : ∀ s : N →+ ℤ, s ∈ Atoms ↔ s ∈ S ∧ s ∉ U ∧
      ∀ a b : N →+ ℤ, a ∈ S → b ∈ S → (∃ u ∈ U, a + b = s + u) → a ∈ U ∨ b ∈ U :=
    fun s ↦ Iff.rfl
  have hfactor : ∀ s ∈ S, ∃ u ∈ U, ∃ c : Atoms →₀ ℕ, s = u + c.sum (fun a n ↦ n • a.1) := by
    have key : ∀ n : ℕ, ∀ s ∈ S, (φ s).toNat = n →
        ∃ u ∈ U, ∃ c : Atoms →₀ ℕ, s = u + c.sum (fun a n ↦ n • a.1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hs hn
        by_cases hsU : s ∈ U
        · exact ⟨s, hsU, 0, by simp⟩
        · by_cases hatom : ∀ a b : N →+ ℤ, a ∈ S → b ∈ S →
              (∃ u ∈ U, a + b = s + u) → a ∈ U ∨ b ∈ U
          · refine ⟨0, zero_mem U, Finsupp.single ⟨s, hs, hsU, hatom⟩ 1, ?_⟩
            simp
          · push_neg at hatom
            obtain ⟨a, b, haS, hbS, hex, haU, hbU⟩ := hatom
            obtain ⟨u, huU, hab⟩ := hex
            have hφs : φ a + φ b = φ s := by
              have h1 : φ (a + b) = φ s + φ u := by
                rw [hab]
                exact hφadd s u
              rw [hφadd a b, hφU u huU, add_zero] at h1
              exact h1
            have hposa : 0 < φ a := hφpos a haS haU
            have hposb : 0 < φ b := hφpos b hbS hbU
            have hφa : (φ a).toNat < n := by
              have hlt : φ a < φ s := by linarith
              have hnn2 := hφnn a haS
              omega
            have hφb : (φ b).toNat < n := by
              have hlt : φ b < φ s := by linarith
              have hnn2 := hφnn b hbS
              omega
            obtain ⟨ua, hua, ca, hca⟩ := ih (φ a).toNat hφa a haS rfl
            obtain ⟨ub, hub, cb, hcb⟩ := ih (φ b).toNat hφb b hbS rfl
            have hs_eq : s = a + b - u := by rw [hab, add_sub_cancel_right]
            have hsumadd : (ca + cb).sum (fun a n ↦ n • a.1) =
                ca.sum (fun a n ↦ n • a.1) + cb.sum (fun a n ↦ n • a.1) := by
              apply Finsupp.sum_add_index
              · intro a
                simp
              · intro a m n k
                rw [add_nsmul]
            refine ⟨ua + ub - u, U.sub_mem (U.add_mem hua hub) huU, ca + cb, ?_⟩
            rw [hs_eq, hca, hcb, hsumadd]
            abel
    intro s hs
    exact key (φ s).toNat s hs rfl
  set E : AddMonoidAlgebra ℂ S ≃ₐ[ℂ] TauCeti.Toric.affineCoordinateRing hi σ :=
    AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ S with hEdef
  set P0add : Ideal (AddMonoidAlgebra ℂ S) :=
    Ideal.span {y | ∃ s : S, s.1 ∉ U ∧ y = AddMonoidAlgebra.single s 1} with hP0adddef
  have hP0addspan : P0add =
      Ideal.span (AddMonoidAlgebra.of' ℂ S '' {s : S | s.1 ∉ U}) := by
    rw [hP0adddef]
    congr 1
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by rw [AddMonoidAlgebra.of'_apply]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by rw [AddMonoidAlgebra.of'_apply]⟩
  have hP0eq : P0 = P0add.map
      (E.toRingEquiv : AddMonoidAlgebra ℂ S →+* TauCeti.Toric.affineCoordinateRing hi σ) := by
    rw [hP0def, hP0adddef, Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨AddMonoidAlgebra.single s 1, ⟨s, hs, rfl⟩, ?_⟩
      simp [hEdef]
    · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      simp [hEdef]
  set D2 : Set S := {s | ∃ a b : S, a.1 ∉ U ∧ b.1 ∉ U ∧ a + b = s} with hD2def
  have hD2up : ∀ d m : S, m ∈ D2 → d + m ∈ D2 := by
    intro d m hm
    obtain ⟨a, b, haU, hbU, hab⟩ := hm
    refine ⟨a, b + d, haU, ?_, ?_⟩
    · exact fun h ↦ hbU ((hUadd b.2 d.2 h).1)
    · rw [← add_assoc, hab]
      exact add_comm m d
  have hP0addsq : P0add ^ 2 = Ideal.span (AddMonoidAlgebra.of' ℂ S '' D2) := by
    rw [pow_two, hP0addspan, Ideal.span_mul_span]
    congr 1
    ext y
    simp only [Set.mem_mul, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, b, ha, hb, rfl⟩, by simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one]⟩
    · rintro ⟨s, ⟨a, b, ha, hb, rfl⟩, rfl⟩
      exact ⟨AddMonoidAlgebra.of' ℂ S a, ⟨a, ha, rfl⟩,
        AddMonoidAlgebra.of' ℂ S b, ⟨b, hb, rfl⟩,
        by simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one]⟩
  have hcoeffE : ∀ (x : TauCeti.Toric.affineCoordinateRing hi σ) (s : S),
      (E.symm x).coeff s = x.coeff (Multiplicative.ofAdd s) := by
    intro x s
    simp only [hEdef, AddMonoidAlgebra.coeff_toMultiplicativeAlgEquiv_symm_apply,
      Finsupp.mapDomain_equiv_apply]
    rfl
  have hDup : ∀ d m : S, m ∈ {s : S | s.1 ∉ U} → d + m ∈ {s : S | s.1 ∉ U} := by
    intro d m hm hmem
    exact hm ((hUadd m.2 d.2 (by rw [add_comm]; exact hmem)).1)
  have hmemP0 : ∀ x : TauCeti.Toric.affineCoordinateRing hi σ, x ∈ P0 ↔
      ∀ s : S, s.1 ∈ U → x.coeff (Multiplicative.ofAdd s) = 0 := by
    intro x
    have h1 : x ∈ P0 ↔ E.symm x ∈ P0add := by
      rw [hP0eq, Ideal.map_comap_of_equiv E.toRingEquiv]
      exact Iff.rfl
    rw [h1, hP0addspan, AddMonoidAlgebra.mem_ideal_span_of'_image_iff hDup]
    constructor
    · intro h s hs
      rw [← hcoeffE x s]
      exact h s (fun hmem ↦ hmem hs)
    · intro h s hs
      rw [hcoeffE]
      exact h s (not_not.mp hs)
  have hmemP0sq : ∀ x : TauCeti.Toric.affineCoordinateRing hi σ, x ∈ P0 ^ 2 ↔
      ∀ s : S, s ∉ D2 → x.coeff (Multiplicative.ofAdd s) = 0 := by
    intro x
    have h1 : x ∈ P0 ^ 2 ↔ E.symm x ∈ P0add ^ 2 := by
      rw [hP0eq, ← Ideal.map_pow, Ideal.map_comap_of_equiv E.toRingEquiv]
      exact Iff.rfl
    rw [h1, hP0addsq, AddMonoidAlgebra.mem_ideal_span_of'_image_iff hD2up]
    constructor
    · intro h s hs
      rw [← hcoeffE x s]
      exact h s hs
    · intro h s hs
      rw [hcoeffE]
      exact h s hs
  have hψcoeff : ∀ (x : TauCeti.Toric.affineCoordinateRing hi σ) (u : U),
      (ψ x).coeff u = ∑ a ∈ x.coeff.support,
        if (Multiplicative.toAdd a).1 = u.1 then x.coeff a else 0 := by
    intro x u
    have hψx : ψ x = x.coeff.sum (fun a c ↦ c • F a) := by
      show MonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ U) (Multiplicative S) F x = _
      rw [MonoidAlgebra.lift_apply]
    rw [hψx]
    simp [hF, apply_dite, AddMonoidAlgebra.coeff_single, Finsupp.sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hcu : (Multiplicative.toAdd c).1 = u.1
    · have hmem : (Multiplicative.toAdd c).1 ∈ U := hcu.symm ▸ u.2
      have hsub : u = ⟨(Multiplicative.toAdd c).1, hmem⟩ := Subtype.ext hcu.symm
      rw [dif_pos hmem, Finsupp.single_apply, if_pos hsub.symm, if_pos hcu]
    · by_cases hmem : (Multiplicative.toAdd c).1 ∈ U
      · rw [dif_pos hmem]
        simp [Finsupp.single_apply, Subtype.ext_iff, hcu]
      · rw [dif_neg hmem]
        simp [hcu]
  have hψcoeffX_ne : ∀ x y : TauCeti.Toric.affineCoordinateRing hi σ, x ∉ P0 → y ∉ P0 →
      ∃ u : U, (∑ a ∈ x.coeff.support, ∑ w ∈ y.coeff.support,
        if (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 = u.1 then
          x.coeff a * y.coeff w else 0) ≠ 0 := by
    intro x y hx hy
    have hψx : ψ x ≠ 0 := fun h0 ↦ hx (hkerψ.symm ▸ (show x ∈ RingHom.ker ψ.toRingHom from h0))
    have hψy : ψ y ≠ 0 := fun h0 ↦ hy (hkerψ.symm ▸ (show y ∈ RingHom.ker ψ.toRingHom from h0))
    obtain ⟨u, hu⟩ : ∃ u : U, (ψ x * ψ y).coeff u ≠ 0 := by
      by_contra h
      push_neg at h
      have h0 : ψ x * ψ y = 0 := by
        ext u
        simp [h u]
      exact mul_ne_zero hψx hψy h0
    refine ⟨u, ?_⟩
    have hexpand : ∀ p q : U, (if p + q = u then (ψ x).coeff p * (ψ y).coeff q else 0) =
        ∑ a ∈ x.coeff.support, ∑ w ∈ y.coeff.support,
          if (Multiplicative.toAdd a).1 = p.1 ∧ (Multiplicative.toAdd w).1 = q.1 ∧
            p + q = u then x.coeff a * y.coeff w else 0 := by
      intro p q
      rw [hψcoeff, hψcoeff]
      by_cases hpq : p + q = u
      · rw [if_pos hpq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro w _
        by_cases ha : (Multiplicative.toAdd a).1 = p.1 <;>
          by_cases hw : (Multiplicative.toAdd w).1 = q.1 <;> simp [ha, hw, hpq]
      · rw [if_neg hpq]
        symm
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro w _
        simp [hpq]
    have heq : (ψ x * ψ y).coeff u =
        ∑ a ∈ x.coeff.support, ∑ w ∈ y.coeff.support,
          if (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 = u.1 then
            x.coeff a * y.coeff w else 0 := by
      calc (ψ x * ψ y).coeff u
          = ∑ p ∈ (ψ x).coeff.support, ∑ q ∈ (ψ y).coeff.support,
              ∑ a ∈ x.coeff.support, ∑ w ∈ y.coeff.support,
                if (Multiplicative.toAdd a).1 = p.1 ∧ (Multiplicative.toAdd w).1 = q.1 ∧
                  p + q = u then x.coeff a * y.coeff w else 0 := by
            rw [AddMonoidAlgebra.coeff_mul]
            simp only [Finsupp.sum]
            apply Finset.sum_congr rfl
            intro p _
            apply Finset.sum_congr rfl
            intro q _
            exact hexpand p q
        _ = ∑ a ∈ x.coeff.support, ∑ p ∈ (ψ x).coeff.support,
              ∑ q ∈ (ψ y).coeff.support, ∑ w ∈ y.coeff.support,
                if (Multiplicative.toAdd a).1 = p.1 ∧ (Multiplicative.toAdd w).1 = q.1 ∧
                  p + q = u then x.coeff a * y.coeff w else 0 := by
            rw [Finset.sum_congr rfl (fun p _ ↦ Finset.sum_comm)]
            exact Finset.sum_comm
        _ = ∑ a ∈ x.coeff.support, ∑ w ∈ y.coeff.support,
              ∑ p ∈ (ψ x).coeff.support, ∑ q ∈ (ψ y).coeff.support,
                if (Multiplicative.toAdd a).1 = p.1 ∧ (Multiplicative.toAdd w).1 = q.1 ∧
                  p + q = u then x.coeff a * y.coeff w else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_congr rfl (fun p _ ↦ Finset.sum_comm)]
            exact Finset.sum_comm
        _ = ∑ a ∈ x.coeff.support, ∑ w ∈ y.coeff.support,
              if (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 = u.1 then
                x.coeff a * y.coeff w else 0 := by
            refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun w hw ↦ ?_
            by_cases hcond : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 = u.1
            · rw [if_pos hcond]
              have hsumU : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 ∈ U :=
                hcond.symm ▸ u.2
              have haU : (Multiplicative.toAdd a).1 ∈ U :=
                (hUadd (Multiplicative.toAdd a).2 (Multiplicative.toAdd w).2 hsumU).1
              have hwU : (Multiplicative.toAdd w).1 ∈ U :=
                (hUadd (Multiplicative.toAdd a).2 (Multiplicative.toAdd w).2 hsumU).2
              have hp0 : (⟨(Multiplicative.toAdd a).1, haU⟩ : U) ∈ (ψ x).coeff.support := by
                rw [Finsupp.mem_support_iff, hψcoeff]
                rw [Finset.sum_eq_single_of_mem a ha]
                · simpa using Finsupp.mem_support_iff.mp ha
                · intro a' _ haa'
                  by_cases h1 : (Multiplicative.toAdd a').1 =
                      (⟨(Multiplicative.toAdd a).1, haU⟩ : U).1
                  · exfalso
                    apply haa'
                    have h2 : Multiplicative.toAdd a' = Multiplicative.toAdd a :=
                      Subtype.ext h1
                    have h3 := congrArg Multiplicative.ofAdd h2
                    rwa [ofAdd_toAdd, ofAdd_toAdd] at h3
                  · simp [h1]
              have hq0 : (⟨(Multiplicative.toAdd w).1, hwU⟩ : U) ∈ (ψ y).coeff.support := by
                rw [Finsupp.mem_support_iff, hψcoeff]
                rw [Finset.sum_eq_single_of_mem w hw]
                · simpa using Finsupp.mem_support_iff.mp hw
                · intro w' _ hww'
                  by_cases h1 : (Multiplicative.toAdd w').1 =
                      (⟨(Multiplicative.toAdd w).1, hwU⟩ : U).1
                  · exfalso
                    apply hww'
                    have h2 : Multiplicative.toAdd w' = Multiplicative.toAdd w :=
                      Subtype.ext h1
                    have h3 := congrArg Multiplicative.ofAdd h2
                    rwa [ofAdd_toAdd, ofAdd_toAdd] at h3
                  · simp [h1]
              have hpq : (⟨(Multiplicative.toAdd a).1, haU⟩ : U) +
                  ⟨(Multiplicative.toAdd w).1, hwU⟩ = u := Subtype.ext hcond
              rw [Finset.sum_eq_single_of_mem _ hp0]
              · rw [Finset.sum_eq_single_of_mem _ hq0]
                · simp [hpq]
                · intro q _ hq
                  by_cases h1 : (Multiplicative.toAdd w).1 = q.1
                  · exfalso
                    exact hq (Subtype.ext h1.symm)
                  · simp [h1]
              · intro p _ hp
                apply Finset.sum_eq_zero
                intro q _
                by_cases h1 : (Multiplicative.toAdd a).1 = p.1
                · exfalso
                  exact hp (Subtype.ext h1.symm)
                · simp [h1]
            · rw [if_neg hcond]
              apply Finset.sum_eq_zero
              intro p _
              apply Finset.sum_eq_zero
              intro q _
              by_cases h1 : (Multiplicative.toAdd a).1 = p.1 ∧
                  (Multiplicative.toAdd w).1 = q.1 ∧ p + q = u
              · exfalso
                apply hcond
                calc (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1
                    = p.1 + q.1 := by rw [h1.1, h1.2.1]
                  _ = u.1 := congrArg Subtype.val h1.2.2
              · simp [h1]
    rwa [heq] at hu
  have hcoeffX : ∀ (t α : TauCeti.Toric.affineCoordinateRing hi σ) (r e : S),
      (t * (α * MonoidAlgebra.single (Multiplicative.ofAdd r) 1)).coeff
          (Multiplicative.ofAdd e) =
        ∑ a ∈ t.coeff.support, ∑ w ∈ α.coeff.support,
          if (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 + r.1 = e.1 then
            t.coeff a * α.coeff w else 0 := by
    intro t α r e
    have hsingle : ∀ b : Multiplicative S,
        (α * MonoidAlgebra.single (Multiplicative.ofAdd r) 1).coeff b =
          ∑ w ∈ α.coeff.support, if w * Multiplicative.ofAdd r = b then α.coeff w else 0 := by
      intro b
      simp [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single, Finsupp.sum]
    rw [MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hper : ∀ b : Multiplicative S,
        (if a * b = Multiplicative.ofAdd e then
            t.coeff a * (α * MonoidAlgebra.single (Multiplicative.ofAdd r) 1).coeff b else 0) =
          ∑ w ∈ α.coeff.support,
            if a * b = Multiplicative.ofAdd e ∧ w * Multiplicative.ofAdd r = b then
              t.coeff a * α.coeff w else 0 := by
      intro b
      rw [hsingle b]
      by_cases hb : a * b = Multiplicative.ofAdd e
      · rw [if_pos hb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : w * Multiplicative.ofAdd r = b <;> simp [hb, hw]
      · rw [if_neg hb]
        symm
        apply Finset.sum_eq_zero
        intro w _
        simp [hb]
    refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ hper b) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    by_cases hcond : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 + r.1 = e.1
    · rw [if_pos hcond]
      have hb0 : w * Multiplicative.ofAdd r ∈
          (α * MonoidAlgebra.single (Multiplicative.ofAdd r) 1).coeff.support := by
        rw [Finsupp.mem_support_iff, hsingle]
        rw [Finset.sum_eq_single_of_mem w hw]
        · rw [if_pos rfl]
          exact Finsupp.mem_support_iff.mp hw
        · intro w' _ hww'
          by_cases h1 : w' * Multiplicative.ofAdd r = w * Multiplicative.ofAdd r
          · exfalso
            exact hww' (mul_right_cancel h1)
          · simp [h1]
      have hcond2 : a * (w * Multiplicative.ofAdd r) = Multiplicative.ofAdd e := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_mul, toAdd_ofAdd]
        exact Subtype.ext (by simpa [AddSubmonoid.coe_add, add_assoc] using hcond)
      rw [Finset.sum_eq_single_of_mem _ hb0]
      · simp [hcond2]
      · intro b _ hb
        by_cases h1 : a * b = Multiplicative.ofAdd e ∧ w * Multiplicative.ofAdd r = b
        · exfalso
          exact hb h1.2.symm
        · simp [h1]
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro b _
      by_cases h1 : a * b = Multiplicative.ofAdd e ∧ w * Multiplicative.ofAdd r = b
      · exfalso
        apply hcond
        have h2 : Multiplicative.toAdd (a * (w * Multiplicative.ofAdd r)) =
            Multiplicative.toAdd (Multiplicative.ofAdd e) :=
          congrArg _ ((congrArg (a * ·) h1.2).trans h1.1)
        have h3 : ((Multiplicative.toAdd a + (Multiplicative.toAdd w + r) : S) :
            N →+ ℤ) = e.1 := by
          have h4 := congrArg Subtype.val h2
          simpa only [toAdd_mul, toAdd_ofAdd, AddSubmonoid.coe_add] using h4
        simpa only [AddSubmonoid.coe_add, add_assoc] using h3
      · simp [h1]
  set Qsub := (N →+ ℤ) ⧸ U.toIntSubmodule with hQdef
  have hmk_eq : ∀ a b : N →+ ℤ, (Submodule.Quotient.mk a : Qsub) =
      Submodule.Quotient.mk b ↔ a - b ∈ U := by
    intro a b
    rw [Submodule.Quotient.eq]
    exact Iff.rfl
  set B := Localization.AtPrime P0 with hBdef
  have hlinindep : ∀ (F : Finset (N →+ ℤ)) (hF : ∀ s ∈ F, s ∈ Atoms)
      (hFclass : ∀ s ∈ F, ∀ t ∈ F, s ≠ t →
        (Submodule.Quotient.mk s : Qsub) ≠ Submodule.Quotient.mk t),
      LinearIndependent (IsLocalRing.ResidueField B)
        (fun s : F ↦ (IsLocalRing.maximalIdeal B).toCotangent
          ⟨algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (MonoidAlgebra.single (Multiplicative.ofAdd
              ⟨s.1, ((hAtomsmem s.1).mp (hF s.1 s.2)).1⟩) 1), by
            rw [← Localization.AtPrime.map_eq_maximalIdeal]
            apply Ideal.mem_map_of_mem
            rw [hP0def]
            apply Ideal.subset_span
            exact ⟨⟨s.1, ((hAtomsmem s.1).mp (hF s.1 s.2)).1⟩,
              ((hAtomsmem s.1).mp (hF s.1 s.2)).2.1, rfl⟩⟩) := by
    intro F hF hFclass
    rw [linearIndependent_iff']
    intro s g hg s0 hs0
    by_contra hs0ne
    have hmem : ∀ i : F, algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (MonoidAlgebra.single (Multiplicative.ofAdd
        (⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S)) 1) ∈ IsLocalRing.maximalIdeal B :=
      fun i ↦ by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        apply Ideal.mem_map_of_mem
        rw [hP0def]
        apply Ideal.subset_span
        exact ⟨(⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S),
          ((hAtomsmem i.1).mp (hF i.1 i.2)).2.1, rfl⟩
    have hlift : ∀ i : F, ∃ b : B, Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b = g i :=
      fun i ↦ Ideal.Quotient.mk_surjective (g i)
    choose b hb using hlift
    have hrel : (∑ i ∈ s, b i * algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (MonoidAlgebra.single (Multiplicative.ofAdd
        (⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S)) 1)) ∈
        (IsLocalRing.maximalIdeal B) ^ 2 := by
      have h1 : (IsLocalRing.maximalIdeal B).toCotangent
          (∑ i ∈ s, b i • ⟨algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S)) 1), hmem i⟩) = 0 := by
        rw [map_sum, ← hg]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Stacks.toCotangent_smul_residue,
          show IsLocalRing.residue B (b i) = g i from hb i]
      have h2 := (Ideal.toCotangent_eq_zero _ _).mp h1
      simpa using h2
    have hsurj : ∀ i : F, ∃ (p : TauCeti.Toric.affineCoordinateRing hi σ)
        (d : P0.primeCompl), b i * algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B d.1 = algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B p := by
      intro i
      obtain ⟨⟨p, d⟩, hpd⟩ := IsLocalization.surj (M := P0.primeCompl) (b i)
      exact ⟨p, d, hpd⟩
    choose num den hnumden using hsurj
    set Dd : TauCeti.Toric.affineCoordinateRing hi σ :=
      ∏ i ∈ s, (den i).1 with hDddef
    set α : F → TauCeti.Toric.affineCoordinateRing hi σ :=
      fun i ↦ num i * ∏ j ∈ s.erase i, (den j).1 with hαdef
    have hαeq : ∀ i ∈ s, algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (α i) = b i * algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B Dd := by
      intro i his
      calc algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (α i)
          = algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (num i) * ∏ j ∈ s.erase i, algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (den j).1 := by
            simp [hαdef, map_prod]
        _ = (b i * algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (den i).1) *
            ∏ j ∈ s.erase i, algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (den j).1 := by
            rw [hnumden i]
        _ = b i * algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B Dd := by
            rw [hDddef, map_prod, ← Finset.mul_prod_erase _ _ his, mul_assoc]
    have hnum0 : num s0 ∉ P0 := by
      intro hnum
      have hmem1 : algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (num s0) ∈ IsLocalRing.maximalIdeal B := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hnum
      rw [← hnumden s0] at hmem1
      obtain ⟨u, hu⟩ := IsLocalization.map_units B (den s0)
      have hmem2 : b s0 ∈ IsLocalRing.maximalIdeal B := by
        have h3 : (b s0 * algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (den s0).1) * (↑u⁻¹ : B) ∈
            IsLocalRing.maximalIdeal B := Ideal.mul_mem_right _ _ hmem1
        simpa [← hu, mul_assoc] using h3
      apply hs0ne
      rw [← hb s0]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem2
    have hαs0 : α s0 ∉ P0 := by
      have hprod0 : (∏ j ∈ s.erase s0, (den j).1) ∉ P0 :=
        Submonoid.prod_mem P0.primeCompl fun j _ ↦ (den j).2
      exact fun h ↦ (hP0prime.mem_or_mem h).elim hnum0 hprod0
    set X0 : TauCeti.Toric.affineCoordinateRing hi σ :=
      ∑ i ∈ s, α i * MonoidAlgebra.single (Multiplicative.ofAdd
        (⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S)) 1 with hX0def
    have hmax2 : (IsLocalRing.maximalIdeal B) ^ 2 =
        (P0 ^ 2).map (algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    have hXmem : algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B X0 ∈ (P0 ^ 2).map (algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B) := by
      have hsum : algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B X0 = algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B Dd *
          ∑ i ∈ s, b i * algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B (MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S)) 1) := by
        rw [hX0def, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, hαeq i hi]
        ring
      rw [hsum, ← hmax2]
      exact Ideal.mul_mem_left _ _ hrel
    obtain ⟨T, hT, hTX⟩ : ∃ t ∈ P0.primeCompl, t * X0 ∈ P0 ^ 2 := by
      obtain ⟨x, hqt⟩ :=
        (IsLocalization.mem_map_algebraMap_iff P0.primeCompl B).mp hXmem
      set q := x.1.1 with hqdef
      set t := x.2.1 with htdef
      have hq : q ∈ P0 ^ 2 := x.1.2
      have ht : t ∈ P0.primeCompl := x.2.2
      have hinj : Function.Injective
          (algebraMap (TauCeti.Toric.affineCoordinateRing hi σ) B) :=
        IsLocalization.injective B (fun x (hx : x ∈ P0.primeCompl) ↦
          mem_nonZeroDivisors_iff_ne_zero.mpr
            (fun hx0 ↦ hx (by rw [hx0]; exact zero_mem P0)))
      have hqq : t * X0 = q := hinj (by rw [map_mul, mul_comm]; exact hqt)
      exact ⟨t, ht, hqq.symm ▸ hq⟩
    obtain ⟨u, hu⟩ := hψcoeffX_ne T (α s0) hT hαs0
    set e : S := ⟨s0.1 + u.1, S.add_mem ((hAtomsmem s0.1).mp (hF s0.1 s0.2)).1
      ((hUmem u.1).mp u.2).1⟩ with hedef
    have hatomX : ∀ x y : N →+ ℤ, x ∈ S → y ∈ S → x + y = s0.1 + u.1 →
        x ∈ U ∨ y ∈ U :=
      fun x y hx hy hxy ↦ ((hAtomsmem s0.1).mp (hF s0.1 s0.2)).2.2 x y hx hy
        ⟨u.1, u.2, hxy⟩
    have heD2 : e ∉ D2 := by
      intro hde
      obtain ⟨a, b, haU, hbU, hab⟩ := hde
      have hab' : a.1 + b.1 = s0.1 + u.1 := congrArg Subtype.val hab
      rcases hatomX a.1 b.1 a.2 b.2 hab' with h | h
      · exact haU h
      · exact hbU h
    have hcoeff0 : (T * X0).coeff (Multiplicative.ofAdd e) = 0 :=
      (hmemP0sq _).mp hTX e heD2
    have hcoeffX0 : (T * X0).coeff (Multiplicative.ofAdd e) =
        ∑ a ∈ T.coeff.support, ∑ w ∈ (α s0).coeff.support,
          if (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 = u.1 then
            T.coeff a * (α s0).coeff w else 0 := by
      have hexp : T * X0 = ∑ i ∈ s, T * (α i * MonoidAlgebra.single
          (Multiplicative.ofAdd (⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S)) 1) := by
        rw [hX0def, Finset.mul_sum]
      rw [hexp]
      have hcoeffsum : ∀ k : Multiplicative S,
          (∑ i ∈ s, T * (α i * MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S)) 1)).coeff k =
          ∑ i ∈ s, (T * (α i * MonoidAlgebra.single (Multiplicative.ofAdd
            (⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S)) 1)).coeff k := by
        intro k
        simp [MonoidAlgebra.coeff_sum]
      rw [hcoeffsum]
      rw [Finset.sum_congr rfl fun i _ ↦
        hcoeffX T (α i) (⟨i.1, ((hAtomsmem i.1).mp (hF i.1 i.2)).1⟩ : S) e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem s0 hs0]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hX : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 = u.1
        · have hcond' : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 + s0.1 =
              e.1 := by
            rw [hX, add_comm]
          exact (if_pos hcond').trans (if_pos hX).symm
        · have hcond' : ¬((Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 +
              s0.1 = e.1) := by
            intro h
            apply hX
            have h2 : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 + s0.1 =
                u.1 + s0.1 := by rw [h, add_comm]
            exact add_right_cancel_iff.mp h2
          exact (if_neg hcond').trans (if_neg hX).symm
      · intro i hi his0
        apply Finset.sum_eq_zero
        intro w _
        by_cases hcondi : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 + i.1 =
            e.1
        · exfalso
          have hXU : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 ∈ U := by
            rcases hatomX _ _ (S.add_mem (Multiplicative.toAdd a).2
              (Multiplicative.toAdd w).2) ((hAtomsmem i.1).mp (hF i.1 i.2)).1 hcondi with h | h
            · exact h
            · exact absurd h ((hAtomsmem i.1).mp (hF i.1 i.2)).2.1
          have hdiff : i.1 - s0.1 =
              u.1 - ((Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1) := by
            calc i.1 - s0.1 = ((Multiplicative.toAdd a).1 +
                  (Multiplicative.toAdd w).1 + i.1) -
                  ((Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 + s0.1) := by
                  abel
              _ = (s0.1 + u.1) -
                  ((Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1 + s0.1) := by
                  rw [hcondi]
              _ = u.1 - ((Multiplicative.toAdd a).1 + (Multiplicative.toAdd w).1) := by
                  abel
          have hmk : (Submodule.Quotient.mk i.1 : Qsub) =
              Submodule.Quotient.mk s0.1 :=
            (hmk_eq i.1 s0.1).mpr (by rw [hdiff]; exact U.sub_mem u.2 hXU)
          exact hFclass i.1 i.2 s0.1 s0.2 (fun h ↦ his0 (Subtype.ext h)) hmk
        · simp [hcondi]
    rw [hcoeffX0] at hcoeff0
    exact hu hcoeff0
  have hUle : Module.finrank ℤ U ≤ Module.finrank ℤ (N →+ ℤ) :=
    Submodule.finrank_le U.toIntSubmodule
  have hd : ∀ F : Finset (N →+ ℤ), (∀ s ∈ F, s ∈ Atoms) →
      (∀ s ∈ F, ∀ t ∈ F, s ≠ t → s - t ∉ U) →
      F.card ≤ Module.finrank ℤ (N →+ ℤ) - Module.finrank ℤ U := by
    intro F hF hFclass
    have h1 := (hlinindep F hF (fun s hs t ht hst h ↦
      hFclass s hs t ht hst ((hmk_eq s t).mp h))).fintype_card_le_finrank
    rw [Fintype.card_coe] at h1
    have h2 : (Module.finrank (IsLocalRing.ResidueField B) (IsLocalRing.CotangentSpace B) :
        WithBot ℕ∞) = ringKrullDim B := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp hBreg
    rw [← h2] at hheightle
    have h3 : Module.finrank (IsLocalRing.ResidueField B) (IsLocalRing.CotangentSpace B) +
        Module.finrank ℤ U ≤ Module.finrank ℤ (N →+ ℤ) := by exact_mod_cast hheightle
    have h4 : F.card ≤ Module.finrank (IsLocalRing.ResidueField B)
        (IsLocalRing.CotangentSpace B) := h1
    omega
  obtain ⟨F, hFA, hcard, hgenF⟩ := exists_finset_generators_mod_subgroup U Atoms _ hd
  refine isRegularCone_of_card_le hi hσ U hUmem hSgen (fun k : F ↦ k.1)
    (fun k ↦ ((hAtomsmem _).mp (hFA _ k.2)).1) ?_ ?_
  · intro s hs
    obtain ⟨u, hu, c, rfl⟩ := hfactor s hs
    exact hgenF u hu c
  · omega

end HodgeAtoms

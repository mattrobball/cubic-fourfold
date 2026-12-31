module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.finite_dimensional.cech.acyclic_cover_comparison_isomorphism.first_quadrant_upNat_total_quasi_iso

public section

open CategoryTheory Limits HomologicalComplex

namespace HodgeAtoms

local notation "πZ" => ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

local notation "πN" => ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)

local notation "e1Z" => ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

local notation "e2Z" => ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

local notation "e1N" => ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)

local notation "e2N" => ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)

/-- Transfer a quasi-isomorphism of total complexes from the restriction to `ℕ` to a supported
integer-indexed first-quadrant total complex. -/
@[blueprint "first_quadrant_total_quasi_iso_nat_restriction"]
theorem firstQuadrantTotalQuasiIsoNatRestriction
    {A : Type u} [Category.{v} A] [Abelian A]
    {K L : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)]
    [TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)]
    [HomologicalComplex₂.HasTotal
      (((ComplexShape.embeddingUpNat.restrictionFunctor A).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (HomologicalComplex.restriction K
        ComplexShape.embeddingUpNat)) (ComplexShape.up ℕ)]
    [HomologicalComplex₂.HasTotal
      (((ComplexShape.embeddingUpNat.restrictionFunctor A).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (HomologicalComplex.restriction L
        ComplexShape.embeddingUpNat)) (ComplexShape.up ℕ)]
    (φ : K ⟶ L)
    (hK : ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((K.X p).X q))
    (hL : ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((L.X p).X q))
    (hNat : QuasiIso (HomologicalComplex₂.total.map
      (((ComplexShape.embeddingUpNat.restrictionFunctor A).mapHomologicalComplex
        (ComplexShape.up ℕ)).map
        (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat))
      (ComplexShape.up ℕ))) :
    QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) := by
  let δ : ℤ := πZ ⟨0, 0⟩
  let δN : ℕ := πN ⟨0, 0⟩
  have stepZ₁ : ∀ p q : ℤ, πZ ⟨p + 1, q⟩ = πZ ⟨p, q⟩ + 1 := by
    intro p q
    have h := ComplexShape.next_π₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up_mk p (p + 1) rfl) q
    have hn : (ComplexShape.up ℤ).next (πZ ⟨p, q⟩) = πZ ⟨p, q⟩ + 1 :=
      ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
    rw [← h]
    exact hn
  have stepZ₂ : ∀ p q : ℤ, πZ ⟨p, q + 1⟩ = πZ ⟨p, q⟩ + 1 := by
    intro p q
    have h := ComplexShape.next_π₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) p
      (ComplexShape.up_mk q (q + 1) rfl)
    have hn : (ComplexShape.up ℤ).next (πZ ⟨p, q⟩) = πZ ⟨p, q⟩ + 1 :=
      ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
    rw [← h]
    exact hn
  have shiftZ₁ (p q : ℤ) (n : ℕ) : πZ ⟨p + n, q⟩ = πZ ⟨p, q⟩ + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, stepZ₁ (p + n) q, ih]
      omega
  have shiftZ₂ (p q : ℤ) (n : ℕ) : πZ ⟨p, q + n⟩ = πZ ⟨p, q⟩ + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, stepZ₂ p (q + n), ih]
      omega
  have intPi_nn (a b : ℕ) : πZ ⟨(a : ℤ), (b : ℤ)⟩ = δ + a + b := by
    induction a with
    | zero =>
      induction b with
      | zero => simp [δ]
      | succ b ih =>
        have hs := stepZ₂ (0 : ℤ) (b : ℤ)
        simp only [Nat.cast_zero, Nat.cast_succ] at hs ih ⊢
        rw [hs, ih]
        omega
    | succ a ih =>
      have hs := stepZ₁ (a : ℤ) (b : ℤ)
      simp only [Nat.cast_succ] at hs ih ⊢
      rw [hs, ih]
      omega
  have intPi (p q : ℤ) : πZ ⟨p, q⟩ = δ + p + q := by
    let n := p.natAbs
    let m := q.natAbs
    have hpn : 0 ≤ p + (n : ℤ) := by omega
    have hqm : 0 ≤ q + (m : ℤ) := by omega
    have hpn' : ↑(p + (n : ℤ)).toNat = p + (n : ℤ) := Int.toNat_of_nonneg hpn
    have hqm' : ↑(q + (m : ℤ)).toNat = q + (m : ℤ) := Int.toNat_of_nonneg hqm
    have hbig := intPi_nn (p + (n : ℤ)).toNat (q + (m : ℤ)).toNat
    rw [hpn', hqm'] at hbig
    have hs₁ := shiftZ₁ p q n
    have hs₂ := shiftZ₂ (p + (n : ℤ)) q m
    have hshift : πZ ⟨p + n, q + m⟩ = πZ ⟨p, q⟩ + n + m := by
      rw [hs₂, hs₁]
    rw [hshift] at hbig
    omega
  have natPi (p q : ℕ) : πN ⟨p, q⟩ = δN + p + q := upNatTotalPi_eq p q
  have zeroZ {M : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
      [M.HasTotal (ComplexShape.up ℤ)]
      (hM : ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((M.X p).X q))
      (n : ℤ) (hn : n < δ) : IsZero ((M.total (ComplexShape.up ℤ)).X n) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    have hneg : p < 0 ∨ q < 0 := by
      by_contra hnn
      push Not at hnn
      rw [intPi p q] at hpq
      omega
    exact (hM p q hneg).eq_of_src _ _
  have zeroN {M : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
      [M.HasTotal (ComplexShape.up ℕ)]
      (m : ℕ) (hm : m < δN) : IsZero ((M.total (ComplexShape.up ℕ)).X m) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    exfalso
    rw [natPi p q] at hpq
    omega
  let eZ : ComplexShape.Embedding (ComplexShape.up ℕ) (ComplexShape.up ℤ) :=
    ComplexShape.Embedding.mk' (ComplexShape.up ℕ) (ComplexShape.up ℤ)
      (fun k => δ + k)
      (fun a b h => Nat.cast_injective (Int.add_left_cancel h))
      (by
        intro i j
        simp only [ComplexShape.up_Rel]
        constructor <;> intro h <;> omega)
  have eZ_f (k : ℕ) : eZ.f k = δ + k := rfl
  have : eZ.IsRelIff := ⟨fun i j h => by
    simp only [ComplexShape.up_Rel] at h ⊢
    rw [eZ_f i, eZ_f j] at h
    rw [Int.add_assoc] at h
    have hcast : (i : ℤ) + 1 = j := Int.add_left_cancel h
    rw [← Nat.cast_succ] at hcast
    exact Nat.cast_injective hcast⟩
  have : eZ.IsTruncGE := {
    toIsRelIff := inferInstance
    mem_next := fun {j k'} h => by
      refine ⟨j + 1, ?_⟩
      simp only [ComplexShape.up_Rel] at h
      rw [eZ_f j] at h
      rw [eZ_f, ← h, Nat.cast_succ, ← Int.add_assoc] }
  let eN : ComplexShape.Embedding (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    ComplexShape.Embedding.mk' (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (fun k => δN + k)
      (fun a b h => Nat.add_left_cancel (show δN + a = δN + b from h))
      (by
        intro i j
        simp only [ComplexShape.up_Rel]
        constructor <;> intro h <;> omega)
  have eN_f (k : ℕ) : eN.f k = δN + k := rfl
  have : eN.IsRelIff := ⟨fun i j h => by
    simp only [ComplexShape.up_Rel] at h ⊢
    rw [eN_f i, eN_f j, Nat.add_assoc] at h
    exact Nat.add_left_cancel h⟩
  have : eN.IsTruncGE := {
    toIsRelIff := inferInstance
    mem_next := fun {j k'} h => by
      refine ⟨j + 1, ?_⟩
      simp only [ComplexShape.up_Rel] at h
      rw [eN_f j] at h
      rw [eN_f, ← h, Nat.add_assoc] }
  let Kℕ : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    ((ComplexShape.embeddingUpNat.restrictionFunctor A).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (HomologicalComplex.restriction K ComplexShape.embeddingUpNat)
  let Lℕ : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
    ((ComplexShape.embeddingUpNat.restrictionFunctor A).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (HomologicalComplex.restriction L ComplexShape.embeddingUpNat)
  have : Kℕ.HasTotal (ComplexShape.up ℕ) := by
    dsimp [Kℕ]
    infer_instance
  have : Lℕ.HasTotal (ComplexShape.up ℕ) := by
    dsimp [Lℕ]
    infer_instance
  have hKZ : (K.total (ComplexShape.up ℤ)).IsStrictlySupported eZ :=
    ⟨fun n hn => zeroZ hK n (by
      by_contra hge
      push Not at hge
      apply hn (n - δ).toNat
      rw [eZ_f]
      have h0 : 0 ≤ n - δ := Int.sub_nonneg_of_le hge
      rw [Int.toNat_of_nonneg h0]
      omega)⟩
  have hLZ : (L.total (ComplexShape.up ℤ)).IsStrictlySupported eZ :=
    ⟨fun n hn => zeroZ hL n (by
      by_contra hge
      push Not at hge
      apply hn (n - δ).toNat
      rw [eZ_f]
      have h0 : 0 ≤ n - δ := Int.sub_nonneg_of_le hge
      rw [Int.toNat_of_nonneg h0]
      omega)⟩
  have hKN : (Kℕ.total (ComplexShape.up ℕ)).IsStrictlySupported eN :=
    ⟨fun n hn => zeroN n (by
      by_contra hge
      push Not at hge
      apply hn (n - δN)
      rw [eN_f]
      exact Nat.add_sub_of_le hge)⟩
  have hLN : (Lℕ.total (ComplexShape.up ℕ)).IsStrictlySupported eN :=
    ⟨fun n hn => zeroN n (by
      by_contra hge
      push Not at hge
      apply hn (n - δN)
      rw [eN_f]
      exact Nat.add_sub_of_le hge)⟩
  have transfer {ι ι' : Type} {c : ComplexShape ι} {c' : ComplexShape ι'}
      {X Y : HomologicalComplex A c'} (ψ : X ⟶ Y) (e : c.Embedding c') [e.IsTruncGE]
      (hX : X.IsStrictlySupported e) (hY : Y.IsStrictlySupported e) :
      QuasiIso ψ ↔ QuasiIso (HomologicalComplex.restrictionMap ψ e) := by
    have : IsIso (X.ιStupidTrunc e) := by
      rwa [HomologicalComplex.isIso_ιStupidTrunc_iff]
    have : IsIso (Y.ιStupidTrunc e) := by
      rwa [HomologicalComplex.isIso_ιStupidTrunc_iff]
    constructor
    · intro hψ
      have : QuasiIso ψ := hψ
      have h1 : QuasiIso (X.ιStupidTrunc e ≫ ψ) := inferInstance
      rw [← HomologicalComplex.ιStupidTrunc_naturality] at h1
      have h2 : QuasiIso (HomologicalComplex.stupidTruncMap ψ e) :=
        (quasiIso_iff_comp_right _ _).1 h1
      exact (HomologicalComplex.quasiIso_extendMap_iff
        (HomologicalComplex.restrictionMap ψ e) e).1 h2
    · intro hR
      have h2 : QuasiIso (HomologicalComplex.stupidTruncMap ψ e) := by
        simpa [HomologicalComplex.stupidTruncMap] using
          (HomologicalComplex.quasiIso_extendMap_iff
            (HomologicalComplex.restrictionMap ψ e) e).2 hR
      have : QuasiIso (HomologicalComplex.stupidTruncMap ψ e) := h2
      have h1 : QuasiIso (HomologicalComplex.stupidTruncMap ψ e ≫ Y.ιStupidTrunc e) :=
        inferInstance
      rw [HomologicalComplex.ιStupidTrunc_naturality] at h1
      exact (quasiIso_iff_comp_left _ _).1 h1
  let φℤ := HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)
  let φℕ := HomologicalComplex₂.total.map
    (((ComplexShape.embeddingUpNat.restrictionFunctor A).mapHomologicalComplex
      (ComplexShape.up ℕ)).map
      (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat))
    (ComplexShape.up ℕ)
  let r1 (p q : ℕ) : ℤˣ := e1N ⟨p, q⟩ * e1Z ⟨(p : ℤ), (q : ℤ)⟩
  let r2 (p q : ℕ) : ℤˣ := e2N ⟨p, q⟩ * e2Z ⟨(p : ℤ), (q : ℤ)⟩
  have cocycle (p q : ℕ) : r1 p q * r2 (p + 1) q = r2 p q * r1 p (q + 1) := by
    have hcastp : ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 := Nat.cast_succ p
    have hcastq : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := Nat.cast_succ q
    simp only [r1, r2, hcastp, hcastq]
    have hN' : e1N ⟨p, q⟩ * e2N ⟨p + 1, q⟩ =
        - (e2N ⟨p, q⟩ * e1N ⟨p, q + 1⟩) := by
      have h := TotalComplexShape.ε₂_ε₁ (c₁ := ComplexShape.up ℕ) (c₂ := ComplexShape.up ℕ)
        (c₁₂ := ComplexShape.up ℕ) (ComplexShape.up_mk p (p + 1) rfl)
        (ComplexShape.up_mk q (q + 1) rfl)
      rw [h, neg_mul, neg_neg]
    have hZ' : e1Z ⟨(p : ℤ), (q : ℤ)⟩ * e2Z ⟨(p : ℤ) + 1, (q : ℤ)⟩ =
        - (e2Z ⟨(p : ℤ), (q : ℤ)⟩ * e1Z ⟨(p : ℤ), (q : ℤ) + 1⟩) := by
      have h := TotalComplexShape.ε₂_ε₁ (c₁ := ComplexShape.up ℤ) (c₂ := ComplexShape.up ℤ)
        (c₁₂ := ComplexShape.up ℤ)
        (ComplexShape.up_mk ((p : ℤ)) ((p : ℤ) + (1 : ℤ)) rfl)
        (ComplexShape.up_mk ((q : ℤ)) ((q : ℤ) + (1 : ℤ)) rfl)
      rw [h, neg_mul, neg_neg]
    calc
      e1N ⟨p, q⟩ * e1Z ⟨(p : ℤ), (q : ℤ)⟩ *
          (e2N ⟨p + 1, q⟩ * e2Z ⟨(p : ℤ) + 1, (q : ℤ)⟩)
          = e1N ⟨p, q⟩ * e2N ⟨p + 1, q⟩ *
            (e1Z ⟨(p : ℤ), (q : ℤ)⟩ * e2Z ⟨(p : ℤ) + 1, (q : ℤ)⟩) := by ac_rfl
      _ = (- (e2N ⟨p, q⟩ * e1N ⟨p, q + 1⟩)) *
            (- (e2Z ⟨(p : ℤ), (q : ℤ)⟩ * e1Z ⟨(p : ℤ), (q : ℤ) + 1⟩)) := by rw [hN', hZ']
      _ = (e2N ⟨p, q⟩ * e1N ⟨p, q + 1⟩) *
            (e2Z ⟨(p : ℤ), (q : ℤ)⟩ * e1Z ⟨(p : ℤ), (q : ℤ) + 1⟩) := by rw [neg_mul_neg]
      _ = e2N ⟨p, q⟩ * e2Z ⟨(p : ℤ), (q : ℤ)⟩ *
            (e1N ⟨p, q + 1⟩ * e1Z ⟨(p : ℤ), (q : ℤ) + 1⟩) := by ac_rfl
  let horiz (p : ℕ) : ℤˣ := ∏ i ∈ Finset.range p, r1 i 0
  let vert (p q : ℕ) : ℤˣ := ∏ j ∈ Finset.range q, r2 p j
  let u (p q : ℕ) : ℤˣ := horiz p * vert p q
  have slide (p q : ℕ) :
      r1 p 0 * ∏ j ∈ Finset.range q, r2 (p + 1) j =
        (∏ j ∈ Finset.range q, r2 p j) * r1 p q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih, mul_assoc,
        cocycle p q, ← mul_assoc]
  have u_horiz (p q : ℕ) : u (p + 1) q = u p q * r1 p q := by
    simp only [u, horiz, vert]
    rw [Finset.prod_range_succ]
    calc
      ((∏ i ∈ Finset.range p, r1 i 0) * r1 p 0) * ∏ j ∈ Finset.range q, r2 (p + 1) j
          = (∏ i ∈ Finset.range p, r1 i 0) *
              (r1 p 0 * ∏ j ∈ Finset.range q, r2 (p + 1) j) := by rw [mul_assoc]
      _ = (∏ i ∈ Finset.range p, r1 i 0) *
              ((∏ j ∈ Finset.range q, r2 p j) * r1 p q) := by rw [slide p q]
      _ = ((∏ i ∈ Finset.range p, r1 i 0) * ∏ j ∈ Finset.range q, r2 p j) * r1 p q := by
            rw [← mul_assoc]
  have u_vert (p q : ℕ) : u p (q + 1) = u p q * r2 p q := by
    simp only [u, horiz, vert, Finset.prod_range_succ]
    rw [mul_assoc]
  have hXX (a b : ℕ) : (Kℕ.X a).X b = (K.X (a : ℤ)).X (b : ℤ) := rfl
  have hXXL (a b : ℕ) : (Lℕ.X a).X b = (L.X (a : ℤ)).X (b : ℤ) := rfl
  let quad {M : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
      [M.HasTotal (ComplexShape.up ℤ)]
      (hM : ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((M.X p).X q))
      (Mℕ : HomologicalComplex₂ A (ComplexShape.up ℕ) (ComplexShape.up ℕ))
      [Mℕ.HasTotal (ComplexShape.up ℕ)]
      (hX : ∀ a b : ℕ, (Mℕ.X a).X b = (M.X (a : ℤ)).X (b : ℤ))
      (hdH : ∀ a b : ℕ, (Mℕ.d a (a + 1)).f b =
        eqToHom (hX a b) ≫ (M.d (a : ℤ) (((a + 1 : ℕ) : ℤ))).f (b : ℤ) ≫
          eqToHom (hX (a + 1) b).symm)
      (hdV : ∀ a b : ℕ, (Mℕ.X a).d b (b + 1) =
        eqToHom (hX a b) ≫ (M.X (a : ℤ)).d (b : ℤ) (((b + 1 : ℕ) : ℤ)) ≫
          eqToHom (hX a (b + 1)).symm) :
      (eZ.restrictionFunctor A).obj (M.total (ComplexShape.up ℤ)) ≅
        (eN.restrictionFunctor A).obj (Mℕ.total (ComplexShape.up ℕ)) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k => {
        hom := M.totalDesc fun p q hpq =>
          if hp : 0 ≤ p then
            if hq : 0 ≤ q then
              let hobj : (M.X p).X q = (Mℕ.X p.toNat).X q.toNat := by
                have ha : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
                have hb : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
                rw [← ha, ← hb]
                exact (hX p.toNat q.toNat).symm
              let hsum : p + q = (k : ℤ) := by
                have hpq' : δ + p + q = δ + (k : ℤ) := by
                  rw [← intPi]
                  exact hpq
                rw [add_assoc] at hpq'
                exact add_left_cancel hpq'
              eqToHom hobj ≫
              ((u p.toNat q.toNat) •
                Mℕ.ιTotal (ComplexShape.up ℕ) p.toNat q.toNat (δN + k) (by
                  rw [natPi, add_assoc]
                  have ha : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
                  have hb : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
                  have hk : p.toNat + q.toNat = k :=
                    Nat.cast_injective (show (p.toNat + q.toNat : ℤ) = k by
                      rw [ha, hb]
                      exact hsum)
                  rw [hk]))
            else 0
          else 0
        inv := Mℕ.totalDesc fun a b hab =>
          let hk : a + b = k := by
            have hab' : δN + a + b = δN + k := by
              rw [← natPi]
              exact hab
            rw [add_assoc] at hab'
            exact Nat.add_left_cancel hab'
          eqToHom (hX a b) ≫
          ((u a b) • M.ιTotal (ComplexShape.up ℤ) (a : ℤ) (b : ℤ) (δ + k) (by
            rw [intPi, add_assoc, ← Nat.cast_add, hk]))
        hom_inv_id := by
          apply HomologicalComplex₂.total.hom_ext
          intro p q hpq
          rw [← Category.assoc, HomologicalComplex₂.ι_totalDesc]
          split_ifs with hp hq
          · obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
            obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = q := ⟨q.toNat, Int.toNat_of_nonneg hq⟩
            subst ha
            subst hb
            simp only [Int.toNat_natCast]
            rw [Category.assoc, CategoryTheory.Linear.units_smul_comp,
              HomologicalComplex₂.ι_totalDesc]
            nth_rw 2 [CategoryTheory.Linear.comp_units_smul]
            rw [smul_smul, Int.units_mul_self, one_smul]
            rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
            exact (Category.comp_id
              (M.ιTotal (ComplexShape.up ℤ) (↑a) (↑b) (eZ.f k) hpq)).symm
          · rw [zero_comp]
            exact ((hM p q (Or.inr (lt_of_not_ge hq))).eq_of_src _ _).symm
          · rw [zero_comp]
            exact ((hM p q (Or.inl (lt_of_not_ge hp))).eq_of_src _ _).symm
        inv_hom_id := by
          apply HomologicalComplex₂.total.hom_ext
          intro a b hab
          rw [← Category.assoc, HomologicalComplex₂.ι_totalDesc]
          rw [Category.assoc, CategoryTheory.Linear.units_smul_comp,
            HomologicalComplex₂.ι_totalDesc]
          split_ifs with hp hq
          · simp only [Int.toNat_natCast]
            nth_rw 2 [CategoryTheory.Linear.comp_units_smul]
            rw [smul_smul, Int.units_mul_self, one_smul]
            rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
            exact (Category.comp_id (Mℕ.ιTotal (ComplexShape.up ℕ) a b (eN.f k) hab)).symm
          · exact (hq (Nat.cast_nonneg b)).elim
          · exact (hp (Nat.cast_nonneg a)).elim })
      (fun k k' hrel => by
        have hk' : k + 1 = k' := by simpa [ComplexShape.up_Rel] using hrel
        subst hk'
        apply HomologicalComplex₂.total.hom_ext
        intro p q hpq
        rw [← Category.assoc, HomologicalComplex₂.ι_totalDesc]
        split_ifs with hp hq
        · obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
          obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = q := ⟨q.toNat, Int.toNat_of_nonneg hq⟩
          subst ha
          subst hb
          simp only [Int.toNat_natCast]
          have habk : a + b = k := by
            have hδ : δ + ↑a + ↑b = δ + (k : ℤ) := by
              rw [← intPi]
              exact hpq
            rw [add_assoc] at hδ
            exact Nat.cast_injective (add_left_cancel hδ)
          have hπH : πN ⟨a + 1, b⟩ = δN + (k + 1) := by
            rw [natPi]
            omega
          have hπV : πN ⟨a, b + 1⟩ = δN + (k + 1) := by
            rw [natPi]
            omega
          have hπZH : πZ ⟨↑(a + 1), ↑b⟩ = δ + (k + 1 : ℤ) := by
            rw [intPi]
            omega
          have hπZV : πZ ⟨↑a, ↑(b + 1)⟩ = δ + (k + 1 : ℤ) := by
            rw [intPi]
            omega
          have hscH : u a b * e1N ⟨a, b⟩ =
              e1Z ⟨(a : ℤ), (b : ℤ)⟩ * u (a + 1) b := by
            calc
              u a b * e1N ⟨a, b⟩
                  = e1Z ⟨(a : ℤ), (b : ℤ)⟩ * e1Z ⟨(a : ℤ), (b : ℤ)⟩ *
                      (u a b * e1N ⟨a, b⟩) := by
                    rw [Int.units_mul_self, one_mul]
              _ = e1Z ⟨(a : ℤ), (b : ℤ)⟩ *
                    (u a b * (e1N ⟨a, b⟩ * e1Z ⟨(a : ℤ), (b : ℤ)⟩)) := by
                    ac_rfl
              _ = e1Z ⟨(a : ℤ), (b : ℤ)⟩ * (u a b * r1 a b) := by
                    simp only [r1]
              _ = e1Z ⟨(a : ℤ), (b : ℤ)⟩ * u (a + 1) b := by
                    rw [← u_horiz]
          have hscV : u a b * e2N ⟨a, b⟩ =
              e2Z ⟨(a : ℤ), (b : ℤ)⟩ * u a (b + 1) := by
            calc
              u a b * e2N ⟨a, b⟩
                  = e2Z ⟨(a : ℤ), (b : ℤ)⟩ * e2Z ⟨(a : ℤ), (b : ℤ)⟩ *
                      (u a b * e2N ⟨a, b⟩) := by
                    rw [Int.units_mul_self, one_mul]
              _ = e2Z ⟨(a : ℤ), (b : ℤ)⟩ *
                    (u a b * (e2N ⟨a, b⟩ * e2Z ⟨(a : ℤ), (b : ℤ)⟩)) := by
                    ac_rfl
              _ = e2Z ⟨(a : ℤ), (b : ℤ)⟩ * (u a b * r2 a b) := by
                    simp only [r2]
              _ = e2Z ⟨(a : ℤ), (b : ℤ)⟩ * u a (b + 1) := by
                    rw [← u_vert]
          conv_lhs =>
            rhs
            change (Mℕ.total (ComplexShape.up ℕ)).d (δN + k) (δN + (k + 1))
          conv_rhs =>
            rhs
            lhs
            change (M.total (ComplexShape.up ℤ)).d (δ + (k : ℤ)) (δ + ((k + 1 : ℕ) : ℤ))
          rw [HomologicalComplex₂.total_d, HomologicalComplex₂.total_d,
            Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
            Category.assoc, Category.assoc]
          apply congrArg₂ (· + ·)
          · rw [CategoryTheory.Linear.units_smul_comp,
              HomologicalComplex₂.ι_D₁,
              Mℕ.d₁_eq (ComplexShape.up ℕ) (ComplexShape.up_mk a (a + 1) rfl) b
                (δN + (k + 1)) hπH,
              smul_smul, CategoryTheory.Linear.comp_units_smul, hdH]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
            erw [M.ι_D₁_assoc (ComplexShape.up ℤ) (eZ.f k) (eZ.f (k + 1))
              (↑a) (↑b) hpq]
            erw [M.d₁_eq (ComplexShape.up ℤ)
              (ComplexShape.up_mk (↑a) (↑(a + 1)) (Nat.cast_succ a)) (↑b)
              (eZ.f (k + 1)) (by rw [eZ_f]; exact hπZH)]
            rw [CategoryTheory.Linear.units_smul_comp, Category.assoc,
              HomologicalComplex₂.ι_totalDesc]
            simp only [Nat.cast_nonneg, ↓reduceDIte, Int.toNat_natCast]
            -- LHS: cancel the leading eqToHom pair from hobj and hdH
            conv_lhs =>
              enter [2]
              rw [← Category.assoc]
              rw [eqToHom_trans, eqToHom_refl, Category.id_comp]
            -- RHS: pull the unit scalar past eqToHom
            conv_rhs =>
              enter [2, 2]
              rw [CategoryTheory.Linear.comp_units_smul]
            rw [CategoryTheory.Linear.comp_units_smul, smul_smul, hscH]
          · rw [CategoryTheory.Linear.units_smul_comp,
              HomologicalComplex₂.ι_D₂,
              Mℕ.d₂_eq (ComplexShape.up ℕ) a (ComplexShape.up_mk b (b + 1) rfl)
                (δN + (k + 1)) hπV,
              smul_smul, CategoryTheory.Linear.comp_units_smul, hdV]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
            erw [M.ι_D₂_assoc (ComplexShape.up ℤ) (eZ.f k) (eZ.f (k + 1))
              (↑a) (↑b) hpq]
            erw [M.d₂_eq (ComplexShape.up ℤ) (↑a)
              (ComplexShape.up_mk (↑b) (↑(b + 1)) (Nat.cast_succ b))
              (eZ.f (k + 1)) (by rw [eZ_f]; exact hπZV)]
            rw [CategoryTheory.Linear.units_smul_comp, Category.assoc,
              HomologicalComplex₂.ι_totalDesc]
            simp only [Nat.cast_nonneg, ↓reduceDIte, Int.toNat_natCast]
            conv_lhs =>
              enter [2]
              rw [← Category.assoc]
              rw [eqToHom_trans, eqToHom_refl, Category.id_comp]
            conv_rhs =>
              enter [2, 2]
              rw [CategoryTheory.Linear.comp_units_smul]
            rw [CategoryTheory.Linear.comp_units_smul, smul_smul, hscV]
        · rw [zero_comp]
          exact ((hM p q (Or.inr (lt_of_not_ge hq))).eq_of_src _ _).symm
        · rw [zero_comp]
          exact ((hM p q (Or.inl (lt_of_not_ge hp))).eq_of_src _ _).symm)
  let isoK := quad (M := K) hK Kℕ hXX
    (fun a b => by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    (fun a b => by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  let isoL := quad (M := L) hL Lℕ hXXL
    (fun a b => by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    (fun a b => by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hsq : isoK.hom ≫ HomologicalComplex.restrictionMap φℕ eN =
      HomologicalComplex.restrictionMap φℤ eZ ≫ isoL.hom := by
    ext k
    refine HomologicalComplex₂.total.hom_ext (ComplexShape.up ℤ) ?_
    intro p q hpq
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.restrictionMap_f, HomologicalComplex.restrictionMap_f]
    -- Unfold isoK/isoL through quad to the component totalDesc maps
    simp (config := {zeta := true}) only [isoK, isoL, quad,
      HomologicalComplex.Hom.isoOfComponents_hom_f]
    rw [← Category.assoc, HomologicalComplex₂.ι_totalDesc]
    split_ifs with hp hq
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
      obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = q := ⟨q.toNat, Int.toNat_of_nonneg hq⟩
      subst ha
      subst hb
      simp only [Int.toNat_natCast, eqToHom_refl, Category.id_comp]
      have habN : πN ⟨a, b⟩ = eN.f k := by
        have hsum : a + b = k := by
          have hδ : δ + ↑a + ↑b = δ + ↑k := by
            rw [← intPi, hpq, eZ_f]
          rw [add_assoc] at hδ
          exact Nat.cast_injective (add_left_cancel hδ)
        rw [eN_f, natPi, add_assoc, hsum]
      rw [CategoryTheory.Linear.units_smul_comp]
      erw [HomologicalComplex₂.ιTotal_map (K := Kℕ) (L := Lℕ)
        (((ComplexShape.embeddingUpNat.restrictionFunctor A).mapHomologicalComplex
          (ComplexShape.up ℕ)).map
          (HomologicalComplex.restrictionMap φ ComplexShape.embeddingUpNat))
        (ComplexShape.up ℕ) a b (δN + k) (by rw [← eN_f]; exact habN)]
      -- RHS: K.ι ≫ φℤ ≫ L.totalDesc
      erw [HomologicalComplex₂.ιTotal_map_assoc (K := K) (L := L) φ (ComplexShape.up ℤ)
        (↑a) (↑b) (eZ.f k) hpq]
      rw [HomologicalComplex₂.ι_totalDesc]
      simp only [Nat.cast_nonneg, ↓reduceDIte, Int.toNat_natCast, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      -- LHS: u • (ψ ≫ Lℕ.ι); RHS: φ_comp ≫ (u • Lℕ.ι)
      rw [CategoryTheory.Linear.comp_units_smul]
      rfl
    · exact IsZero.eq_of_src (hK p q (Or.inr (lt_of_not_ge hq))) _ _
    · exact IsZero.eq_of_src (hK p q (Or.inl (lt_of_not_ge hp))) _ _
  have hRℕ : QuasiIso (HomologicalComplex.restrictionMap φℕ eN) :=
    (transfer φℕ eN hKN hLN).1 (by exact hNat)
  have hRℤ : QuasiIso (HomologicalComplex.restrictionMap φℤ eZ) := by
    have heq : HomologicalComplex.restrictionMap φℤ eZ =
        isoK.hom ≫ HomologicalComplex.restrictionMap φℕ eN ≫ isoL.inv := by
      apply (cancel_mono isoL.hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, hsq]
    rw [heq]
    infer_instance
  exact (transfer φℤ eZ hKZ hLZ).2 hRℤ

end HodgeAtoms

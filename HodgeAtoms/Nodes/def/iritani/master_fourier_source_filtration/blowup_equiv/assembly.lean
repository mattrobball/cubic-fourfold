module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.quotient_tower_lim_equiv

public section

namespace HodgeAtoms

/-- A filtered graded space of word families whose maps to homogeneous positive pieces are dense and
reflect the levels has a completion isomorphic to these pieces. The isomorphisms follow the word
rule of the given maps, and an element of the completion agrees with a word modulo level `n` if and
only if their images agree on all exponents far at level `n`. All data are arbitrary; the algebraic
structures are ordinary implicit arguments, so that they are read off from the geometric statement
in the form in which it uses them. -/
@[blueprint "fourier_blowup_equiv_assembly"]
theorem fourierBlowupEquiv_assembly {V pos rat Λ J BT F : Type} [TopologicalSpace F]
    {iV : AddCommGroup V} {mV : Module ℂ V}
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)}
    {allowed : Λ × ℤ → Prop} {weight : Λ × ℤ → ℤ} {θ : J → ℤ}
    {tot : ℤ → ℕ → ℕ → ℤ} {word : ℕ → ℕ → rat → V} {input : ℤ → pos → rat → Prop}
    {good : ℤ → rat → (Λ → (J →₀ ℕ) → ℤ → BT) →
      (Λ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)) → Prop}
    {rT : ℕ → ℕ → Λ → Λ × ℤ} {far : ℕ → Λ → Prop} (hallowed : ∀ l, allowed l → l.2 = 0)
    (φ : ∀ w : ℤ, (G.1 w) →ₗ[ℂ] (fourierTargetPositivePiece F Λ J allowed weight θ w))
    (hφ : ∀ (w : ℤ) (p : pos) (R : rat) (bt : Λ → (J →₀ ℕ) → ℤ → BT)
      (vt : Λ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)),
      input w p R → good w R bt vt → ∀ i j : ℕ, ∃ hv : word i j R ∈ G.1 (tot w i j),
        FourierCoefficientReindex (rT i j) vt (φ (tot w i j) ⟨word i j R, hv⟩).val)
    (hdense : ∀ (w : ℤ) (k : ℕ) (x : fourierTargetPositivePiece F Λ J allowed weight θ w),
      ∃ v : G.1 w, ∀ (l : Λ) (m : J →₀ ℕ), far k l → x.val (l, 0) m = (φ w v).val (l, 0) m)
    (hreflect : ∀ (w : ℤ) (k : ℕ) (v : G.1 w),
      (∀ (l : Λ) (m : J →₀ ℕ), far k l → (φ w v).val (l, 0) m = 0) → v ∈ G.2.1 w k)
    (hlevel : ∀ (w : ℤ) (k : ℕ), ∀ v ∈ G.2.1 w k, ∀ (l : Λ) (m : J →₀ ℕ), far k l →
      (φ w v).val (l, 0) m = 0)
    (hE : ∀ w : ℤ, ∃ E : ℕ → Submodule ℂ (fourierTargetPositivePiece F Λ J allowed weight θ w),
      (∀ k v, v ∈ E k ↔ ∀ (l : Λ × ℤ) (m : J →₀ ℕ), far k l.1 → v.val l m = 0) ∧
      Antitone E ∧ (∀ v, (∀ k, v ∈ E k) → v = 0) ∧
      ∀ x : ℕ → fourierTargetPositivePiece F Λ J allowed weight θ w,
        (∀ n, x (n + 1) - x n ∈ E n) →
          ∃ y : fourierTargetPositivePiece F Λ J allowed weight θ w, ∀ n, y - x n ∈ E n) :
    let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
      TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
      TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    ∃ Φ : ∀ w : ℤ, (tower w).lim ≃ₗ[ℂ] (fourierTargetPositivePiece F Λ J allowed weight θ w),
      (∀ (w : ℤ) (p : pos) (R : rat) (bt : Λ → (J →₀ ℕ) → ℤ → BT)
        (vt : Λ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)),
        input w p R → good w R bt vt → ∀ i j : ℕ, ∃ hv : word i j R ∈ G.1 (tot w i j),
          FourierCoefficientReindex (rT i j) vt
            (Φ (tot w i j) (embed (tot w i j) ⟨word i j R, hv⟩)).val) ∧
      ∀ (w : ℤ) (n : ℕ) (t : (tower w).lim) (v : G.1 w),
        TauCeti.ModuleTower.quotientsπ (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w) n v =
            (tower w).limπ n t ↔
          ∀ (l : Λ) (m : J →₀ ℕ), far n l →
            (Φ w t).val (l, 0) m = (Φ w (embed w v)).val (l, 0) m := by
  intro tower embed
  have hsup : ∀ (w : ℤ) (x : fourierTargetPositivePiece F Λ J allowed weight θ w) (l : Λ × ℤ)
      (m : J →₀ ℕ), l.2 ≠ 0 → x.val l m = 0 := fun w x l m hl =>
    (mem_fourierTargetPositivePiece_iff.mp x.property).1 l m (Or.inl fun h => hl (hallowed l h))
  choose E hEchar hEanti hsep hcomplete using hE
  -- two elements agree on far exponents exactly when their difference is in the level
  have hdiff : ∀ (w : ℤ) (k : ℕ) (x y : fourierTargetPositivePiece F Λ J allowed weight θ w),
      x - y ∈ E w k ↔ ∀ (l : Λ) (m : J →₀ ℕ), far k l → x.val (l, 0) m = y.val (l, 0) m := by
    intro w k x y
    rw [hEchar w k]
    constructor
    · intro h l m hl
      exact sub_eq_zero.mp (h (l, 0) m hl)
    · rintro h ⟨a, b⟩ m hl
      change x.val (a, b) m - y.val (a, b) m = 0
      by_cases hb : b = 0
      · subst hb
        rw [h a m hl, sub_self]
      · rw [hsup w x (a, b) m hb, hsup w y (a, b) m hb, sub_self]
  have hzero : ∀ (w : ℤ) (k : ℕ) (x : fourierTargetPositivePiece F Λ J allowed weight θ w),
      x ∈ E w k ↔ ∀ (l : Λ) (m : J →₀ ℕ), far k l → x.val (l, 0) m = 0 := by
    intro w k x
    rw [hEchar w k]
    refine ⟨fun h l m hl => h (l, 0) m hl, ?_⟩
    rintro h ⟨a, b⟩ m hl
    by_cases hb : b = 0
    · subst hb
      exact h a m hl
    · exact hsup w x (a, b) m hb
  have hrefl' : ∀ (w : ℤ) (k : ℕ) (v : G.1 w), φ w v ∈ E w k → v ∈ G.2.1 w k :=
    fun w k v hv => hreflect w k v ((hzero w k _).mp hv)
  have hlim := fun w : ℤ => quotientTower_exists_lim_equiv (G.2.1 w) (G.2.2 w) (E w) (hEanti w)
    (φ w) (hsep w) (hcomplete w) (fun k v hv => (hzero w k _).mpr (hlevel w k v hv))
    (fun x k => (hdense w k x).imp fun v hv => (hdiff w k _ _).mpr hv) (hrefl' w)
  choose Φ hΦ1 hΦ2 using hlim
  refine ⟨Φ, fun w p R bt vt hin hgood i j => ?_, fun w n t v => ⟨fun hq l m hl => ?_, fun h => ?_⟩⟩
  · obtain ⟨hv, h⟩ := hφ w p R bt vt hin hgood i j
    exact ⟨hv, (congrArg Subtype.val (hΦ1 _ _)).symm ▸ h⟩
  · rw [show Φ w (embed w v) = φ w v from hΦ1 w v]
    exact (hdiff w n _ _).mp (hΦ2 w t n v hq) l m hl
  · rw [show Φ w (embed w v) = φ w v from hΦ1 w v] at h
    obtain ⟨u, hu⟩ := TauCeti.ModuleTower.quotientsπ_surjective (G.2.1 w) (G.2.2 w) n
      ((tower w).limπ n t)
    have h1 := hΦ2 w t n u hu
    have h2 : φ w (v - u) ∈ E w n := by
      have h3 := (hdiff w n (φ w v) (φ w u)).mpr fun l m hl =>
        (h l m hl).symm.trans ((hdiff w n _ _).mp h1 l m hl)
      have h4 : φ w (v - u) = φ w v - φ w u := map_sub (φ w) v u
      rw [h4]
      exact h3
    refine Eq.trans ?_ hu
    exact (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff _ _).mpr (hrefl' w n _ h2)

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_form
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_sum
import Mathlib.Data.Finsupp.Interval

public section

namespace HodgeAtoms

open scoped Classical in
/-- The `bx` image convolution is the single sum over terms `(d₀, m₀, q)`. -/
theorem convolution_form_bx {D Λ J B : Type*} [AddCommGroup Λ] [LinearOrder J]
    {Xo : Type} [TopologicalSpace Xo] (θ : J → ℤ) (coord : D → Λ)
    (p : D → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ))
    (bx : B × ℕ → Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing Xo ℂ)
    {CX : AddSubmonoid Λ} (hfinX : ∀ l, {d0 : D | l - coord d0 ∈ CX}.Finite)
    (hbx : ∀ a x n z, bx a x n z ≠ 0 → x ∈ CX) :
    (fun l m z => if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            bx (q.1.1, q.2) (l - coord s.1) s.2.1.2 (z - q.1.2)))
    = (fun l m z => ∑ᶠ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
        (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
          bx (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2)) := by
  funext l m z
  have hm0fin : {m0 : (J →₀ ℕ) | m0 ≤ m}.Finite := by
    show (Set.Iic m).Finite
    rw [← Finset.coe_Iic]
    exact (Finset.Iic m).finite_toSet
  have hbddX : {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        l - coord t.1 ∈ CX}.Finite := by
    refine Set.Finite.subset (((hfinX l)).biUnion fun d0 _ =>
      hm0fin.biUnion fun m0 _ =>
        (finite_coeff_ne_zero_set (p d0 m0)).image (fun q => (d0, m0, q))) ?_
    rintro ⟨d0, m0, q⟩ ⟨hc, hm0, hcone⟩
    exact Set.mem_biUnion hcone (Set.mem_biUnion hm0 ⟨q, hc, rfl⟩)
  have hfin : {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        bx (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2) ≠ 0}.Finite :=
    hbddX.subset fun t ht => ⟨ht.1, ht.2.1, hbx _ _ _ _ ht.2.2⟩
  exact convolution_images_eq_single θ (fun d0 m0 (q : (B × ℕ) × ℕ) => (p d0 m0 q.1).coeff q.2)
    (fun d0 m2 (q : (B × ℕ) × ℕ) => bx (q.1.1, q.2) (l - coord d0) m2 (z - q.1.2))
    (fun d0 m0 => finite_coeff_ne_zero_set (p d0 m0)) hfin

open scoped Classical in
/-- The `bt` image convolution is the single sum over terms `(d₀, m₀, q)`. -/
theorem convolution_form_bt {D Λ J B : Type*} [AddCommGroup Λ] [LinearOrder J]
    {Xto : Type} [TopologicalSpace Xto] (θ : J → ℤ) (coord : D → Λ)
    (p : D → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ))
    (bt : B × ℕ → Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing Xto ℂ)
    {Ct : AddSubmonoid Λ} (hfinT : ∀ l, {d0 : D | l - coord d0 ∈ Ct}.Finite)
    (hbt : ∀ a x n z, bt a x n z ≠ 0 → x ∈ Ct) :
    (fun l m z => if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            bt (q.1.1, q.2) (l - coord s.1) s.2.1.2 (z - q.1.2)))
    = (fun l m z => ∑ᶠ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
        (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
          bt (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2)) := by
  funext l m z
  have hm0fin : {m0 : (J →₀ ℕ) | m0 ≤ m}.Finite := by
    show (Set.Iic m).Finite
    rw [← Finset.coe_Iic]
    exact (Finset.Iic m).finite_toSet
  have hbddT : {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        l - coord t.1 ∈ Ct}.Finite := by
    refine Set.Finite.subset (((hfinT l)).biUnion fun d0 _ =>
      hm0fin.biUnion fun m0 _ =>
        (finite_coeff_ne_zero_set (p d0 m0)).image (fun q => (d0, m0, q))) ?_
    rintro ⟨d0, m0, q⟩ ⟨hc, hm0, hcone⟩
    exact Set.mem_biUnion hcone (Set.mem_biUnion hm0 ⟨q, hc, rfl⟩)
  have hfin : {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        bt (t.2.2.1.1, t.2.2.2) (l - coord t.1) (m - t.2.1) (z - t.2.2.1.2) ≠ 0}.Finite :=
    hbddT.subset fun t ht => ⟨ht.1, ht.2.1, hbt _ _ _ _ ht.2.2⟩
  exact convolution_images_eq_single θ (fun d0 m0 (q : (B × ℕ) × ℕ) => (p d0 m0 q.1).coeff q.2)
    (fun d0 m2 (q : (B × ℕ) × ℕ) => bt (q.1.1, q.2) (l - coord d0) m2 (z - q.1.2))
    (fun d0 m0 => finite_coeff_ne_zero_set (p d0 m0)) hfin

open scoped Classical in
/-- The `cz` image convolution is the single sum over terms `(d₀, m₀, q)`. -/
theorem convolution_form_cz {D Λ J B : Type*} [AddCommGroup Λ] [LinearOrder J]
    {Zo : Type} [TopologicalSpace Zo] (θ : J → ℤ) (coord : D → Λ) (r : ℕ)
    (p : D → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ))
    (cz : B × ℕ → Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing Zo ℂ)
    {QW : AddSubmonoid Λ}
    (hbddZ : ∀ (l1 : Λ) (m : J →₀ ℕ), {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        l1 - coord t.1 ∈ QW}.Finite)
    (hcz : ∀ a (j : Fin (r - 1)) x n z, cz a j x n z ≠ 0 → x.1 ∈ QW) :
    (fun (j : Fin (r - 1)) (l : Λ × ℤ) m z => if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            cz (q.1.1, q.2) j (l.1 - coord s.1, l.2) s.2.1.2 (z - q.1.2)))
    = (fun (j : Fin (r - 1)) (l : Λ × ℤ) m z => ∑ᶠ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
        (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
          cz (t.2.2.1.1, t.2.2.2) j (l.1 - coord t.1, l.2) (m - t.2.1) (z - t.2.2.1.2)) := by
  funext j l m z
  have hfin : {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        cz (t.2.2.1.1, t.2.2.2) j (l.1 - coord t.1, l.2) (m - t.2.1) (z - t.2.2.1.2) ≠ 0}.Finite :=
    (hbddZ l.1 m).subset fun t ht => ⟨ht.1, ht.2.1, hcz _ _ _ _ _ ht.2.2⟩
  exact convolution_images_eq_single θ (fun d0 m0 (q : (B × ℕ) × ℕ) => (p d0 m0 q.1).coeff q.2)
    (fun d0 m2 (q : (B × ℕ) × ℕ) => cz (q.1.1, q.2) j (l.1 - coord d0, l.2) m2 (z - q.1.2))
    (fun d0 m0 => finite_coeff_ne_zero_set (p d0 m0)) hfin

open scoped Classical in
/-- The master family convolution `(fp d m)` is the single sum over terms
`(d₀, m₀, q)`, with the value at the unique `d'` with `d₀ + d' = d`. -/
theorem convolution_form_master {D J B : Type*} {F : Type} [AddCommMonoid D] [LinearOrder J]
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (θ : J → ℤ)
    (hcancel : ∀ {a b c : D}, a + b = a + c → b = c)
    (p : D → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ))
    (f : B × ℕ → D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
    (hfin : ∀ (d : D) (m : J →₀ ℕ), {t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ) |
      ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2) ≠ 0 ∧ t.2.1 ≤ m ∧
        ∃ d', d = t.1 + d' ∧ localizedZ F ^ t.2.2.1.2 *
          f (t.2.2.1.1, t.2.2.2) d' (m - t.2.1) ≠ 0}.Finite) :
    ∀ (d : D) (m : J →₀ ℕ),
      (if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
        ∑ᶠ s : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
          (bulkKoszulSign θ (s.1.2.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1.1.1 s.1.2.1 q.1).coeff q.2) •
              (localizedZ F ^ q.1.2 * f (q.1.1, q.2) s.1.1.2 s.1.2.2 :
                LocalizedBorelLoopCohomology F ℂ)))
      = ∑ᶠ t : D × (J →₀ ℕ) × ((B × ℕ) × ℕ),
          if h : ∃ d', d = t.1 + d' then
            (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
                bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
                else 0 : ℤ) : ℂ) * ((p t.1 t.2.1 t.2.2.1).coeff t.2.2.2)) •
              (localizedZ F ^ t.2.2.1.2 * f (t.2.2.1.1, t.2.2.2) h.choose (m - t.2.1))
          else 0 := by
  intro d m
  exact convolution_master_eq_single θ hcancel (fun d0 m0 (q : (B × ℕ) × ℕ) => (p d0 m0 q.1).coeff q.2)
    (fun d' m2 (q : (B × ℕ) × ℕ) => localizedZ F ^ q.1.2 * f (q.1.1, q.2) d' m2)
    (fun d0 m0 => finite_coeff_ne_zero_set (p d0 m0)) (hfin d m)

end HodgeAtoms

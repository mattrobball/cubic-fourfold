module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.convolution_value
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.frame_values.linear_combination
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.frame_values.weight
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api

public section

namespace HodgeAtoms

open scoped Classical in
/-- The convolution formula for the exponents of the centres, whose second coordinate is not
shifted by the curve classes. -/
theorem fourierConvolutionValue_prod_def {L D I J H : Type} [AddCommGroup L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (coord : D → L)
    (f : I × ℕ → (L × ℤ) → (J →₀ ℕ) → Polynomial H)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ)) (l : L × ℤ) (m : J →₀ ℕ) :
    FourierConvolutionValue bulk (fun d => (coord d, (0 : ℤ))) f p l m =
      if ∃ j, Odd (bulk j) ∧ 1 < m j then 0 else
      ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (I × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            ((Polynomial.X : Polynomial H) ^ q.1.2 *
              f (q.1.1, q.2) (l.1 - coord s.1, l.2) s.2.1.2)) := by
  have hsub : ∀ d, l - (coord d, (0 : ℤ)) = (l.1 - coord d, l.2) := fun d =>
    Prod.ext rfl (sub_zero _)
  rw [fourierConvolutionValue_def]
  simp only [hsub]

/-- A constant input at the zero class and the trivial monomial is homogeneous. -/
theorem fourierPositiveInputWeight_constant {D J I : Type} [Zero D] (curve : D → ℤ)
    (hcurve0 : curve 0 = 0) (θ : J → ℤ) (degree : I → ℕ) (n : ℕ) (r : I →₀ Polynomial ℂ)
    (hr : ∀ a k, (r a).coeff k ≠ 0 → degree a + 2 * k = n)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hp0 : p 0 0 = Finsupp.mapDomain (fun a => (a, 0)) r)
    (hp : ∀ d m, ¬ (d = 0 ∧ m = 0) → p d m = 0) :
    FourierPositiveInputWeight curve θ degree (n : ℤ) p := by
  classical
  have hmap : ∀ (a : I) (z : ℕ), (Finsupp.mapDomain (fun a => (a, 0)) r) (a, z) =
      if z = 0 then r a else 0 := by
    intro a z
    by_cases hz : z = 0
    · subst hz
      rw [if_pos rfl]
      exact Finsupp.mapDomain_apply_of_injective (f := fun a : I => (a, 0))
        (fun a b hab => congrArg Prod.fst hab) r a
    · rw [if_neg hz]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨b, hb⟩ => hz (congrArg Prod.snd hb).symm
  rw [fourierPositiveInputWeight_iff]
  refine ⟨fun d m hodd => hp d m ?_, fun d m a z k hk => ?_⟩
  · rintro ⟨-, rfl⟩
    obtain ⟨j, -, hj⟩ := hodd
    exact absurd hj (by simp)
  · by_cases hdm : d = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hdm
      rw [hp0, hmap] at hk
      by_cases hz : z = 0
      · subst hz
        rw [if_pos rfl] at hk
        have h1 : (degree a : ℤ) + 2 * (k : ℤ) = (n : ℤ) := by exact_mod_cast hr a k hk
        rw [hcurve0, Finsupp.sum_zero_index]
        push_cast
        omega
      · rw [if_neg hz, Polynomial.coeff_zero] at hk
        exact absurd rfl hk
    · rw [hp d m hdm, Finsupp.zero_apply, Polynomial.coeff_zero] at hk
      exact absurd rfl hk

open scoped Classical in
/-- The algebra behind the frame values: if the values of every input are its convolutions with
fixed families supported in cones, then the values of a scalar combination of constant inputs are
the scalar combinations of the values of the constant inputs. The geometric notions enter only as
predicates. -/
theorem frameValues_of_convolution {Λ D J HX HT HZ Rat BX BT BZ : Type} [AddCommGroup Λ]
    [AddCommMonoid D] [LinearOrder J] [Ring HX] [Algebra ℂ HX] [Ring HT] [Algebra ℂ HT] [Ring HZ]
    [Algebra ℂ HZ] {N K n : ℕ} (θ : J → ℤ) (coord : D → Λ) (hcoord0 : coord 0 = 0)
    (hinj : Function.Injective coord) (CX Ct QW : Set Λ)
    (hconeX : ∀ l, {d : D | l - coord d ∈ CX}.Finite)
    (hconeT : ∀ l, {d : D | l - coord d ∈ Ct}.Finite)
    (hconeZ : ∀ l, {d : D | l - coord d ∈ QW}.Finite)
    (curve : D → ℤ) (hcurve0 : curve 0 = 0) (degree : Fin N → ℕ)
    (Input : ℤ → (D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ Polynomial ℂ)) → Rat → Prop)
    (hexists : ∀ w p, FourierPositiveInputWeight curve θ degree w p → ∃ R, Input w p R)
    (Images : Rat → BX → BT → BZ → Prop)
    (SolX : (Λ → (J →₀ ℕ) → Polynomial HX) → BX → Prop)
    (SolT : (Λ → (J →₀ ℕ) → Polynomial HT) → BT → Prop)
    (SolZ : Fin n → ((Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ) → BZ → Prop)
    (GX : ℤ → (Λ → (J →₀ ℕ) → Polynomial HX) → Prop)
    (GT : ℤ → (Λ → (J →₀ ℕ) → Polynomial HT) → Prop)
    (GZ : ℤ → ((Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ) → Prop)
    (Vx : Fin N × ℕ → Λ → (J →₀ ℕ) → Polynomial HX)
    (Vt : Fin N × ℕ → Λ → (J →₀ ℕ) → Polynomial HT)
    (Uz : Fin N × ℕ → Fin n → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ)
    (hfX : ∀ a l m, l ∉ CX → Vx a l m = 0) (hfT : ∀ a l m, l ∉ Ct → Vt a l m = 0)
    (hfZ : ∀ a j l m, l.1 ∉ QW → Uz a j l m = 0)
    (hvalues : ∀ w p R, Input w p R → ∃ (bx : BX) (bt : BT) (cz : BZ)
        (vx : Λ → (J →₀ ℕ) → Polynomial HX) (vt : Λ → (J →₀ ℕ) → Polynomial HT)
        (uz : Fin n → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ),
        Images R bx bt cz ∧ SolX vx bx ∧ SolT vt bt ∧ (∀ j, SolZ j (uz j) cz) ∧
        GX w vx ∧ GT w vt ∧ (∀ j, GZ w (uz j)) ∧
        (∀ l m, vx l m = FourierConvolutionValue θ coord Vx p l m) ∧
        (∀ l m, vt l m = FourierConvolutionValue θ coord Vt p l m) ∧
        (∀ j l m, uz j l m =
          FourierConvolutionValue θ (fun d : D => (coord d, (0 : ℤ))) (fun a => Uz a j) p l m))
    (r : Fin K → Fin N →₀ Polynomial ℂ) (deg : Fin K → ℕ)
    (hr : ∀ i a k, (r i a).coeff k ≠ 0 → degree a + 2 * k = deg i)
    (Lead : Fin K → (Λ → (J →₀ ℕ) → Polynomial HT) → Prop)
    (hlead : ∀ i R bx bt cz vt, Input (deg i) (fun d m => if d = 0 ∧ m = 0 then
        Finsupp.mapDomain (fun a => (a, 0)) (r i) else 0) R → Images R bx bt cz → SolT vt bt →
      GT (deg i) vt → Lead i vt) :
    ∃ (vx : Fin K → Λ → (J →₀ ℕ) → Polynomial HX) (vt : Fin K → Λ → (J →₀ ℕ) → Polynomial HT)
      (uz : Fin K → Fin n → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ),
      (∀ i, Lead i (vt i) ∧ GX (deg i) (vx i) ∧ GT (deg i) (vt i) ∧ ∀ j, GZ (deg i) (uz i j)) ∧
      ∀ (w : ℤ) (c : Fin K → D → (J →₀ ℕ) → Polynomial ℂ),
        (∀ i, FourierChamberScalarWeight Set.univ curve θ (w - deg i) (c i)) →
      ∃ (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ Polynomial ℂ)) (R : Rat) (bx : BX) (bt : BT) (cz : BZ)
        (vx' : Fin K → Λ → (J →₀ ℕ) → Polynomial HX) (vt' : Fin K → Λ → (J →₀ ℕ) → Polynomial HT)
        (uz' : Fin K → Fin n → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HZ),
        (∀ d m a n, p d m (a, n) = ∑ i : Fin K, Polynomial.C ((c i d m).coeff n) * r i a) ∧
        Input w p R ∧ Images R bx bt cz ∧ SolX (fun l m => ∑ i, vx' i l m) bx ∧
        SolT (fun l m => ∑ i, vt' i l m) bt ∧ (∀ j, SolZ j (fun l m => ∑ i, uz' i j l m) cz) ∧
        ∀ i, (∃ scalar : Λ → (J →₀ ℕ) → Polynomial ℂ, FourierCoefficientReindex coord (c i) scalar ∧
            FourierChamberScalarAction θ scalar (vx i) (vx' i) ∧
            FourierChamberScalarAction θ scalar (vt i) (vt' i)) ∧
          ∃ scalar : (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            FourierCoefficientReindex (fun d : D => (coord d, (0 : ℤ))) (c i) scalar ∧
            ∀ j, FourierChamberScalarAction θ scalar (uz i j) (uz' i j) := by
  have hinjZ : Function.Injective (fun d : D => (coord d, (0 : ℤ))) := fun d d' hdd =>
    hinj (congrArg Prod.fst hdd)
  choose R0 hR0 using fun i => hexists (deg i) (fun d m => if d = 0 ∧ m = 0 then
    Finsupp.mapDomain (fun a => (a, 0)) (r i) else 0)
    (fourierPositiveInputWeight_constant curve hcurve0 θ degree (deg i) (r i) (hr i) _
      (if_pos ⟨rfl, rfl⟩) fun d m hdm => if_neg hdm)
  choose bx0 bt0 cz0 vx0 vt0 uz0 hI0 hX0 hT0 hZ0 hGX0 hGT0 hGZ0 hfx0 hft0 hfz0 using
    fun i => hvalues _ _ _ (hR0 i)
  refine ⟨vx0, vt0, uz0, fun i => ⟨hlead i _ _ _ _ _ (hR0 i) (hI0 i) (hT0 i) (hGT0 i), hGX0 i,
    hGT0 i, hGZ0 i⟩, fun w c hc => ?_⟩
  choose pc hpc using fun i => exists_scalarMultipleInput (c i) (r i)
  have hp : ∀ (d : D) (m : J →₀ ℕ) (a : Fin N) (z : ℕ), (∑ i, pc i d m) (a, z) =
      ∑ i : Fin K, Polynomial.C ((c i d m).coeff z) * r i a := by
    intro d m a z
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => hpc i d m a z
  obtain ⟨R, hR⟩ := hexists w (fun d m => ∑ i, pc i d m)
    (fourierPositiveInputWeight_linear_combination curve θ degree w deg r hr c hc _ hp)
  obtain ⟨bx, bt, cz, vx, vt, uz, hI, hX, hT, hZ, -, -, -, hfx, hft, hfz⟩ := hvalues w _ R hR
  choose sc hsc using fun i => fourierCoefficientReindex_exists_of_injective hinj (c i)
  choose scZ hscZ using fun i => fourierCoefficientReindex_exists_of_injective hinjZ (c i)
  have hLX := fourierConvolutionValue_linear_combination θ coord hcoord0 CX hconeX Vx hfX
    r c sc hsc pc hpc _ hp
  have hLT := fourierConvolutionValue_linear_combination θ coord hcoord0 Ct hconeT Vt hfT
    r c sc hsc pc hpc _ hp
  have hLZ := fun j : Fin n => fourierConvolutionValue_linear_combination θ
    (fun d : D => (coord d, (0 : ℤ))) (Prod.ext hcoord0 rfl) {l : Λ × ℤ | l.1 ∈ QW}
    (fun l => hconeZ l.1) (fun a => Uz a j) (fun a l m hl => hfZ a j l m hl)
    r c scZ hscZ pc hpc _ hp
  refine ⟨fun d m => ∑ i, pc i d m, R, bx, bt, cz,
    fun i => FourierConvolutionValue θ coord Vx (pc i),
    fun i => FourierConvolutionValue θ coord Vt (pc i),
    fun i j => FourierConvolutionValue θ (fun d : D => (coord d, (0 : ℤ))) (fun a => Uz a j) (pc i),
    hp, hR, hI, ?_, ?_, fun j => ?_, fun i => ⟨⟨sc i, hsc i, ?_, ?_⟩, scZ i, hscZ i, fun j => ?_⟩⟩
  · have e : (fun l m => ∑ i, FourierConvolutionValue θ coord Vx (pc i) l m) = vx :=
      funext₂ fun l m => ((hfx l m).trans (hLX.1 l m)).symm
    rw [e]
    exact hX
  · have e : (fun l m => ∑ i, FourierConvolutionValue θ coord Vt (pc i) l m) = vt :=
      funext₂ fun l m => ((hft l m).trans (hLT.1 l m)).symm
    rw [e]
    exact hT
  · have e : (fun l m => ∑ i, FourierConvolutionValue θ (fun d : D => (coord d, (0 : ℤ)))
        (fun a => Uz a j) (pc i) l m) = uz j :=
      funext₂ fun l m => ((hfz j l m).trans ((hLZ j).1 l m)).symm
    rw [e]
    exact hZ j
  · exact (funext₂ (hfx0 i) : vx0 i = _) ▸ hLX.2 i
  · exact (funext₂ (hft0 i) : vt0 i = _) ▸ hLT.2 i
  · exact (funext₂ (hfz0 i j) : uz0 i j = _) ▸ (hLZ j).2 i

end HodgeAtoms

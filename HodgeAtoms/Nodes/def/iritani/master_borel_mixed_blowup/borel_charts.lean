module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

public section

namespace HodgeAtoms

/-- Glue a homeomorphism from compatible chart open embeddings covering both sides. -/
theorem exists_homeomorph_of_charts {A B J : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : J → Type*} [∀ i, TopologicalSpace (X i)]
    {c : ∀ i, X i → A} {d : ∀ i, X i → B}
    (hc : ∀ i, Topology.IsOpenEmbedding (c i)) (hd : ∀ i, Topology.IsOpenEmbedding (d i))
    (hcovA : (⋃ i, Set.range (c i)) = Set.univ) (hcovB : (⋃ i, Set.range (d i)) = Set.univ)
    (hagree : ∀ (i j) (x : X i) (y : X j), c i x = c j y ↔ d i x = d j y) :
    ∃ f : A ≃ₜ B, ∀ i x, f (c i x) = d i x := by
  have keyA : ∀ a : A, ∃ i x, c i x = a := by
    intro a
    have ha : a ∈ ⋃ i, Set.range (c i) := by rw [hcovA]; exact Set.mem_univ a
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    obtain ⟨x, hx⟩ := hi
    exact ⟨i, x, hx⟩
  have keyB : ∀ b : B, ∃ i y, d i y = b := by
    intro b
    have hb : b ∈ ⋃ i, Set.range (d i) := by rw [hcovB]; exact Set.mem_univ b
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hb
    obtain ⟨y, hy⟩ := hi
    exact ⟨i, y, hy⟩
  choose idx cx hf using keyA
  choose jdx dx hg using keyB
  have hf_eq : ∀ i x, (fun a => d (idx a) (cx a)) (c i x) = d i x := by
    intro i x
    exact (hagree (idx (c i x)) i (cx (c i x)) x).1 (hf (c i x))
  have hg_eq : ∀ i y, (fun b => c (jdx b) (dx b)) (d i y) = c i y := by
    intro i y
    exact (hagree (jdx (d i y)) i (dx (d i y)) y).2 (hg (d i y))
  have hcont : Continuous fun a => d (idx a) (cx a) := by
    refine continuous_of_continuousOn_iUnion_of_isOpen
      (s := fun i => Set.range (c i)) ?_ (fun i => (hc i).isOpen_range) hcovA
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have heq2 : (Set.range (c i)).domRestrict (fun a => d (idx a) (cx a)) =
        d i ∘ ((hc i).isEmbedding.toHomeomorph).symm := by
      funext ⟨a, ha⟩
      simp only [Set.domRestrict_apply, Function.comp_apply]
      have hy : c i (((hc i).isEmbedding.toHomeomorph).symm ⟨a, ha⟩) = a := by
        have h := congrArg Subtype.val
          (((hc i).isEmbedding.toHomeomorph).apply_symm_apply ⟨a, ha⟩)
        rw [Topology.IsEmbedding.toHomeomorph_apply_coe] at h
        exact h
      conv_lhs => rw [← hy]
      exact hf_eq i _
    rw [heq2]
    exact (hd i).continuous.comp (hc i).isEmbedding.toHomeomorph.symm.continuous
  have hcontInv : Continuous fun b => c (jdx b) (dx b) := by
    refine continuous_of_continuousOn_iUnion_of_isOpen
      (s := fun i => Set.range (d i)) ?_ (fun i => (hd i).isOpen_range) hcovB
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have heq2 : (Set.range (d i)).domRestrict (fun b => c (jdx b) (dx b)) =
        c i ∘ ((hd i).isEmbedding.toHomeomorph).symm := by
      funext ⟨b, hb⟩
      simp only [Set.domRestrict_apply, Function.comp_apply]
      have hy : d i (((hd i).isEmbedding.toHomeomorph).symm ⟨b, hb⟩) = b := by
        have h := congrArg Subtype.val
          (((hd i).isEmbedding.toHomeomorph).apply_symm_apply ⟨b, hb⟩)
        rw [Topology.IsEmbedding.toHomeomorph_apply_coe] at h
        exact h
      conv_lhs => rw [← hy]
      exact hg_eq i _
    rw [heq2]
    exact (hc i).continuous.comp (hd i).isEmbedding.toHomeomorph.symm.continuous
  refine ⟨⟨⟨fun a => d (idx a) (cx a), fun b => c (jdx b) (dx b), ?_, ?_⟩, hcont, hcontInv⟩, ?_⟩
  · intro a
    show (fun b => c (jdx b) (dx b)) (d (idx a) (cx a)) = a
    rw [hg_eq (idx a) (cx a)]
    exact hf a
  · intro b
    show (fun a => d (idx a) (cx a)) (c (jdx b) (dx b)) = b
    rw [hf_eq (jdx b) (dx b)]
    exact hg b
  · intro i x
    exact hf_eq i x

/-- The normalized homogeneous-coordinate charts `(w, y) ↦ [(insertNth i 1 w), y]` of a finite
Borel stage are open embeddings which cover it and meet exactly along the torus. -/
theorem exists_borelCharts (Y : Type*) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (m : ℕ) :
    ∃ c : Fin (m + 1) → (Fin m → ℂ) × Y → borelApproximation Y m,
      (∀ i, Topology.IsOpenEmbedding (c i)) ∧ (⋃ i, Set.range (c i)) = Set.univ ∧
      (∀ (i j : Fin (m + 1)) (p q : (Fin m → ℂ) × Y), c i p = c j q ↔
        ∃ t : ℂˣ, (t : ℂ) • (j.insertNth 1 q.1 : Fin (m + 1) → ℂ) = i.insertNth 1 p.1 ∧
          t • q.2 = p.2) ∧
      (∀ (i : Fin (m + 1)) (p : (Fin m → ℂ) × Y),
        ∃ v : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ),
          (v : Fin (m + 1) → ℂ) = i.insertNth 1 p.1 ∧
            c i p = TauCeti.BalancedProduct.mk ℂˣ v p.2) := by
  let vec : Fin (m + 1) → (Fin m → ℂ) → Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ) := fun i w =>
    ⟨i.insertNth 1 w, by
      intro h
      have hi := congrFun h i
      simp at hi⟩
  let c : Fin (m + 1) → (Fin m → ℂ) × Y → borelApproximation Y m :=
    fun i p => TauCeti.BalancedProduct.mk ℂˣ (vec i p.1) p.2
  have hemb : ∀ i, Topology.IsOpenEmbedding (c i) := by
    intro i
    let invAt : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ) × Y → (Fin m → ℂ) × Y :=
      fun p => ((borelUnit (p.1.1 i))⁻¹ • (fun j => p.1.1 (i.succAbove j)),
        (borelUnit (p.1.1 i))⁻¹ • p.2)
    have hmk : ∀ (p : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ) × Y), p.1.1 i ≠ 0 →
        (TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 : borelApproximation Y m) =
          c i (invAt p) := by
      rintro ⟨v, y⟩ hv
      refine Quotient.sound ⟨borelUnit (v.1 i), Prod.ext (Subtype.ext ?_) ?_⟩
      · funext k
        refine Fin.succAboveCases i ?_ ?_ k
        · simp [vec, invAt, Units.smul_def, Pi.smul_apply, smul_eq_mul, borelUnit_val hv]
        · intro j
          simp [vec, invAt, Units.smul_def, Pi.smul_apply, smul_eq_mul, borelUnit_val hv,
            Units.val_inv_eq_inv_val, ← mul_assoc, mul_inv_cancel₀ hv]
      · simp [invAt, smul_smul]
    have hsmul : ∀ (t : ℂˣ) (w : Fin m → ℂ) (y : Y), invAt (t • vec i w, t • y) = (w, y) := by
      intro t w y
      have hl : (t • vec i w).1 i = (t : ℂ) := by
        simp [vec, Units.smul_def, Pi.smul_apply]
      have hu : borelUnit ((t • vec i w).1 i) = t :=
        Units.ext (by rw [borelUnit_val (by rw [hl]; exact t.ne_zero), hl])
      refine Prod.ext ?_ ?_
      · funext j
        change (borelUnit ((t • vec i w).1 i))⁻¹ • (t • vec i w).1 (i.succAbove j) = w j
        rw [hu]
        simp [vec, Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]
      · change (borelUnit ((t • vec i w).1 i))⁻¹ • t • y = y
        rw [hu, inv_smul_smul]
    have hq := isOpenQuotientMap_balancedProductMk (G := ℂˣ)
      (E := Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ)) (A := Y)
    have hvec : Continuous (vec i) := by
      refine Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_pi fun k => ?_)
      refine Fin.succAboveCases i ?_ ?_ k
      · simpa [vec] using continuous_const
      · intro j
        simpa [vec] using continuous_apply j
    have hcont : Continuous (c i) := by
      have hchart : c i =
          fun p => TauCeti.BalancedProduct.mk ℂˣ (vec i p.1) p.2 := rfl
      rw [hchart]
      exact hq.continuous.comp ((hvec.comp continuous_fst).prodMk continuous_snd)
    have hinj : Function.Injective (c i) := by
      have hchart : ∀ p : (Fin m → ℂ) × Y, c i p =
          TauCeti.BalancedProduct.mk ℂˣ (vec i p.1) p.2 := fun p => rfl
      intro a b hab
      rw [hchart a, hchart b] at hab
      obtain ⟨t, ht⟩ := Quotient.exact hab
      have hf : t • vec i b.1 = vec i a.1 := congrArg Prod.fst ht
      have hs : t • b.2 = a.2 := congrArg Prod.snd ht
      have h1 := hsmul t b.1 b.2
      have h2 := hsmul (1 : ℂˣ) a.1 a.2
      simp only [one_smul] at h2
      rw [hf, hs] at h1
      exact h2.symm.trans h1
    refine .of_continuous_injective_isOpenMap hcont hinj ?_
    intro W hW
    refine hq.isQuotientMap.isOpen_preimage.1 ?_
    have hi_cont : Continuous fun p : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ) × Y => p.1.1 i :=
      (continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst)
    have hD : IsOpen {p : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ) × Y | p.1.1 i ≠ 0} :=
      isOpen_ne_fun hi_cont continuous_const
    have hu : ContinuousOn (fun p : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ) × Y =>
          (borelUnit (p.1.1 i))⁻¹) {p | p.1.1 i ≠ 0} :=
      (continuousOn_borelUnit.comp hi_cont.continuousOn fun _ hp => hp).inv
    have hρ : ContinuousOn invAt
        {p : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ) × Y | p.1.1 i ≠ 0} := by
      refine ContinuousOn.prodMk ?_ (hu.smul continuous_snd.continuousOn)
      refine continuousOn_pi.2 fun j => ?_
      exact hu.smul ((continuous_apply _).comp
        (continuous_subtypeVal.comp continuous_fst)).continuousOn
    convert hρ.isOpen_inter_preimage hD hW using 1
    ext p
    constructor
    · rintro ⟨a, ha, hap⟩
      obtain ⟨t, ht⟩ := Quotient.exact hap.symm
      have h₁ : t • vec i a.1 = p.1 := congrArg Prod.fst ht
      have h₂ : t • a.2 = p.2 := congrArg Prod.snd ht
      refine ⟨?_, ?_⟩
      · change p.1.1 i ≠ 0
        rw [← h₁]
        simp [vec, Units.smul_def, Pi.smul_apply, Units.ne_zero t]
      · have h3 := hsmul t a.1 a.2
        rw [h₁, h₂] at h3
        change invAt (p.1, p.2) ∈ W
        rw [h3]
        exact ha
    · rintro ⟨hp, hpW⟩
      exact ⟨invAt p, hpW, (hmk p hp).symm⟩
  have hcov : (⋃ i, Set.range (c i)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    refine Quotient.inductionOn x ?_
    rintro ⟨v, y⟩
    have hv : v.1 ≠ (0 : Fin (m + 1) → ℂ) := v.2
    obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), v.1 i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    let u : ℂˣ := Units.mk0 (v.1 i) hi
    let t : ℂˣ := u⁻¹
    let v' : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ) := t • v
    let w : Fin (m + 1) → ℂ := v'.1
    let c : Fin m → ℂ := fun j => w (i.succAbove j)
    let ins : Fin (m + 1) → ℂ :=
      Fin.insertNth (α := fun _ : Fin (m + 1) => ℂ) i 1 c
    have hwi : w i = 1 := by
      change (v.1 i)⁻¹ * v.1 i = 1
      exact inv_mul_cancel₀ hi
    have hvec : ins = w := by
      funext j
      have hi' : ins i = w i := by
        simp [ins, hwi]
      have hsucc : ∀ j, ins (i.succAbove j) = w (i.succAbove j) := by
        intro j
        simp [ins, c]
      exact Fin.succAboveCases i hi' hsucc j
    have hv' : (⟨ins, by
        change ins ≠ 0
        intro h
        have hi0 := congrFun h i
        simp [ins] at hi0⟩ : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ)) = v' :=
      Subtype.ext hvec
    refine Set.mem_iUnion.2 ⟨i, Set.mem_range.2 ⟨(c, t • y), ?_⟩⟩
    change TauCeti.BalancedProduct.mk ℂˣ
        (⟨ins, by
          change ins ≠ 0
          intro h
          have hi0 := congrFun h i
          simp [ins] at hi0⟩ : Units.nonZeroSubMul ℂ (Fin (m + 1) → ℂ)) (t • y) =
      TauCeti.BalancedProduct.mk ℂˣ v y
    rw [hv']
    calc
      _ = TauCeti.BalancedProduct.mk ℂˣ v (t⁻¹ • (t • y)) :=
        TauCeti.BalancedProduct.mk_smul_left t v (t • y)
      _ = _ := by simp
  refine ⟨c, hemb, hcov, fun i j p q => ?_, fun i p => ⟨vec i p.1, rfl, rfl⟩⟩
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Quotient.exact h
    exact ⟨t, congrArg (fun z => (z.1 : Fin (m + 1) → ℂ)) ht, congrArg Prod.snd ht⟩
  · rintro ⟨t, h1, h2⟩
    exact Quotient.sound ⟨t, Prod.ext (Subtype.ext h1) h2⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
public import Mathlib.Topology.UnitInterval

public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The chart of the Seidel space over `[1,0]`: classes with a representative whose first
coordinate is nonzero. -/
@[blueprint "seidel_chart_zero"]
def seidelChartZero : Set (SeidelSpace k Y) :=
  (fun p : SeidelVector × Y => seidelMk k p.1 p.2) '' {p | p.1.val 0 ≠ 0}

/-- The chart of the Seidel space over `[0,1]`: classes with a representative whose second
coordinate is nonzero. -/
@[blueprint "seidel_chart_infinity"]
def seidelChartInfinity : Set (SeidelSpace k Y) :=
  (fun p : SeidelVector × Y => seidelMk k p.1 p.2) '' {p | p.1.val 1 ≠ 0}

/-- A class represented by `v` lies in the zero chart exactly when the first coordinate of `v`
is nonzero. -/
@[blueprint "seidel_chart_zero_mk_iff"]
theorem seidelChartZero_mk_iff {v : SeidelVector} {y : Y} :
    seidelMk k v y ∈ seidelChartZero k Y ↔ v.val 0 ≠ 0 := by
  constructor
  · rintro ⟨⟨v', y'⟩, hv', h⟩
    letI := cocharacterTwistAction k Y
    change TauCeti.BalancedProduct.mk ℂˣ v' y' = TauCeti.BalancedProduct.mk ℂˣ v y at h
    rw [TauCeti.BalancedProduct.mk_eq_mk_iff] at h
    obtain ⟨s, hs, -⟩ := h
    intro h0
    apply hv'
    have e1 : (s • v).val 0 = (s : ℂ) * v.val 0 := rfl
    rw [← hs, e1, h0, mul_zero]
  · intro hv
    exact ⟨(v, y), hv, rfl⟩

/-- A class represented by `v` lies in the infinity chart exactly when the second coordinate
of `v` is nonzero. -/
@[blueprint "seidel_chart_infinity_mk_iff"]
theorem seidelChartInfinity_mk_iff {v : SeidelVector} {y : Y} :
    seidelMk k v y ∈ seidelChartInfinity k Y ↔ v.val 1 ≠ 0 := by
  constructor
  · rintro ⟨⟨v', y'⟩, hv', h⟩
    letI := cocharacterTwistAction k Y
    change TauCeti.BalancedProduct.mk ℂˣ v' y' = TauCeti.BalancedProduct.mk ℂˣ v y at h
    rw [TauCeti.BalancedProduct.mk_eq_mk_iff] at h
    obtain ⟨s, hs, -⟩ := h
    intro h1
    apply hv'
    have e1 : (s • v).val 1 = (s : ℂ) * v.val 1 := rfl
    rw [← hs, e1, h1, mul_zero]
  · intro hv
    exact ⟨(v, y), hv, rfl⟩

/-- The zero chart is open in the Seidel space. -/
@[blueprint "seidel_chart_zero_open"]
theorem seidelChartZero_open : IsOpen (seidelChartZero k Y) := by
  have hpre : (fun p : SeidelVector × Y => seidelMk k p.1 p.2) ⁻¹' seidelChartZero k Y =
      {p | p.1.val 0 ≠ 0} := by
    ext ⟨v, y⟩
    exact seidelChartZero_mk_iff k Y
  have hq : Topology.IsQuotientMap (fun p : SeidelVector × Y => seidelMk k p.1 p.2) :=
    isQuotientMap_quotient_mk'
  rw [← hq.isOpen_preimage, hpre]
  exact isOpen_ne_fun (f := fun p : SeidelVector × Y => p.1.val 0)
    ((continuous_apply (0 : Fin 2)).comp (continuous_subtypeVal.comp continuous_fst)) continuous_const

/-- The infinity chart is open in the Seidel space. -/
@[blueprint "seidel_chart_infinity_open"]
theorem seidelChartInfinity_open : IsOpen (seidelChartInfinity k Y) := by
  have hpre : (fun p : SeidelVector × Y => seidelMk k p.1 p.2) ⁻¹' seidelChartInfinity k Y =
      {p | p.1.val 1 ≠ 0} := by
    ext ⟨v, y⟩
    exact seidelChartInfinity_mk_iff k Y
  have hq : Topology.IsQuotientMap (fun p : SeidelVector × Y => seidelMk k p.1 p.2) :=
    isQuotientMap_quotient_mk'
  rw [← hq.isOpen_preimage, hpre]
  exact isOpen_ne_fun (f := fun p : SeidelVector × Y => p.1.val 1)
    ((continuous_apply (1 : Fin 2)).comp (continuous_subtypeVal.comp continuous_fst)) continuous_const

/-- The two charts cover the Seidel space. -/
@[blueprint "seidel_chart_cover"]
theorem seidelChartZero_union : seidelChartZero k Y ∪ seidelChartInfinity k Y = Set.univ := by
  apply Set.eq_univ_of_forall
  intro e
  obtain ⟨⟨v, y⟩, rfl⟩ : ∃ p : SeidelVector × Y, seidelMk k p.1 p.2 = e :=
    ⟨e.out, Quotient.out_eq e⟩
  by_cases h0 : v.val 0 = 0
  · right
    rw [seidelChartInfinity_mk_iff]
    intro h1
    have h1' : v.val 1 = 0 := h1
    exact v.property (funext fun i => by fin_cases i <;> simp [h0, h1'])
  · left
    rw [seidelChartZero_mk_iff]
    exact h0

end

section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map out of the image of a saturated open set under a quotient map is continuous when it
agrees on representatives with a map continuous on that open set. -/
@[blueprint "continuous_subtype_quotient_of_isQuotientMap"]
theorem continuous_subtype_quotient_of_isQuotientMap {q : X → Y}
    (hq : Topology.IsQuotientMap q) {A : Set X} (hA : IsOpen A)
    (hsat : ∀ ⦃a x : X⦄, a ∈ A → q x = q a → x ∈ A)
    {F : X → Z} (hF : ContinuousOn F A) {g : ↥(q '' A) → Z}
    (hg : ∀ a (ha : a ∈ A), g ⟨q a, Set.mem_image_of_mem q ha⟩ = F a) : Continuous g := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_induced_iff]
  refine ⟨Subtype.val '' (g ⁻¹' W), ?_, Set.preimage_image_eq _ Subtype.val_injective⟩
  rw [← hq.isOpen_preimage]
  have hset : q ⁻¹' (Subtype.val '' (g ⁻¹' W)) = A ∩ F ⁻¹' W := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hzW, hzx⟩ := hx
      obtain ⟨a, haA, ha⟩ := z.2
      have hxA : x ∈ A := hsat haA (by rw [← hzx, ← ha])
      refine ⟨hxA, ?_⟩
      show F x ∈ W
      rw [← hg x hxA]
      have hz3 : (⟨q x, Set.mem_image_of_mem q hxA⟩ : ↥(q '' A)) = z := Subtype.ext hzx.symm
      rw [hz3]
      exact hzW
    · intro hx
      obtain ⟨hxA, hxW⟩ := hx
      exact ⟨⟨q x, Set.mem_image_of_mem q hxA⟩, by
        show g ⟨q x, Set.mem_image_of_mem q hxA⟩ ∈ W
        rw [hg x hxA]; exact hxW, rfl⟩
  rw [hset]
  have h1 : IsOpen ((fun x : ↥A => F x.1) ⁻¹' W) :=
    continuous_def.mp (continuousOn_iff_continuous_domRestrict.mp hF) W hW
  have h2 : (Subtype.val '' ((fun x : ↥A => F x.1) ⁻¹' W)) = A ∩ F ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨a, haW, rfl⟩
      exact ⟨a.2, haW⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  rw [← h2]
  exact hA.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp h1

end

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The residual torus action preserves the zero chart. -/
instance seidelChartZeroAction : MulAction (Bool → ℂˣ) ↥(seidelChartZero k Y) where
  smul t e := ⟨t • e.1, by
    obtain ⟨⟨v, y⟩, hv0, hv⟩ := e.2
    refine ⟨(scaleSecondCoordinate (t false) v, t true • y), hv0, ?_⟩
    rw [← hv]
    rfl⟩
  one_smul e := Subtype.ext (one_smul (Bool → ℂˣ) e.1)
  mul_smul a b e := Subtype.ext (mul_smul a b e.1)

/-- The residual torus action preserves the infinity chart. -/
instance seidelChartInfinityAction : MulAction (Bool → ℂˣ) ↥(seidelChartInfinity k Y) where
  smul t e := ⟨t • e.1, by
    obtain ⟨⟨v, y⟩, hv1, hv⟩ := e.2
    refine ⟨(scaleSecondCoordinate (t false) v, t true • y), ?_, ?_⟩
    · show (t false : ℂ) * v.val 1 ≠ 0
      exact mul_ne_zero (t false).ne_zero hv1
    · rw [← hv]
      rfl⟩
  one_smul e := Subtype.ext (one_smul (Bool → ℂˣ) e.1)
  mul_smul a b e := Subtype.ext (mul_smul a b e.1)

/-- The residual torus action on the zero chart is continuous. -/
instance seidelChartZeroAction_continuousSMul :
    ContinuousSMul (Bool → ℂˣ) ↥(seidelChartZero k Y) :=
  letI := seidelSpaceAction_continuousSMul k Y
  ⟨Continuous.subtype_mk
    ((continuous_smul.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd)) :
      Continuous fun p : (Bool → ℂˣ) × ↥(seidelChartZero k Y) => p.1 • p.2.1))
    _⟩

/-- The residual torus action on the infinity chart is continuous. -/
instance seidelChartInfinityAction_continuousSMul :
    ContinuousSMul (Bool → ℂˣ) ↥(seidelChartInfinity k Y) :=
  letI := seidelSpaceAction_continuousSMul k Y
  ⟨Continuous.subtype_mk
    ((continuous_smul.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd)) :
      Continuous fun p : (Bool → ℂˣ) × ↥(seidelChartInfinity k Y) => p.1 • p.2.1))
    _⟩

/-- The Boolean torus action on the zero chart is the ambient action on the underlying
point. -/
@[blueprint "seidel_chart_zero_smul_val"]
theorem seidelChartZero_smul_val (t : Bool → ℂˣ) (e : ↥(seidelChartZero k Y)) :
    (t • e).1 = t • e.1 := rfl

/-- The Boolean torus action on the infinity chart is the ambient action on the underlying
point. -/
@[blueprint "seidel_chart_infinity_smul_val"]
theorem seidelChartInfinity_smul_val (t : Bool → ℂˣ) (e : ↥(seidelChartInfinity k Y)) :
    (t • e).1 = t • e.1 := rfl

/-- The projection of the zero chart to `Y`: in a representative `(v, y)` it is
`v₀^{-k} • y`, where `v₀` is the first coordinate of `v`. -/
@[blueprint "seidel_chart_proj_zero"]
def seidelChartProjZero : ↥(seidelChartZero k Y) → Y := fun e =>
  (Units.mk0 ((Classical.choose e.2).1.val 0) (Classical.choose_spec e.2).1) ^ (-k) •
    (Classical.choose e.2).2

/-- The projection of the zero chart at a representative `(v, y)` is `v₀^{-k} • y`. -/
@[blueprint "seidel_chart_proj_zero_mk"]
theorem seidelChartProjZero_mk {v : SeidelVector} {y : Y} (hv : v.val 0 ≠ 0) :
    seidelChartProjZero k Y ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv⟩ =
      (Units.mk0 (v.val 0) hv) ^ (-k) • y := by
  set e0 : ↥(seidelChartZero k Y) :=
    ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv⟩ with he0
  have hspec := (Classical.choose_spec e0.2).2
  have hex : ∃ s : ℂˣ, s • v = (Classical.choose e0.2).1 ∧
      (s ^ k : ℂˣ) • y = (Classical.choose e0.2).2 := by
    have htw : ∀ (s : ℂˣ) (y : Y), (letI := cocharacterTwistAction k Y; s • y) =
        ((zpowGroupHom k) s) • y :=
      fun s y => MulAction.compHom_smul_def (zpowGroupHom k) s y
    letI := cocharacterTwistAction k Y
    have hspec2 : TauCeti.BalancedProduct.mk ℂˣ (Classical.choose e0.2).1
        (Classical.choose e0.2).2 = TauCeti.BalancedProduct.mk ℂˣ v y := hspec
    rw [TauCeti.BalancedProduct.mk_eq_mk_iff] at hspec2
    obtain ⟨s, hs, hs2⟩ := hspec2
    refine ⟨s, hs, ?_⟩
    rw [← zpowGroupHom_apply k s, ← htw s y]
    exact hs2
  obtain ⟨s, hs, hs2'⟩ := hex
  have e1 : (s • v).val 0 = (s : ℂ) * v.val 0 := rfl
  have key : ∀ h : (Classical.choose e0.2).1.val 0 ≠ 0,
      (Units.mk0 _ h) ^ (-k) • (Classical.choose e0.2).2 =
        (Units.mk0 (v.val 0) hv) ^ (-k) • y := by
    intro h
    have hm0 : Units.mk0 ((Classical.choose e0.2).1.val 0) h =
        s * Units.mk0 (v.val 0) hv := by
      apply Units.ext
      rw [Units.val_mk0, ← hs, e1, Units.val_mul, Units.val_mk0]
    rw [hm0, ← hs2', smul_smul]
    congr 1
    rw [mul_zpow, mul_comm (s ^ (-k)) ((Units.mk0 (v.val 0) hv) ^ (-k)), mul_assoc,
      ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  unfold seidelChartProjZero
  exact key _

/-- The projection of the zero chart to `Y` is continuous. -/
@[blueprint "seidel_chart_proj_zero_continuous"]
theorem seidelChartProjZero_continuous : Continuous (seidelChartProjZero k Y) := by
  apply continuous_subtype_quotient_of_isQuotientMap
    (q := fun p : SeidelVector × Y => seidelMk k p.1 p.2)
    (F := fun p : SeidelVector × Y => if h : p.1.val 0 ≠ 0 then
      (Units.mk0 (p.1.val 0) h) ^ (-k) • p.2 else p.2)
    isQuotientMap_quotient_mk'
  · exact isOpen_ne_fun (f := fun p : SeidelVector × Y => p.1.val 0)
      ((continuous_apply (0 : Fin 2)).comp (continuous_subtypeVal.comp continuous_fst)) continuous_const
  · intro a x ha hqx
    have hmem : seidelMk k x.1 x.2 ∈ seidelChartZero k Y := by
      rw [show seidelMk k x.1 x.2 = seidelMk k a.1 a.2 from hqx]
      exact ⟨a, ha, rfl⟩
    exact (seidelChartZero_mk_iff k Y).mp hmem
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.domRestrict {p : SeidelVector × Y | p.1.val 0 ≠ 0}
        (fun p : SeidelVector × Y => if h : p.1.val 0 ≠ 0 then
          (Units.mk0 (p.1.val 0) h) ^ (-k) • p.2 else p.2)) =
        fun p => (Units.mk0 (p.1.1.val 0) p.2) ^ (-k) • p.1.2 := by
      funext p
      show (if h : (p.1).1.val 0 ≠ 0 then
          (Units.mk0 ((p.1).1.val 0) h) ^ (-k) • p.1.2 else p.1.2) = _
      have hp2 : (p.1).1.val 0 ≠ 0 := p.2
      rw [dif_pos hp2]
    rw [heq]
    have hmk0 : Continuous (fun p : ↥{p : SeidelVector × Y | p.1.val 0 ≠ 0} =>
        Units.mk0 (p.1.1.val 0) p.2) := by
      rw [Units.isEmbedding_val₀.continuous_iff]
      exact (continuous_apply (0 : Fin 2)).comp
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))
    have hzpow : Continuous (fun p : ↥{p : SeidelVector × Y | p.1.val 0 ≠ 0} =>
        (Units.mk0 (p.1.1.val 0) p.2) ^ (-k)) := by
      have h1 : ∀ n : ℕ, Continuous (fun p : ↥{p : SeidelVector × Y | p.1.val 0 ≠ 0} =>
          (Units.mk0 (p.1.1.val 0) p.2) ^ (n : ℤ)) := by
        intro n
        exact_mod_cast hmk0.pow n
      have h2 : ∀ n : ℕ, Continuous (fun p : ↥{p : SeidelVector × Y | p.1.val 0 ≠ 0} =>
          (Units.mk0 (p.1.1.val 0) p.2) ^ (-(n : ℤ))) := by
        intro n
        refine (hmk0.pow n).inv.congr (fun p => ?_)
        show ((Units.mk0 (p.1.1.val 0) p.2) ^ n)⁻¹ =
          (Units.mk0 (p.1.1.val 0) p.2) ^ (-(n : ℤ))
        rw [zpow_neg, zpow_natCast]
      rcases k with n | n
      · simpa using h2 n
      · simpa using h1 (n + 1)
    exact hzpow.smul ((continuous_snd.comp continuous_subtypeVal) :
      Continuous fun p : ↥{p : SeidelVector × Y | p.1.val 0 ≠ 0} => p.1.2)
  · intro a ha
    calc seidelChartProjZero k Y ⟨seidelMk k a.1 a.2, Set.mem_image_of_mem _ ha⟩
        = (Units.mk0 (a.1.val 0) ha) ^ (-k) • a.2 := seidelChartProjZero_mk k Y ha
      _ = (if h : a.1.val 0 ≠ 0 then (Units.mk0 (a.1.val 0) h) ^ (-k) • a.2 else a.2) := by
          rw [dif_pos (show a.1.val 0 ≠ 0 from ha)]

/-- The projection of the zero chart is equivariant for the first-coordinate character. -/
@[blueprint "seidel_chart_proj_zero_equivariant"]
theorem seidelChartProjZero_equivariant (t : Bool → ℂˣ) (e : ↥(seidelChartZero k Y)) :
    seidelChartProjZero k Y (t • e) = seidelFibreCharacter 0 t • seidelChartProjZero k Y e := by
  obtain ⟨⟨v, y⟩, hv0, hv⟩ := e.2
  have he : e = ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv0⟩ := Subtype.ext hv.symm
  have hsmul : t • e = ⟨seidelMk k (scaleSecondCoordinate (t false) v) (t true • y),
      (seidelChartZero_mk_iff k Y).mpr hv0⟩ := by
    apply Subtype.ext
    show t • e.1 = seidelMk k (scaleSecondCoordinate (t false) v) (t true • y)
    rw [show e.1 = seidelMk k v y from hv.symm]
    rfl
  have hchar : seidelFibreCharacter 0 t = t true := by
    change t true * t false ^ (-(0 : ℤ)) = t true
    rw [neg_zero, zpow_zero, mul_one]
  have h1 : seidelChartProjZero k Y (t • e) =
      (Units.mk0 (v.val 0) hv0) ^ (-k) • (t true • y) := by
    rw [hsmul]
    exact seidelChartProjZero_mk k Y (v := scaleSecondCoordinate (t false) v)
      (y := t true • y) hv0
  have h2 : seidelChartProjZero k Y e = (Units.mk0 (v.val 0) hv0) ^ (-k) • y := by
    rw [he]
    exact seidelChartProjZero_mk k Y hv0
  rw [h1, h2, hchar, smul_smul, smul_smul, mul_comm]

/-- The projection of the infinity chart to `Y`: in a representative `(v, y)` it is
`v₁^{-k} • y`, where `v₁` is the second coordinate of `v`. -/
@[blueprint "seidel_chart_proj_infinity"]
def seidelChartProjInfinity : ↥(seidelChartInfinity k Y) → Y := fun e =>
  (Units.mk0 ((Classical.choose e.2).1.val 1) (Classical.choose_spec e.2).1) ^ (-k) •
    (Classical.choose e.2).2

/-- The projection of the infinity chart at a representative `(v, y)` is `v₁^{-k} • y`. -/
@[blueprint "seidel_chart_proj_infinity_mk"]
theorem seidelChartProjInfinity_mk {v : SeidelVector} {y : Y} (hv : v.val 1 ≠ 0) :
    seidelChartProjInfinity k Y ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv⟩ =
      (Units.mk0 (v.val 1) hv) ^ (-k) • y := by
  set e0 : ↥(seidelChartInfinity k Y) :=
    ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv⟩ with he0
  have hspec := (Classical.choose_spec e0.2).2
  have hex : ∃ s : ℂˣ, s • v = (Classical.choose e0.2).1 ∧
      (s ^ k : ℂˣ) • y = (Classical.choose e0.2).2 := by
    have htw : ∀ (s : ℂˣ) (y : Y), (letI := cocharacterTwistAction k Y; s • y) =
        ((zpowGroupHom k) s) • y :=
      fun s y => MulAction.compHom_smul_def (zpowGroupHom k) s y
    letI := cocharacterTwistAction k Y
    have hspec2 : TauCeti.BalancedProduct.mk ℂˣ (Classical.choose e0.2).1
        (Classical.choose e0.2).2 = TauCeti.BalancedProduct.mk ℂˣ v y := hspec
    rw [TauCeti.BalancedProduct.mk_eq_mk_iff] at hspec2
    obtain ⟨s, hs, hs2⟩ := hspec2
    refine ⟨s, hs, ?_⟩
    rw [← zpowGroupHom_apply k s, ← htw s y]
    exact hs2
  obtain ⟨s, hs, hs2'⟩ := hex
  have e1 : (s • v).val 1 = (s : ℂ) * v.val 1 := rfl
  have key : ∀ h : (Classical.choose e0.2).1.val 1 ≠ 0,
      (Units.mk0 _ h) ^ (-k) • (Classical.choose e0.2).2 =
        (Units.mk0 (v.val 1) hv) ^ (-k) • y := by
    intro h
    have hm0 : Units.mk0 ((Classical.choose e0.2).1.val 1) h =
        s * Units.mk0 (v.val 1) hv := by
      apply Units.ext
      rw [Units.val_mk0, ← hs, e1, Units.val_mul, Units.val_mk0]
    rw [hm0, ← hs2', smul_smul]
    congr 1
    rw [mul_zpow, mul_comm (s ^ (-k)) ((Units.mk0 (v.val 1) hv) ^ (-k)), mul_assoc,
      ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  unfold seidelChartProjInfinity
  exact key _

/-- The projection of the infinity chart to `Y` is continuous. -/
@[blueprint "seidel_chart_proj_infinity_continuous"]
theorem seidelChartProjInfinity_continuous :
    Continuous (seidelChartProjInfinity k Y) := by
  apply continuous_subtype_quotient_of_isQuotientMap
    (q := fun p : SeidelVector × Y => seidelMk k p.1 p.2)
    (F := fun p : SeidelVector × Y => if h : p.1.val 1 ≠ 0 then
      (Units.mk0 (p.1.val 1) h) ^ (-k) • p.2 else p.2)
    isQuotientMap_quotient_mk'
  · exact isOpen_ne_fun (f := fun p : SeidelVector × Y => p.1.val 1)
      ((continuous_apply (1 : Fin 2)).comp (continuous_subtypeVal.comp continuous_fst))
      continuous_const
  · intro a x ha hqx
    have hmem : seidelMk k x.1 x.2 ∈ seidelChartInfinity k Y := by
      rw [show seidelMk k x.1 x.2 = seidelMk k a.1 a.2 from hqx]
      exact ⟨a, ha, rfl⟩
    exact (seidelChartInfinity_mk_iff k Y).mp hmem
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.domRestrict {p : SeidelVector × Y | p.1.val 1 ≠ 0}
        (fun p : SeidelVector × Y => if h : p.1.val 1 ≠ 0 then
          (Units.mk0 (p.1.val 1) h) ^ (-k) • p.2 else p.2)) =
        fun p => (Units.mk0 (p.1.1.val 1) p.2) ^ (-k) • p.1.2 := by
      funext p
      show (if h : (p.1).1.val 1 ≠ 0 then
          (Units.mk0 ((p.1).1.val 1) h) ^ (-k) • p.1.2 else p.1.2) = _
      have hp2 : (p.1).1.val 1 ≠ 0 := p.2
      rw [dif_pos hp2]
    rw [heq]
    have hmk0 : Continuous (fun p : ↥{p : SeidelVector × Y | p.1.val 1 ≠ 0} =>
        Units.mk0 (p.1.1.val 1) p.2) := by
      rw [Units.isEmbedding_val₀.continuous_iff]
      exact (continuous_apply (1 : Fin 2)).comp
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))
    have hzpow : Continuous (fun p : ↥{p : SeidelVector × Y | p.1.val 1 ≠ 0} =>
        (Units.mk0 (p.1.1.val 1) p.2) ^ (-k)) := by
      have h1 : ∀ n : ℕ, Continuous (fun p : ↥{p : SeidelVector × Y | p.1.val 1 ≠ 0} =>
          (Units.mk0 (p.1.1.val 1) p.2) ^ (n : ℤ)) := by
        intro n
        exact_mod_cast hmk0.pow n
      have h2 : ∀ n : ℕ, Continuous (fun p : ↥{p : SeidelVector × Y | p.1.val 1 ≠ 0} =>
          (Units.mk0 (p.1.1.val 1) p.2) ^ (-(n : ℤ))) := by
        intro n
        refine (hmk0.pow n).inv.congr (fun p => ?_)
        show ((Units.mk0 (p.1.1.val 1) p.2) ^ n)⁻¹ =
          (Units.mk0 (p.1.1.val 1) p.2) ^ (-(n : ℤ))
        rw [zpow_neg, zpow_natCast]
      rcases k with n | n
      · simpa using h2 n
      · simpa using h1 (n + 1)
    exact hzpow.smul ((continuous_snd.comp continuous_subtypeVal) :
      Continuous fun p : ↥{p : SeidelVector × Y | p.1.val 1 ≠ 0} => p.1.2)
  · intro a ha
    calc seidelChartProjInfinity k Y ⟨seidelMk k a.1 a.2, Set.mem_image_of_mem _ ha⟩
        = (Units.mk0 (a.1.val 1) ha) ^ (-k) • a.2 := seidelChartProjInfinity_mk k Y ha
      _ = (if h : a.1.val 1 ≠ 0 then (Units.mk0 (a.1.val 1) h) ^ (-k) • a.2 else a.2) := by
          rw [dif_pos (show a.1.val 1 ≠ 0 from ha)]

/-- The projection of the infinity chart is equivariant for the fibre character. -/
@[blueprint "seidel_chart_proj_infinity_equivariant"]
theorem seidelChartProjInfinity_equivariant (t : Bool → ℂˣ)
    (e : ↥(seidelChartInfinity k Y)) :
    seidelChartProjInfinity k Y (t • e) =
      seidelFibreCharacter k t • seidelChartProjInfinity k Y e := by
  obtain ⟨⟨v, y⟩, hv1, hv⟩ := e.2
  have he : e = ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv1⟩ :=
    Subtype.ext hv.symm
  have hsmul : t • e = ⟨seidelMk k (scaleSecondCoordinate (t false) v) (t true • y),
      (seidelChartInfinity_mk_iff k Y).mpr
        (show (t false : ℂ) * v.val 1 ≠ 0 from mul_ne_zero (t false).ne_zero hv1)⟩ := by
    apply Subtype.ext
    show t • e.1 = seidelMk k (scaleSecondCoordinate (t false) v) (t true • y)
    rw [show e.1 = seidelMk k v y from hv.symm]
    rfl
  have hchar : seidelFibreCharacter k t = t true * (t false) ^ (-k) := rfl
  have hm0 : Units.mk0 ((scaleSecondCoordinate (t false) v).val 1)
        (show (t false : ℂ) * v.val 1 ≠ 0 from mul_ne_zero (t false).ne_zero hv1) =
      (t false) * Units.mk0 (v.val 1) hv1 := by
    apply Units.ext
    show (scaleSecondCoordinate (t false) v).val 1 = (t false : ℂ) * v.val 1
    rfl
  have h1 : seidelChartProjInfinity k Y (t • e) =
      (Units.mk0 (v.val 1) hv1) ^ (-k) • ((t false) ^ (-k) • (t true • y)) := by
    rw [hsmul, seidelChartProjInfinity_mk k Y
      (show (t false : ℂ) * v.val 1 ≠ 0 from mul_ne_zero (t false).ne_zero hv1), hm0, mul_zpow,
      smul_smul, smul_smul, smul_smul]
    congr 1
    rw [mul_comm ((t false) ^ (-k)) ((Units.mk0 (v.val 1) hv1) ^ (-k))]
  have h2 : seidelChartProjInfinity k Y e = (Units.mk0 (v.val 1) hv1) ^ (-k) • y := by
    rw [he]
    exact seidelChartProjInfinity_mk k Y hv1
  rw [h1, h2, hchar, smul_smul, smul_smul, smul_smul]
  congr 1
  ac_rfl

/-- The retraction of the zero chart onto the fibre over `[1,0]`, sending a class to the
fibre class of its projection. -/
@[blueprint "seidel_chart_retract_zero"]
def seidelChartRetractZero : ↥(seidelChartZero k Y) → ↥(seidelChartZero k Y) := fun e =>
  ⟨seidelFibreZero k Y (seidelChartProjZero k Y e), by
    rw [seidelFibreZero_apply]
    exact (seidelChartZero_mk_iff k Y).mpr (by rw [seidelZeroVector_val_zero]; exact one_ne_zero)⟩

/-- The retraction of the zero chart at a representative `(v, y)` is the fibre class over
`[1,0]` of `v₀^{-k} • y`. -/
@[blueprint "seidel_chart_retract_zero_mk"]
theorem seidelChartRetractZero_mk {v : SeidelVector} {y : Y} (hv : v.val 0 ≠ 0) :
    seidelChartRetractZero k Y ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv⟩ =
      ⟨seidelMk k seidelZeroVector ((Units.mk0 (v.val 0) hv) ^ (-k) • y),
        (seidelChartZero_mk_iff k Y).mpr (show seidelZeroVector.val 0 ≠ 0 from by
          rw [seidelZeroVector_val_zero]; exact one_ne_zero)⟩ := by
  apply Subtype.ext
  show seidelFibreZero k Y (seidelChartProjZero k Y ⟨seidelMk k v y, _⟩) = _
  rw [seidelChartProjZero_mk k Y hv, seidelFibreZero_apply]

/-- The scaling homotopy of the zero chart: at time `s` it scales the second coordinate of a
representative by `s`, retracting at time `0` onto the fibre over `[1,0]`. -/
@[blueprint "seidel_chart_homotopy_zero"]
def seidelChartHomotopyZero :
    unitInterval × ↥(seidelChartZero k Y) → ↥(seidelChartZero k Y) := fun p =>
  ⟨seidelMk k ⟨![(Classical.choose p.2.2).1.val 0,
      (p.1.1 : ℂ) * (Classical.choose p.2.2).1.val 1],
      fun h => (Classical.choose_spec p.2.2).1 (congrFun h 0)⟩ (Classical.choose p.2.2).2,
    (seidelChartZero_mk_iff k Y).mpr (Classical.choose_spec p.2.2).1⟩

/-- The scaling homotopy of the zero chart at a representative `(v, y)` and time `s` is the
class of `([v₀, s v₁], y)`. -/
@[blueprint "seidel_chart_homotopy_zero_mk"]
theorem seidelChartHomotopyZero_mk (s : unitInterval) {v : SeidelVector} {y : Y}
    (hv : v.val 0 ≠ 0) :
    seidelChartHomotopyZero k Y (s, ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv⟩) =
      ⟨seidelMk k ⟨![v.val 0, (s.1 : ℂ) * v.val 1], fun h => hv (congrFun h 0)⟩ y,
        (seidelChartZero_mk_iff k Y).mpr hv⟩ := by
  set e0 : ↥(seidelChartZero k Y) :=
    ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv⟩ with he0
  have hspec := (Classical.choose_spec e0.2).2
  have hex : ∃ t : ℂˣ, t • v = (Classical.choose e0.2).1 ∧
      (t ^ k : ℂˣ) • y = (Classical.choose e0.2).2 := by
    have htw : ∀ (s : ℂˣ) (y : Y), (letI := cocharacterTwistAction k Y; s • y) =
        ((zpowGroupHom k) s) • y :=
      fun s y => MulAction.compHom_smul_def (zpowGroupHom k) s y
    letI := cocharacterTwistAction k Y
    have hspec2 : TauCeti.BalancedProduct.mk ℂˣ (Classical.choose e0.2).1
        (Classical.choose e0.2).2 = TauCeti.BalancedProduct.mk ℂˣ v y := hspec
    rw [TauCeti.BalancedProduct.mk_eq_mk_iff] at hspec2
    obtain ⟨t, ht, ht2⟩ := hspec2
    refine ⟨t, ht, ?_⟩
    rw [← zpowGroupHom_apply k t, ← htw t y]
    exact ht2
  obtain ⟨t, ht, ht2⟩ := hex
  have h0 : (Classical.choose e0.2).1.val 0 = (t : ℂ) * v.val 0 :=
    congrArg (fun w : SeidelVector => w.val 0) ht.symm
  have h1 : (s.1 : ℂ) * (Classical.choose e0.2).1.val 1 = (t : ℂ) * ((s.1 : ℂ) * v.val 1) := by
    have e1 : (Classical.choose e0.2).1.val 1 = (t : ℂ) * v.val 1 :=
      congrArg (fun w : SeidelVector => w.val 1) ht.symm
    rw [e1, mul_left_comm]
  apply Subtype.ext
  show seidelMk k ⟨![(Classical.choose e0.2).1.val 0,
      (s.1 : ℂ) * (Classical.choose e0.2).1.val 1], _⟩ (Classical.choose e0.2).2 = _
  calc seidelMk k ⟨![(Classical.choose e0.2).1.val 0,
          (s.1 : ℂ) * (Classical.choose e0.2).1.val 1], _⟩ (Classical.choose e0.2).2
      = seidelMk k (t • ⟨![v.val 0, (s.1 : ℂ) * v.val 1], fun h => hv (congrFun h 0)⟩)
          ((t ^ k : ℂˣ) • y) := by
        rw [← ht2]
        congr 1
        apply Subtype.ext
        funext i
        fin_cases i
        · exact h0
        · exact h1
    _ = seidelMk k ⟨![v.val 0, (s.1 : ℂ) * v.val 1], fun h => hv (congrFun h 0)⟩ y :=
        seidelMk_smul k t _ y

/-- The scaling homotopy of the zero chart at time `0` is the retraction onto the fibre over
`[1,0]`. -/
@[blueprint "seidel_chart_homotopy_zero_zero"]
theorem seidelChartHomotopyZero_zero (e : ↥(seidelChartZero k Y)) :
    seidelChartHomotopyZero k Y (⟨0, by simp [unitInterval]⟩, e) =
      seidelChartRetractZero k Y e := by
  obtain ⟨⟨v, y⟩, hv0, hv⟩ := e.2
  have he : e = ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv0⟩ :=
    Subtype.ext hv.symm
  rw [he, seidelChartHomotopyZero_mk k Y _ hv0]
  apply Subtype.ext
  show seidelMk k ⟨![v.val 0, (((⟨0, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) *
      v.val 1], _⟩ y =
    seidelFibreZero k Y (seidelChartProjZero k Y ⟨seidelMk k v y, _⟩)
  rw [seidelChartProjZero_mk k Y hv0, seidelFibreZero_apply]
  calc seidelMk k ⟨![v.val 0, (((⟨0, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) *
          v.val 1], _⟩ y
      = seidelMk k ⟨![v.val 0, 0], fun h => hv0 (congrFun h 0)⟩ y := by
        congr 1
        apply Subtype.ext
        funext i
        fin_cases i
        · rfl
        · show (((⟨0, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) * v.val 1 = 0
          simp
    _ = seidelMk k ((Units.mk0 (v.val 0) hv0) • seidelZeroVector)
          (((Units.mk0 (v.val 0) hv0) ^ k) • ((Units.mk0 (v.val 0) hv0) ^ (-k) • y)) := by
        congr 1
        · apply Subtype.ext
          funext i
          fin_cases i
          · show v.val 0 = ((Units.mk0 (v.val 0) hv0) • seidelZeroVector).val 0
            have e1 : ((Units.mk0 (v.val 0) hv0) • seidelZeroVector).val 0 =
                ((Units.mk0 (v.val 0) hv0 : ℂˣ) : ℂ) * seidelZeroVector.val 0 := rfl
            rw [e1, seidelZeroVector_val_zero, Units.val_mk0, mul_one]
          · show (0 : ℂ) = ((Units.mk0 (v.val 0) hv0) • seidelZeroVector).val 1
            have e1 : ((Units.mk0 (v.val 0) hv0) • seidelZeroVector).val 1 =
                ((Units.mk0 (v.val 0) hv0 : ℂˣ) : ℂ) * seidelZeroVector.val 1 := rfl
            rw [e1, seidelZeroVector_val_one, mul_zero]
        · rw [smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
    _ = seidelMk k seidelZeroVector ((Units.mk0 (v.val 0) hv0) ^ (-k) • y) :=
        seidelMk_smul k (Units.mk0 (v.val 0) hv0) seidelZeroVector _

/-- The scaling homotopy of the zero chart at time `1` is the identity. -/
@[blueprint "seidel_chart_homotopy_zero_one"]
theorem seidelChartHomotopyZero_one (e : ↥(seidelChartZero k Y)) :
    seidelChartHomotopyZero k Y (⟨1, by simp [unitInterval]⟩, e) = e := by
  obtain ⟨⟨v, y⟩, hv0, hv⟩ := e.2
  have he : e = ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv0⟩ :=
    Subtype.ext hv.symm
  rw [he, seidelChartHomotopyZero_mk k Y _ hv0]
  apply Subtype.ext
  show seidelMk k ⟨![v.val 0, (((⟨1, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) *
      v.val 1], _⟩ y = seidelMk k v y
  congr 1
  apply Subtype.ext
  funext i
  fin_cases i
  · rfl
  · show (((⟨1, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) * v.val 1 = v.val 1
    simp

/-- The scaling homotopy of the zero chart is equivariant for the residual torus action. -/
@[blueprint "seidel_chart_homotopy_zero_equivariant"]
theorem seidelChartHomotopyZero_equivariant (s : unitInterval) (t : Bool → ℂˣ)
    (e : ↥(seidelChartZero k Y)) :
    seidelChartHomotopyZero k Y (s, t • e) = t • seidelChartHomotopyZero k Y (s, e) := by
  obtain ⟨⟨v, y⟩, hv0, hv⟩ := e.2
  have he : e = ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr hv0⟩ :=
    Subtype.ext hv.symm
  have hsmul : t • e = ⟨seidelMk k (scaleSecondCoordinate (t false) v) (t true • y),
      (seidelChartZero_mk_iff k Y).mpr hv0⟩ := by
    apply Subtype.ext
    show t • e.1 = seidelMk k (scaleSecondCoordinate (t false) v) (t true • y)
    rw [show e.1 = seidelMk k v y from hv.symm]
    rfl
  rw [hsmul, he, seidelChartHomotopyZero_mk k Y s hv0,
    seidelChartHomotopyZero_mk k Y s (v := scaleSecondCoordinate (t false) v)
      (y := t true • y) hv0]
  apply Subtype.ext
  show seidelMk k ⟨![(scaleSecondCoordinate (t false) v).val 0,
      (s.1 : ℂ) * (scaleSecondCoordinate (t false) v).val 1], _⟩ (t true • y) =
    seidelMk k (scaleSecondCoordinate (t false)
      ⟨![v.val 0, (s.1 : ℂ) * v.val 1], fun h => hv0 (congrFun h 0)⟩) (t true • y)
  congr 1
  apply Subtype.ext
  funext i
  fin_cases i
  · rfl
  · show (s.1 : ℂ) * ((t false : ℂ) * v.val 1) = (t false : ℂ) * ((s.1 : ℂ) * v.val 1)
    rw [mul_left_comm]

/-- The scaling homotopy of the zero chart is continuous. -/
@[blueprint "seidel_chart_homotopy_zero_continuous"]
theorem seidelChartHomotopyZero_continuous :
    Continuous (seidelChartHomotopyZero k Y) := by
  have hg' : Continuous (fun p : ↥(Prod.map id
        (fun q : SeidelVector × Y => seidelMk k q.1 q.2) ''
        (Set.univ ×ˢ {q : SeidelVector × Y | q.1.val 0 ≠ 0})) =>
      seidelChartHomotopyZero k Y (p.1.1, ⟨p.1.2, by
        obtain ⟨a, ha, hqa⟩ := p.2
        rw [← congrArg Prod.snd hqa]
        exact (seidelChartZero_mk_iff k Y).mpr ha.2⟩)) := by
    apply continuous_subtype_quotient_of_isQuotientMap
      (q := Prod.map id (fun q : SeidelVector × Y => seidelMk k q.1 q.2))
      (F := fun p : unitInterval × (SeidelVector × Y) =>
        if h : p.2.1.val 0 ≠ 0 then
          ⟨seidelMk k ⟨![p.2.1.val 0, (p.1.1 : ℂ) * p.2.1.val 1],
              fun hh => h (congrFun hh 0)⟩ p.2.2,
            (seidelChartZero_mk_iff k Y).mpr h⟩
        else ⟨seidelFibreZero k Y p.2.2, by
          rw [seidelFibreZero_apply]
          exact (seidelChartZero_mk_iff k Y).mpr
            (show seidelZeroVector.val 0 ≠ 0 from by
              rw [seidelZeroVector_val_zero]; exact one_ne_zero)⟩)
      (by
        have hcont : Continuous (zpowGroupHom k : ℂˣ → ℂˣ) := by
          rcases k with n | n
          · have hfun : (zpowGroupHom (Int.ofNat n) : ℂˣ → ℂˣ) = fun s : ℂˣ => s ^ n := by
              funext s
              simp
            rw [hfun]
            exact continuous_pow n
          · have hfun : (zpowGroupHom (Int.negSucc n) : ℂˣ → ℂˣ) =
                fun s : ℂˣ => (s ^ (n + 1))⁻¹ := by
              funext s
              simp
            rw [hfun]
            exact (continuous_pow (n + 1)).inv
        have hv : ContinuousSMul ℂˣ SeidelVector := by
          refine ⟨?_⟩
          have hmem : ∀ p : ℂˣ × SeidelVector, p.1 • p.2.1 ≠ 0 := by
            intro p hp0
            apply p.2.2
            funext i
            have hi : (p.1 • p.2.1) i = 0 := congrFun hp0 i
            rw [Pi.smul_apply] at hi
            have hi' : (p.1 : ℂ) * p.2.1 i = 0 := hi
            rcases mul_eq_zero.mp hi' with h0 | h0
            · exact absurd h0 p.1.ne_zero
            · exact h0
          show Continuous fun p : ℂˣ × SeidelVector => (⟨p.1 • p.2.1, hmem p⟩ : SeidelVector)
          have hcont1 : Continuous (fun p : ℂˣ × SeidelVector => p.1 • p.2.1) :=
            continuous_smul.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
          exact Continuous.subtype_mk hcont1 hmem
        have htwI : @ContinuousSMul ℂˣ Y (cocharacterTwistAction k Y).toSMul _ _ :=
          MulAction.continuousSMul_compHom hcont
        have h2 : IsOpenQuotientMap (fun p : SeidelVector × Y => seidelMk k p.1 p.2) :=
          @isOpenQuotientMap_balancedProductMk ℂˣ _ _ _ SeidelVector Y _ _ _
            (cocharacterTwistAction k Y) hv htwI
        have hid : IsOpenQuotientMap (id : unitInterval → unitInterval) := IsOpenQuotientMap.id
        exact (hid.prodMap h2).isQuotientMap)
    case hA => exact isOpen_univ.prod (isOpen_ne_fun (f := fun p : SeidelVector × Y => p.1.val 0)
        ((continuous_apply (0 : Fin 2)).comp (continuous_subtypeVal.comp continuous_fst))
        continuous_const)
    case hsat =>
      intro a x ha hqx
      have h2 : seidelMk k x.2.1 x.2.2 ∈ seidelChartZero k Y := by
        have h := congrArg Prod.snd hqx
        rw [show seidelMk k x.2.1 x.2.2 = seidelMk k a.2.1 a.2.2 from h]
        exact (seidelChartZero_mk_iff k Y).mpr ha.2
      exact ⟨trivial, (seidelChartZero_mk_iff k Y).mp h2⟩
    case hF =>
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Set.domRestrict (Set.univ ×ˢ {q : SeidelVector × Y | q.1.val 0 ≠ 0})
          ((fun p : unitInterval × (SeidelVector × Y) =>
            if h : p.2.1.val 0 ≠ 0 then
              ⟨seidelMk k ⟨![p.2.1.val 0, (p.1.1 : ℂ) * p.2.1.val 1],
                  fun hh => h (congrFun hh 0)⟩ p.2.2,
                (seidelChartZero_mk_iff k Y).mpr h⟩
            else ⟨seidelFibreZero k Y p.2.2, by
              rw [seidelFibreZero_apply]
              exact (seidelChartZero_mk_iff k Y).mpr
                (show seidelZeroVector.val 0 ≠ 0 from by
                  rw [seidelZeroVector_val_zero]; exact one_ne_zero)⟩) :
            unitInterval × (SeidelVector × Y) → ↥(seidelChartZero k Y))) =
          fun p => (⟨seidelMk k ⟨![p.1.2.1.val 0, (p.1.1.1 : ℂ) * p.1.2.1.val 1],
              fun h => p.2.2 (congrFun h 0)⟩ p.1.2.2,
            (seidelChartZero_mk_iff k Y).mpr p.2.2⟩ :
            ↥(seidelChartZero k Y)) := by
        funext p
        show (if h : (p.1).2.1.val 0 ≠ 0 then
            (⟨seidelMk k ⟨![(p.1).2.1.val 0, ((p.1).1.1 : ℂ) * (p.1).2.1.val 1],
                fun hh => h (congrFun hh 0)⟩ (p.1).2.2,
              (seidelChartZero_mk_iff k Y).mpr h⟩ :
              ↥(seidelChartZero k Y)) else
            ⟨seidelFibreZero k Y (p.1).2.2, by
              rw [seidelFibreZero_apply]
              exact (seidelChartZero_mk_iff k Y).mpr
                (show seidelZeroVector.val 0 ≠ 0 from by
                  rw [seidelZeroVector_val_zero]; exact one_ne_zero)⟩) = _
        have hp2 : (p.1).2.1.val 0 ≠ 0 := p.2.2
        rw [dif_pos hp2]
      rw [heq]
      have hvec : Continuous (fun p : ↥((Set.univ : Set unitInterval) ×ˢ {q : SeidelVector × Y | q.1.val 0 ≠ 0}) =>
          (⟨![p.val.2.1.val 0, (p.val.1.val : ℂ) * p.val.2.1.val 1],
            fun h => p.2.2 (congrFun h 0)⟩ : SeidelVector)) := by
        apply Continuous.subtype_mk _
          (fun (p : ↥((Set.univ : Set unitInterval) ×ˢ {q : SeidelVector × Y | q.1.val 0 ≠ 0})) h =>
            p.2.2 (congrFun h 0))
        refine continuous_pi fun i => ?_
        fin_cases i
        · show Continuous fun a : ↥((Set.univ : Set unitInterval) ×ˢ
              {q : SeidelVector × Y | q.1.val 0 ≠ 0}) => a.val.2.1.val (0 : Fin 2)
          exact (continuous_apply (0 : Fin 2)).comp
            (continuous_subtypeVal.comp (continuous_fst.comp
              (continuous_snd.comp continuous_subtypeVal)))
        · show Continuous fun a : ↥((Set.univ : Set unitInterval) ×ˢ
              {q : SeidelVector × Y | q.1.val 0 ≠ 0}) =>
              (a.val.1.val : ℂ) * a.val.2.1.val (1 : Fin 2)
          exact (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp
              (continuous_fst.comp continuous_subtypeVal))).mul
            ((continuous_apply (1 : Fin 2)).comp (continuous_subtypeVal.comp
              (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))))
      have hmk : Continuous (fun p : ↥((Set.univ : Set unitInterval) ×ˢ {q : SeidelVector × Y | q.1.val 0 ≠ 0}) =>
          seidelMk k ⟨![p.val.2.1.val 0, (p.val.1.val : ℂ) * p.val.2.1.val 1],
            fun h => p.2.2 (congrFun h 0)⟩ p.val.2.2) :=
        continuous_quotient_mk'.comp
          (hvec.prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)))
      exact Continuous.subtype_mk hmk (fun p => (seidelChartZero_mk_iff k Y).mpr p.2.2)
    case hg =>
      intro a ha
      have ha2 : a.2.1.val 0 ≠ 0 := ha.2
      show seidelChartHomotopyZero k Y (a.1, ⟨seidelMk k a.2.1 a.2.2,
          (seidelChartZero_mk_iff k Y).mpr ha2⟩) = _
      rw [seidelChartHomotopyZero_mk k Y a.1 ha2]
      rw [dif_pos ha2]
  exact hg'.comp (Continuous.subtype_mk
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    (fun p => ⟨(p.1, Classical.choose p.2.2), ⟨trivial, (Classical.choose_spec p.2.2).1⟩,
      Prod.ext rfl (Classical.choose_spec p.2.2).2⟩))

/-- The retraction of the infinity chart onto the fibre over `[0,1]`. -/
@[blueprint "seidel_chart_retract_infinity"]
def seidelChartRetractInfinity : ↥(seidelChartInfinity k Y) → ↥(seidelChartInfinity k Y) :=
  fun e =>
    ⟨seidelFibreInfinity k Y (seidelChartProjInfinity k Y e), by
      rw [seidelFibreInfinity_apply]
      exact (seidelChartInfinity_mk_iff k Y).mpr
        (show seidelInfinityVector.val 1 ≠ 0 from by
          rw [seidelInfinityVector_val_one]; exact one_ne_zero)⟩

/-- The retraction of the infinity chart at a representative `(v, y)` is the fibre class over
`[0,1]` of `v₁^{-k} • y`. -/
@[blueprint "seidel_chart_retract_infinity_mk"]
theorem seidelChartRetractInfinity_mk {v : SeidelVector} {y : Y} (hv : v.val 1 ≠ 0) :
    seidelChartRetractInfinity k Y ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv⟩ =
      ⟨seidelMk k seidelInfinityVector ((Units.mk0 (v.val 1) hv) ^ (-k) • y),
        (seidelChartInfinity_mk_iff k Y).mpr
          (show seidelInfinityVector.val 1 ≠ 0 from by
            rw [seidelInfinityVector_val_one]; exact one_ne_zero)⟩ := by
  apply Subtype.ext
  show seidelFibreInfinity k Y (seidelChartProjInfinity k Y ⟨seidelMk k v y, _⟩) = _
  rw [seidelChartProjInfinity_mk k Y hv, seidelFibreInfinity_apply]

/-- The scaling homotopy of the infinity chart: at time `s` it scales the first coordinate of
a representative by `s`. -/
@[blueprint "seidel_chart_homotopy_infinity"]
def seidelChartHomotopyInfinity :
    unitInterval × ↥(seidelChartInfinity k Y) → ↥(seidelChartInfinity k Y) := fun p =>
  ⟨seidelMk k ⟨![(p.1.1 : ℂ) * (Classical.choose p.2.2).1.val 0,
      (Classical.choose p.2.2).1.val 1],
      fun h => (Classical.choose_spec p.2.2).1 (congrFun h 1)⟩ (Classical.choose p.2.2).2,
    (seidelChartInfinity_mk_iff k Y).mpr (Classical.choose_spec p.2.2).1⟩

/-- The scaling homotopy of the infinity chart at a representative `(v, y)` and time `s` is
the class of `([s v₀, v₁], y)`. -/
@[blueprint "seidel_chart_homotopy_infinity_mk"]
theorem seidelChartHomotopyInfinity_mk (s : unitInterval) {v : SeidelVector} {y : Y}
    (hv : v.val 1 ≠ 0) :
    seidelChartHomotopyInfinity k Y (s, ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv⟩) =
      ⟨seidelMk k ⟨![(s.1 : ℂ) * v.val 0, v.val 1], fun h => hv (congrFun h 1)⟩ y,
        (seidelChartInfinity_mk_iff k Y).mpr hv⟩ := by
  set e0 : ↥(seidelChartInfinity k Y) :=
    ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv⟩ with he0
  have hspec := (Classical.choose_spec e0.2).2
  have hex : ∃ t : ℂˣ, t • v = (Classical.choose e0.2).1 ∧
      (t ^ k : ℂˣ) • y = (Classical.choose e0.2).2 := by
    have htw : ∀ (s : ℂˣ) (y : Y), (letI := cocharacterTwistAction k Y; s • y) =
        ((zpowGroupHom k) s) • y :=
      fun s y => MulAction.compHom_smul_def (zpowGroupHom k) s y
    letI := cocharacterTwistAction k Y
    have hspec2 : TauCeti.BalancedProduct.mk ℂˣ (Classical.choose e0.2).1
        (Classical.choose e0.2).2 = TauCeti.BalancedProduct.mk ℂˣ v y := hspec
    rw [TauCeti.BalancedProduct.mk_eq_mk_iff] at hspec2
    obtain ⟨t, ht, ht2⟩ := hspec2
    refine ⟨t, ht, ?_⟩
    rw [← zpowGroupHom_apply k t, ← htw t y]
    exact ht2
  obtain ⟨t, ht, ht2⟩ := hex
  have h1 : (Classical.choose e0.2).1.val 1 = (t : ℂ) * v.val 1 :=
    congrArg (fun w : SeidelVector => w.val 1) ht.symm
  have h0 : (s.1 : ℂ) * (Classical.choose e0.2).1.val 0 = (t : ℂ) * ((s.1 : ℂ) * v.val 0) := by
    have e0' : (Classical.choose e0.2).1.val 0 = (t : ℂ) * v.val 0 :=
      congrArg (fun w : SeidelVector => w.val 0) ht.symm
    rw [e0', mul_left_comm]
  apply Subtype.ext
  show seidelMk k ⟨![(s.1 : ℂ) * (Classical.choose e0.2).1.val 0,
      (Classical.choose e0.2).1.val 1], _⟩ (Classical.choose e0.2).2 = _
  calc seidelMk k ⟨![(s.1 : ℂ) * (Classical.choose e0.2).1.val 0,
          (Classical.choose e0.2).1.val 1], _⟩ (Classical.choose e0.2).2
      = seidelMk k (t • ⟨![(s.1 : ℂ) * v.val 0, v.val 1], fun h => hv (congrFun h 1)⟩)
          ((t ^ k : ℂˣ) • y) := by
        rw [← ht2]
        congr 1
        apply Subtype.ext
        funext i
        fin_cases i
        · exact h0
        · exact h1
    _ = seidelMk k ⟨![(s.1 : ℂ) * v.val 0, v.val 1], fun h => hv (congrFun h 1)⟩ y :=
        seidelMk_smul k t _ y

/-- The scaling homotopy of the infinity chart at time `0` is the retraction onto the fibre over
`[0,1]`. -/
@[blueprint "seidel_chart_homotopy_infinity_zero"]
theorem seidelChartHomotopyInfinity_zero (e : ↥(seidelChartInfinity k Y)) :
    seidelChartHomotopyInfinity k Y (⟨0, by simp [unitInterval]⟩, e) =
      seidelChartRetractInfinity k Y e := by
  obtain ⟨⟨v, y⟩, hv1, hv⟩ := e.2
  have he : e = ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv1⟩ :=
    Subtype.ext hv.symm
  rw [he, seidelChartHomotopyInfinity_mk k Y _ hv1]
  apply Subtype.ext
  show seidelMk k ⟨![(((⟨0, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) *
      v.val 0, v.val 1], _⟩ y =
    seidelFibreInfinity k Y (seidelChartProjInfinity k Y ⟨seidelMk k v y, _⟩)
  rw [seidelChartProjInfinity_mk k Y hv1, seidelFibreInfinity_apply]
  calc seidelMk k ⟨![(((⟨0, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) *
          v.val 0, v.val 1], _⟩ y
      = seidelMk k ⟨![0, v.val 1], fun h => hv1 (congrFun h 1)⟩ y := by
        congr 1
        apply Subtype.ext
        funext i
        fin_cases i
        · show (((⟨0, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) * v.val 0 = 0
          simp
        · rfl
    _ = seidelMk k ((Units.mk0 (v.val 1) hv1) • seidelInfinityVector)
          (((Units.mk0 (v.val 1) hv1) ^ k) • ((Units.mk0 (v.val 1) hv1) ^ (-k) • y)) := by
        congr 1
        · apply Subtype.ext
          funext i
          fin_cases i
          · show (0 : ℂ) = ((Units.mk0 (v.val 1) hv1) • seidelInfinityVector).val 0
            have e1 : ((Units.mk0 (v.val 1) hv1) • seidelInfinityVector).val 0 =
                ((Units.mk0 (v.val 1) hv1 : ℂˣ) : ℂ) * seidelInfinityVector.val 0 := rfl
            rw [e1, seidelInfinityVector_val_zero, mul_zero]
          · show v.val 1 = ((Units.mk0 (v.val 1) hv1) • seidelInfinityVector).val 1
            have e1 : ((Units.mk0 (v.val 1) hv1) • seidelInfinityVector).val 1 =
                ((Units.mk0 (v.val 1) hv1 : ℂˣ) : ℂ) * seidelInfinityVector.val 1 := rfl
            rw [e1, seidelInfinityVector_val_one, Units.val_mk0, mul_one]
        · rw [smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
    _ = seidelMk k seidelInfinityVector ((Units.mk0 (v.val 1) hv1) ^ (-k) • y) :=
        seidelMk_smul k (Units.mk0 (v.val 1) hv1) seidelInfinityVector _

/-- The scaling homotopy of the infinity chart at time `1` is the identity. -/
@[blueprint "seidel_chart_homotopy_infinity_one"]
theorem seidelChartHomotopyInfinity_one (e : ↥(seidelChartInfinity k Y)) :
    seidelChartHomotopyInfinity k Y (⟨1, by simp [unitInterval]⟩, e) = e := by
  obtain ⟨⟨v, y⟩, hv1, hv⟩ := e.2
  have he : e = ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv1⟩ :=
    Subtype.ext hv.symm
  rw [he, seidelChartHomotopyInfinity_mk k Y _ hv1]
  apply Subtype.ext
  show seidelMk k ⟨![(((⟨1, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) *
      v.val 0, v.val 1], _⟩ y = seidelMk k v y
  congr 1
  apply Subtype.ext
  funext i
  fin_cases i
  · show (((⟨1, by simp [unitInterval]⟩ : unitInterval).1 : ℝ) : ℂ) * v.val 0 = v.val 0
    simp
  · rfl

/-- The scaling homotopy of the infinity chart is equivariant for the residual torus action. -/
@[blueprint "seidel_chart_homotopy_infinity_equivariant"]
theorem seidelChartHomotopyInfinity_equivariant (s : unitInterval) (t : Bool → ℂˣ)
    (e : ↥(seidelChartInfinity k Y)) :
    seidelChartHomotopyInfinity k Y (s, t • e) = t • seidelChartHomotopyInfinity k Y (s, e) := by
  obtain ⟨⟨v, y⟩, hv1, hv⟩ := e.2
  have he : e = ⟨seidelMk k v y, (seidelChartInfinity_mk_iff k Y).mpr hv1⟩ :=
    Subtype.ext hv.symm
  have hm1 : (scaleSecondCoordinate (t false) v).val 1 ≠ 0 :=
    show (t false : ℂ) * v.val 1 ≠ 0 from mul_ne_zero (t false).ne_zero hv1
  have hsmul : t • e = ⟨seidelMk k (scaleSecondCoordinate (t false) v) (t true • y),
      (seidelChartInfinity_mk_iff k Y).mpr hm1⟩ := by
    apply Subtype.ext
    show t • e.1 = seidelMk k (scaleSecondCoordinate (t false) v) (t true • y)
    rw [show e.1 = seidelMk k v y from hv.symm]
    rfl
  rw [hsmul, he, seidelChartHomotopyInfinity_mk k Y s hm1,
    seidelChartHomotopyInfinity_mk k Y s (v := v) (y := y) hv1]
  apply Subtype.ext
  show seidelMk k ⟨![(s.1 : ℂ) * (scaleSecondCoordinate (t false) v).val 0,
      (scaleSecondCoordinate (t false) v).val 1], _⟩ (t true • y) =
    seidelMk k (scaleSecondCoordinate (t false)
      ⟨![(s.1 : ℂ) * v.val 0, v.val 1], fun h => hv1 (congrFun h 1)⟩) (t true • y)
  congr 1

/-- The scaling homotopy of the infinity chart is continuous. -/
@[blueprint "seidel_chart_homotopy_infinity_continuous"]
theorem seidelChartHomotopyInfinity_continuous :
    Continuous (seidelChartHomotopyInfinity k Y) := by
  have hg' : Continuous (fun p : ↥(Prod.map id
        (fun q : SeidelVector × Y => seidelMk k q.1 q.2) ''
        (Set.univ ×ˢ {q : SeidelVector × Y | q.1.val 1 ≠ 0})) =>
      seidelChartHomotopyInfinity k Y (p.1.1, ⟨p.1.2, by
        obtain ⟨a, ha, hqa⟩ := p.2
        rw [← congrArg Prod.snd hqa]
        exact (seidelChartInfinity_mk_iff k Y).mpr ha.2⟩)) := by
    apply continuous_subtype_quotient_of_isQuotientMap
      (q := Prod.map id (fun q : SeidelVector × Y => seidelMk k q.1 q.2))
      (F := fun p : unitInterval × (SeidelVector × Y) =>
        if h : p.2.1.val 1 ≠ 0 then
          ⟨seidelMk k ⟨![(p.1.1 : ℂ) * p.2.1.val 0, p.2.1.val 1],
              fun hh => h (congrFun hh 1)⟩ p.2.2,
            (seidelChartInfinity_mk_iff k Y).mpr h⟩
        else ⟨seidelFibreInfinity k Y p.2.2, by
          rw [seidelFibreInfinity_apply]
          exact (seidelChartInfinity_mk_iff k Y).mpr
            (show seidelInfinityVector.val 1 ≠ 0 from by
              rw [seidelInfinityVector_val_one]; exact one_ne_zero)⟩)
      (by
        have hcont : Continuous (zpowGroupHom k : ℂˣ → ℂˣ) := by
          rcases k with n | n
          · have hfun : (zpowGroupHom (Int.ofNat n) : ℂˣ → ℂˣ) = fun s : ℂˣ => s ^ n := by
              funext s
              simp
            rw [hfun]
            exact continuous_pow n
          · have hfun : (zpowGroupHom (Int.negSucc n) : ℂˣ → ℂˣ) =
                fun s : ℂˣ => (s ^ (n + 1))⁻¹ := by
              funext s
              simp
            rw [hfun]
            exact (continuous_pow (n + 1)).inv
        have hv : ContinuousSMul ℂˣ SeidelVector := by
          refine ⟨?_⟩
          have hmem : ∀ p : ℂˣ × SeidelVector, p.1 • p.2.1 ≠ 0 := by
            intro p hp0
            apply p.2.2
            funext i
            have hi : (p.1 • p.2.1) i = 0 := congrFun hp0 i
            rw [Pi.smul_apply] at hi
            have hi' : (p.1 : ℂ) * p.2.1 i = 0 := hi
            rcases mul_eq_zero.mp hi' with h0 | h0
            · exact absurd h0 p.1.ne_zero
            · exact h0
          show Continuous fun p : ℂˣ × SeidelVector => (⟨p.1 • p.2.1, hmem p⟩ : SeidelVector)
          have hcont1 : Continuous (fun p : ℂˣ × SeidelVector => p.1 • p.2.1) :=
            continuous_smul.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
          exact Continuous.subtype_mk hcont1 hmem
        have htwI : @ContinuousSMul ℂˣ Y (cocharacterTwistAction k Y).toSMul _ _ :=
          MulAction.continuousSMul_compHom hcont
        have h2 : IsOpenQuotientMap (fun p : SeidelVector × Y => seidelMk k p.1 p.2) :=
          @isOpenQuotientMap_balancedProductMk ℂˣ _ _ _ SeidelVector Y _ _ _
            (cocharacterTwistAction k Y) hv htwI
        have hid : IsOpenQuotientMap (id : unitInterval → unitInterval) := IsOpenQuotientMap.id
        exact (hid.prodMap h2).isQuotientMap)
    case hA => exact isOpen_univ.prod (isOpen_ne_fun (f := fun p : SeidelVector × Y => p.1.val 1)
        ((continuous_apply (1 : Fin 2)).comp (continuous_subtypeVal.comp continuous_fst))
        continuous_const)
    case hsat =>
      intro a x ha hqx
      have h2 : seidelMk k x.2.1 x.2.2 ∈ seidelChartInfinity k Y := by
        have h := congrArg Prod.snd hqx
        rw [show seidelMk k x.2.1 x.2.2 = seidelMk k a.2.1 a.2.2 from h]
        exact (seidelChartInfinity_mk_iff k Y).mpr ha.2
      exact ⟨trivial, (seidelChartInfinity_mk_iff k Y).mp h2⟩
    case hF =>
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Set.domRestrict (Set.univ ×ˢ {q : SeidelVector × Y | q.1.val 1 ≠ 0})
          ((fun p : unitInterval × (SeidelVector × Y) =>
            if h : p.2.1.val 1 ≠ 0 then
              ⟨seidelMk k ⟨![(p.1.1 : ℂ) * p.2.1.val 0, p.2.1.val 1],
                  fun hh => h (congrFun hh 1)⟩ p.2.2,
                (seidelChartInfinity_mk_iff k Y).mpr h⟩
            else ⟨seidelFibreInfinity k Y p.2.2, by
              rw [seidelFibreInfinity_apply]
              exact (seidelChartInfinity_mk_iff k Y).mpr
                (show seidelInfinityVector.val 1 ≠ 0 from by
                  rw [seidelInfinityVector_val_one]; exact one_ne_zero)⟩) :
            unitInterval × (SeidelVector × Y) → ↥(seidelChartInfinity k Y))) =
          fun p => (⟨seidelMk k ⟨![(p.1.1.1 : ℂ) * p.1.2.1.val 0, p.1.2.1.val 1],
              fun h => p.2.2 (congrFun h 1)⟩ p.1.2.2,
            (seidelChartInfinity_mk_iff k Y).mpr p.2.2⟩ :
            ↥(seidelChartInfinity k Y)) := by
        funext p
        show (if h : (p.1).2.1.val 1 ≠ 0 then
            (⟨seidelMk k ⟨![((p.1).1.1 : ℂ) * (p.1).2.1.val 0, (p.1).2.1.val 1],
                fun hh => h (congrFun hh 1)⟩ (p.1).2.2,
              (seidelChartInfinity_mk_iff k Y).mpr h⟩ :
              ↥(seidelChartInfinity k Y)) else
            ⟨seidelFibreInfinity k Y (p.1).2.2, by
              rw [seidelFibreInfinity_apply]
              exact (seidelChartInfinity_mk_iff k Y).mpr
                (show seidelInfinityVector.val 1 ≠ 0 from by
                  rw [seidelInfinityVector_val_one]; exact one_ne_zero)⟩) = _
        have hp2 : (p.1).2.1.val 1 ≠ 0 := p.2.2
        rw [dif_pos hp2]
      rw [heq]
      have hvec : Continuous (fun p : ↥((Set.univ : Set unitInterval) ×ˢ {q : SeidelVector × Y | q.1.val 1 ≠ 0}) =>
          (⟨![(p.val.1.val : ℂ) * p.val.2.1.val 0, p.val.2.1.val 1],
            fun h => p.2.2 (congrFun h 1)⟩ : SeidelVector)) := by
        apply Continuous.subtype_mk _
          (fun (p : ↥((Set.univ : Set unitInterval) ×ˢ {q : SeidelVector × Y | q.1.val 1 ≠ 0})) h =>
            p.2.2 (congrFun h 1))
        refine continuous_pi fun i => ?_
        fin_cases i
        · show Continuous fun a : ↥((Set.univ : Set unitInterval) ×ˢ
              {q : SeidelVector × Y | q.1.val 1 ≠ 0}) =>
              (a.val.1.val : ℂ) * a.val.2.1.val (0 : Fin 2)
          exact (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp
              (continuous_fst.comp continuous_subtypeVal))).mul
            ((continuous_apply (0 : Fin 2)).comp (continuous_subtypeVal.comp
              (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))))
        · show Continuous fun a : ↥((Set.univ : Set unitInterval) ×ˢ
              {q : SeidelVector × Y | q.1.val 1 ≠ 0}) => a.val.2.1.val (1 : Fin 2)
          exact (continuous_apply (1 : Fin 2)).comp
            (continuous_subtypeVal.comp (continuous_fst.comp
              (continuous_snd.comp continuous_subtypeVal)))
      have hmk : Continuous (fun p : ↥((Set.univ : Set unitInterval) ×ˢ {q : SeidelVector × Y | q.1.val 1 ≠ 0}) =>
          seidelMk k ⟨![(p.val.1.val : ℂ) * p.val.2.1.val 0, p.val.2.1.val 1],
            fun h => p.2.2 (congrFun h 1)⟩ p.val.2.2) :=
        continuous_quotient_mk'.comp
          (hvec.prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)))
      exact Continuous.subtype_mk hmk (fun p => (seidelChartInfinity_mk_iff k Y).mpr p.2.2)
    case hg =>
      intro a ha
      have ha2 : a.2.1.val 1 ≠ 0 := ha.2
      show seidelChartHomotopyInfinity k Y (a.1, ⟨seidelMk k a.2.1 a.2.2,
          (seidelChartInfinity_mk_iff k Y).mpr ha2⟩) = _
      rw [seidelChartHomotopyInfinity_mk k Y a.1 ha2]
      rw [dif_pos ha2]
  exact hg'.comp (Continuous.subtype_mk
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    (fun p => ⟨(p.1, Classical.choose p.2.2), ⟨trivial, (Classical.choose_spec p.2.2).1⟩,
      Prod.ext rfl (Classical.choose_spec p.2.2).2⟩))

end

end HodgeAtoms

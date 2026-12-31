module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart_cohomology
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The intersection of the two charts of the Seidel space, as a space in its own right. -/
@[blueprint "seidel_overlap"]
abbrev SeidelOverlap : Type := ↥(seidelChartZero k Y ∩ seidelChartInfinity k Y)

/-- The residual torus action preserves the overlap of the charts. -/
instance seidelOverlapAction : MulAction (Bool → ℂˣ) (SeidelOverlap k Y) where
  smul t e := ⟨t • e.1, by
    obtain ⟨h0, h1⟩ := e.2
    constructor
    · obtain ⟨v, y, hv0, hv⟩ := seidelChartZero_exists_mk k Y ⟨e.1, h0⟩
      change e.1 = seidelMk k v y at hv
      have hte : t • e.1 = seidelMk k (scaleSecondCoordinate (t false) v) (t true • y) := by
        rw [hv]
        rfl
      rw [hte]
      exact (seidelChartZero_mk_iff k Y).mpr hv0
    · obtain ⟨v, y, hv1, hv⟩ := seidelChartInfinity_exists_mk k Y ⟨e.1, h1⟩
      change e.1 = seidelMk k v y at hv
      have hte : t • e.1 = seidelMk k (scaleSecondCoordinate (t false) v) (t true • y) := by
        rw [hv]
        rfl
      rw [hte]
      refine (seidelChartInfinity_mk_iff k Y).mpr ?_
      show (scaleSecondCoordinate (t false) v).val 1 ≠ 0
      show (t false : ℂ) * v.val 1 ≠ 0
      exact mul_ne_zero (t false).ne_zero hv1⟩
  one_smul e := Subtype.ext (one_smul (Bool → ℂˣ) e.1)
  mul_smul a b e := Subtype.ext (mul_smul a b e.1)

/-- The residual torus action on the overlap is continuous. -/
instance seidelOverlapAction_continuousSMul : ContinuousSMul (Bool → ℂˣ) (SeidelOverlap k Y) :=
  letI := seidelSpaceAction_continuousSMul k Y
  ⟨Continuous.subtype_mk
    ((continuous_smul.comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd)) :
      Continuous fun p : (Bool → ℂˣ) × SeidelOverlap k Y => p.1 • p.2.1))
    _⟩

/-- The overlap is the image of representatives with both coordinates nonzero. -/
@[blueprint "seidel_overlap_eq_image"]
theorem seidelOverlap_eq_image :
    seidelChartZero k Y ∩ seidelChartInfinity k Y =
      (fun p : SeidelVector × Y => seidelMk k p.1 p.2) ''
        {p | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0} := by
  ext x
  constructor
  · rintro ⟨hx0, hx1⟩
    obtain ⟨v, y, hv0, hv⟩ := seidelChartZero_exists_mk k Y ⟨x, hx0⟩
    obtain ⟨v', y', hv1, hv'⟩ := seidelChartInfinity_exists_mk k Y ⟨x, hx1⟩
    change x = seidelMk k v y at hv
    change x = seidelMk k v' y' at hv'
    refine ⟨(v, y), ⟨hv0, ?_⟩, hv.symm⟩
    -- the same class represented by `(v', y')` with `v'.val 1 ≠ 0` scales to `(v, y)`
    have hmk : seidelMk k v y = seidelMk k v' y' := by rw [← hv, ← hv']
    letI := cocharacterTwistAction k Y
    have hmk2 : TauCeti.BalancedProduct.mk ℂˣ v y =
        TauCeti.BalancedProduct.mk ℂˣ v' y' := hmk
    rw [TauCeti.BalancedProduct.mk_eq_mk_iff] at hmk2
    obtain ⟨s, hs, -⟩ := hmk2
    have e1 : v.val 1 = (s : ℂ) * v'.val 1 := by
      have := congrFun (congrArg Subtype.val hs) 1
      exact this.symm
    rw [e1]
    exact mul_ne_zero s.ne_zero hv1
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(seidelChartZero_mk_iff k Y).mpr hp.1,
      (seidelChartInfinity_mk_iff k Y).mpr hp.2⟩

/-- Every point of the overlap has a representative with both coordinates nonzero. -/
@[blueprint "seidel_overlap_exists"]
theorem seidelOverlap_exists (x : SeidelOverlap k Y) :
    ∃ (v : SeidelVector) (y : Y), v.val 0 ≠ 0 ∧ v.val 1 ≠ 0 ∧ seidelMk k v y = x.1 := by
  have hx : x.1 ∈ (fun p : SeidelVector × Y => seidelMk k p.1 p.2) ''
      {p | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0} := by
    rw [← seidelOverlap_eq_image k Y]
    exact x.2
  obtain ⟨⟨v, y⟩, hv, hvy⟩ := hx
  exact ⟨v, y, hv.1, hv.2, hvy⟩

end

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The ratio `v₁/v₀` of a point of the overlap, independent of the representative. -/
@[blueprint "seidel_overlap_ratio"]
noncomputable def seidelOverlapRatio (x : SeidelOverlap k Y) : ℂˣ :=
  let v := Classical.choose (seidelOverlap_exists k Y x)
  let h := Classical.choose_spec (Classical.choose_spec (seidelOverlap_exists k Y x))
  Units.mk0 (v.val 1) h.2.1 / Units.mk0 (v.val 0) h.1

/-- The ratio at a represented point is `v₁/v₀`. -/
@[blueprint "seidel_overlap_ratio_mk"]
theorem seidelOverlapRatio_mk {v : SeidelVector} {y : Y} (h0 : v.val 0 ≠ 0) (h1 : v.val 1 ≠ 0) :
    seidelOverlapRatio k Y ⟨seidelMk k v y,
        (seidelChartZero_mk_iff k Y).mpr h0, (seidelChartInfinity_mk_iff k Y).mpr h1⟩ =
      Units.mk0 (v.val 1) h1 / Units.mk0 (v.val 0) h0 := by
  classical
  unfold seidelOverlapRatio
  set x : SeidelOverlap k Y := ⟨seidelMk k v y,
    (seidelChartZero_mk_iff k Y).mpr h0, (seidelChartInfinity_mk_iff k Y).mpr h1⟩ with hxdef
  set v₀ := Classical.choose (seidelOverlap_exists k Y x) with hv₀def
  set y₀ := Classical.choose (Classical.choose_spec (seidelOverlap_exists k Y x)) with hy₀def
  set h₀ := Classical.choose_spec (Classical.choose_spec (seidelOverlap_exists k Y x)) with hh₀def
  have hmk : seidelMk k v₀ y₀ = seidelMk k v y := h₀.2.2
  letI := cocharacterTwistAction k Y
  have hmk2 : TauCeti.BalancedProduct.mk ℂˣ v₀ y₀ =
      TauCeti.BalancedProduct.mk ℂˣ v y := hmk
  rw [TauCeti.BalancedProduct.mk_eq_mk_iff] at hmk2
  obtain ⟨s, hs, -⟩ := hmk2
  have e0 : v₀.val 0 = (s : ℂ) * v.val 0 := (congrFun (congrArg Subtype.val hs) 0).symm
  have e1 : v₀.val 1 = (s : ℂ) * v.val 1 := (congrFun (congrArg Subtype.val hs) 1).symm
  show Units.mk0 (v₀.val 1) h₀.2.1 / Units.mk0 (v₀.val 0) h₀.1 =
    Units.mk0 (v.val 1) h1 / Units.mk0 (v.val 0) h0
  apply Units.ext
  simp only [Units.val_div_eq_div_val, Units.val_mk0, e0, e1]
  rw [mul_div_mul_left _ _ s.ne_zero]

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The Boolean torus action on `Y × ℂˣ` used for the overlap: first coordinate through
`true`, second through `false`. -/
instance seidelProdBoolAction : MulAction (Bool → ℂˣ) (Y × ℂˣ) :=
  @Prod.mulAction _ _ _ _ (MulAction.compHom Y (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true))
    (MulAction.compHom ℂˣ (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false))

/-- The Boolean torus action on `Y × ℂˣ` is continuous. -/
instance seidelProdBoolContinuousSMul : ContinuousSMul (Bool → ℂˣ) (Y × ℂˣ) where
  continuous_smul := by
    apply Continuous.prodMk
    · exact ((continuous_apply true).comp continuous_fst).smul
        (continuous_fst.comp continuous_snd)
    · exact ((continuous_apply false).comp continuous_fst).smul
        (continuous_snd.comp continuous_snd)

/-- The ratio coordinate of the overlap is continuous. -/
@[blueprint "seidel_overlap_ratio_continuous"]
theorem seidelOverlapRatio_continuous : Continuous (seidelOverlapRatio k Y) := by
  classical
  have hq : Topology.IsQuotientMap (fun p : SeidelVector × Y => seidelMk k p.1 p.2) :=
    isQuotientMap_quotient_mk'
      (s := @MulAction.orbitRel ℂˣ (SeidelVector × Y) _
        (@Prod.mulAction _ _ _ _ _ (cocharacterTwistAction k Y)))
  have hAopen : IsOpen {p : SeidelVector × Y | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0} := by
    show IsOpen ({p : SeidelVector × Y | p.1.val 0 ≠ 0} ∩ {p : SeidelVector × Y | p.1.val 1 ≠ 0})
    apply IsOpen.inter
    · exact isOpen_compl_singleton.preimage
        ((continuous_apply 0).comp (continuous_subtypeVal.comp continuous_fst))
    · exact isOpen_compl_singleton.preimage
        ((continuous_apply 1).comp (continuous_subtypeVal.comp continuous_fst))
  have hsat : ∀ ⦃a x : SeidelVector × Y⦄, a ∈ {p : SeidelVector × Y | p.1.val 0 ≠ 0 ∧
      p.1.val 1 ≠ 0} →
      (fun p : SeidelVector × Y => seidelMk k p.1 p.2) x =
        (fun p : SeidelVector × Y => seidelMk k p.1 p.2) a →
      x ∈ {p : SeidelVector × Y | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0} := by
    intro a x ha hx
    have hmk : seidelMk k x.1 x.2 = seidelMk k a.1 a.2 := hx
    constructor
    · exact (seidelChartZero_mk_iff k Y).mp (by
        rw [hmk]
        exact (seidelChartZero_mk_iff k Y).mpr ha.1)
    · exact (seidelChartInfinity_mk_iff k Y).mp (by
        rw [hmk]
        exact (seidelChartInfinity_mk_iff k Y).mpr ha.2)
  set F : SeidelVector × Y → ℂˣ := fun p =>
    (if h1 : p.1.val 1 ≠ 0 then Units.mk0 (p.1.val 1) h1 else 1) /
    (if h0 : p.1.val 0 ≠ 0 then Units.mk0 (p.1.val 0) h0 else 1) with hFdef
  have hFcont : ContinuousOn F {p : SeidelVector × Y | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0} := by
    rw [continuousOn_iff_continuous_restrict]
    have hmk0 : ∀ {g : {p : SeidelVector × Y | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0} → ℂ}
        {hg : ∀ p, g p ≠ 0}, Continuous g →
        Continuous (fun p => Units.mk0 (g p) (hg p)) := by
      intro g hg hgc
      refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · have hval : (Units.val ∘ fun p => Units.mk0 (g p) (hg p)) = g :=
          funext fun p => Units.val_mk0 (hg p)
        rw [hval]
        exact hgc
      · show Continuous (fun p => ((Units.mk0 (g p) (hg p))⁻¹ : ℂˣ).val)
        have hcoe : (fun p => ((Units.mk0 (g p) (hg p))⁻¹ : ℂˣ).val) =
            (fun p => (g p)⁻¹) := by
          funext p
          simp
        rw [hcoe]
        exact hgc.inv₀ hg
    have h1 : Continuous (fun p : {p : SeidelVector × Y | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0} =>
        Units.mk0 (p.1.1.val 1) p.2.2) :=
      hmk0 (((continuous_apply 1).comp (continuous_subtypeVal.comp continuous_fst)).comp
        continuous_subtypeVal)
    have h0 : Continuous (fun p : {p : SeidelVector × Y | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0} =>
        Units.mk0 (p.1.1.val 0) p.2.1) :=
      hmk0 (((continuous_apply 0).comp (continuous_subtypeVal.comp continuous_fst)).comp
        continuous_subtypeVal)
    refine (h1.mul h0.inv).congr ?_
    intro p
    simp only [hFdef, Set.domRestrict_apply, dif_pos p.2.2, dif_pos p.2.1, div_eq_mul_inv,
      Pi.mul_apply, Pi.inv_apply]
  set g : ↥((fun p : SeidelVector × Y => seidelMk k p.1 p.2) ''
      {p | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0}) → ℂˣ := fun x =>
    seidelOverlapRatio k Y ⟨x.1, by
      rw [seidelOverlap_eq_image k Y]
      exact x.2⟩ with hgdef
  have hg : ∀ a (ha : a ∈ {p : SeidelVector × Y | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0}),
      g ⟨seidelMk k a.1 a.2, Set.mem_image_of_mem _ ha⟩ = F a := by
    intro a ha
    have h1 : g ⟨seidelMk k a.1 a.2, Set.mem_image_of_mem _ ha⟩ =
        seidelOverlapRatio k Y ⟨seidelMk k a.1 a.2,
          (seidelChartZero_mk_iff k Y).mpr ha.1, (seidelChartInfinity_mk_iff k Y).mpr ha.2⟩ :=
      congrArg _ (Subtype.ext rfl)
    rw [h1, seidelOverlapRatio_mk k Y ha.1 ha.2]
    simp only [hFdef, dif_pos ha.2, dif_pos ha.1]
  have hgcont : Continuous g :=
    continuous_subtype_quotient_of_isQuotientMap hq hAopen hsat hFcont hg
  have hcast : Continuous (fun x : SeidelOverlap k Y =>
      (⟨x.1, by rw [← seidelOverlap_eq_image k Y]; exact x.2⟩ :
        ↥((fun p : SeidelVector × Y => seidelMk k p.1 p.2) ''
          {p | p.1.val 0 ≠ 0 ∧ p.1.val 1 ≠ 0}))) :=
    Continuous.subtype_mk continuous_subtypeVal _
  exact (hgcont.comp hcast).congr (fun x => congrArg _ (Subtype.ext rfl))

end


section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The vector `(1, c)` in the Seidel space. -/
@[blueprint "seidel_one_vector"]
def seidelOneVector (c : ℂˣ) : SeidelVector :=
  ⟨![1, (c : ℂ)], by
    intro h
    have h0 := congrFun h 0
    simp at h0⟩

/-- The first coordinate of `(1, c)` is `1`. -/
@[blueprint "seidel_one_vector_val_zero"]
theorem seidelOneVector_val_zero (c : ℂˣ) : (seidelOneVector c).val 0 = 1 := by
  simp [seidelOneVector]

/-- The second coordinate of `(1, c)` is `c`. -/
@[blueprint "seidel_one_vector_val_one"]
theorem seidelOneVector_val_one (c : ℂˣ) : (seidelOneVector c).val 1 = (c : ℂ) := by
  simp [seidelOneVector]

/-- The projection of the overlap to `Y` through the zero chart. -/
@[blueprint "seidel_overlap_proj_zero_map"]
def seidelOverlapProjZeroMap : C(SeidelOverlap k Y, Y) :=
  ⟨fun x => seidelChartProjZero k Y ⟨x.1, x.2.1⟩,
    (seidelChartProjZero_continuous k Y).comp
      (Continuous.subtype_mk continuous_subtypeVal _)⟩

/-- The projection of the overlap to `Y` through the infinity chart. -/
@[blueprint "seidel_overlap_proj_infinity_map"]
def seidelOverlapProjInfinityMap : C(SeidelOverlap k Y, Y) :=
  ⟨fun x => seidelChartProjInfinity k Y ⟨x.1, x.2.2⟩,
    (seidelChartProjInfinity_continuous k Y).comp
      (Continuous.subtype_mk continuous_subtypeVal _)⟩

/-- The zero-chart projection of the overlap is equivariant for the character `0`. -/
@[blueprint "seidel_overlap_proj_zero_equivariant"]
theorem seidelOverlapProjZero_equivariant (t : Bool → ℂˣ) (x : SeidelOverlap k Y) :
    seidelOverlapProjZeroMap k Y (t • x) =
      seidelFibreCharacter 0 t • seidelOverlapProjZeroMap k Y x := by
  have hsub : (⟨(t • x).1, (t • x).2.1⟩ : ↥(seidelChartZero k Y)) = t • ⟨x.1, x.2.1⟩ :=
    Subtype.ext rfl
  show seidelChartProjZero k Y ⟨(t • x).1, (t • x).2.1⟩ =
    seidelFibreCharacter 0 t • seidelChartProjZero k Y ⟨x.1, x.2.1⟩
  rw [hsub]
  exact seidelChartProjZero_equivariant k Y t ⟨x.1, x.2.1⟩

/-- The infinity-chart projection of the overlap is equivariant for the character `k`. -/
@[blueprint "seidel_overlap_proj_infinity_equivariant"]
theorem seidelOverlapProjInfinity_equivariant (t : Bool → ℂˣ) (x : SeidelOverlap k Y) :
    seidelOverlapProjInfinityMap k Y (t • x) =
      seidelFibreCharacter k t • seidelOverlapProjInfinityMap k Y x := by
  have hsub : (⟨(t • x).1, (t • x).2.2⟩ : ↥(seidelChartInfinity k Y)) =
      t • ⟨x.1, x.2.2⟩ := Subtype.ext rfl
  show seidelChartProjInfinity k Y ⟨(t • x).1, (t • x).2.2⟩ =
    seidelFibreCharacter k t • seidelChartProjInfinity k Y ⟨x.1, x.2.2⟩
  rw [hsub]
  exact seidelChartProjInfinity_equivariant k Y t ⟨x.1, x.2.2⟩

/-- The point of the overlap with given projection `y` and ratio `c`. -/
@[blueprint "seidel_overlap_mk_point"]
def seidelOverlapMkPoint (p : Y × ℂˣ) : SeidelOverlap k Y :=
  ⟨seidelMk k (seidelOneVector p.2) p.1,
    (seidelChartZero_mk_iff k Y).mpr (by rw [seidelOneVector_val_zero]; exact one_ne_zero),
    (seidelChartInfinity_mk_iff k Y).mpr (by
      rw [seidelOneVector_val_one]; exact p.2.ne_zero)⟩

/-- The overlap is homeomorphic to `Y × ℂˣ`, by the zero-chart projection and the ratio. -/
@[blueprint "seidel_overlap_homeomorph"]
noncomputable def seidelOverlapHomeomorph : SeidelOverlap k Y ≃ₜ Y × ℂˣ where
  toFun x := (seidelOverlapProjZeroMap k Y x, seidelOverlapRatio k Y x)
  invFun p := seidelOverlapMkPoint k Y p
  left_inv x := by
    apply Subtype.ext
    obtain ⟨v, y, h0, h1, hv⟩ := seidelOverlap_exists k Y x
    have hsub0 : (⟨x.1, x.2.1⟩ : ↥(seidelChartZero k Y)) =
        ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr h0⟩ := Subtype.ext hv.symm
    have hproj : seidelOverlapProjZeroMap k Y x =
        (Units.mk0 (v.val 0) h0) ^ (-k) • y := by
      show seidelChartProjZero k Y ⟨x.1, x.2.1⟩ = _
      rw [hsub0, seidelChartProjZero_mk k Y h0]
    have hsub : x = ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr h0,
        (seidelChartInfinity_mk_iff k Y).mpr h1⟩ := Subtype.ext hv.symm
    have hratio : seidelOverlapRatio k Y x =
        Units.mk0 (v.val 1) h1 / Units.mk0 (v.val 0) h0 := by
      rw [hsub]
      exact seidelOverlapRatio_mk k Y h0 h1
    have hscale1 : Units.mk0 (v.val 0) h0 • seidelOneVector (seidelOverlapRatio k Y x) = v := by
      apply Subtype.ext
      funext i
      fin_cases i
      · show ((Units.mk0 (v.val 0) h0 • seidelOneVector (seidelOverlapRatio k Y x)) : SeidelVector).val 0 = v.val 0
        show (Units.mk0 (v.val 0) h0 : ℂ) * (seidelOneVector (seidelOverlapRatio k Y x)).val 0 = v.val 0
        rw [seidelOneVector_val_zero]
        simp
      · show ((Units.mk0 (v.val 0) h0 • seidelOneVector (seidelOverlapRatio k Y x)) : SeidelVector).val 1 = v.val 1
        show (Units.mk0 (v.val 0) h0 : ℂ) * (seidelOneVector (seidelOverlapRatio k Y x)).val 1 = v.val 1
        rw [seidelOneVector_val_one, hratio]
        simp only [Units.val_div_eq_div_val, Units.val_mk0]
        field_simp
    have hscale2 : ((Units.mk0 (v.val 0) h0) ^ k) •
        seidelOverlapProjZeroMap k Y x = y := by
      rw [hproj, smul_smul, ← zpow_add]
      simp
    show seidelMk k (seidelOneVector (seidelOverlapRatio k Y x))
        (seidelOverlapProjZeroMap k Y x) = x.1
    rw [← seidelMk_smul, hscale1, hscale2]
    exact hv
  right_inv p := by
    obtain ⟨y, c⟩ := p
    apply Prod.ext
    · show seidelOverlapProjZeroMap k Y (seidelOverlapMkPoint k Y (y, c)) = y
      show seidelChartProjZero k Y ⟨seidelMk k (seidelOneVector c) y, _⟩ = y
      convert seidelChartProjZero_mk k Y (v := seidelOneVector c)
        (by rw [seidelOneVector_val_zero]; exact one_ne_zero) using 2
      simp [seidelOneVector_val_zero]
    · show seidelOverlapRatio k Y (seidelOverlapMkPoint k Y (y, c)) = c
      have hsub : seidelOverlapMkPoint k Y (y, c) =
          ⟨seidelMk k (seidelOneVector c) y,
            (seidelChartZero_mk_iff k Y).mpr (by rw [seidelOneVector_val_zero]; exact one_ne_zero),
            (seidelChartInfinity_mk_iff k Y).mpr (by
              rw [seidelOneVector_val_one]; exact c.ne_zero)⟩ := Subtype.ext rfl
      rw [hsub, seidelOverlapRatio_mk k Y (by rw [seidelOneVector_val_zero]; exact one_ne_zero)
        (by rw [seidelOneVector_val_one]; exact c.ne_zero)]
      apply Units.ext
      simp [seidelOneVector_val_one, seidelOneVector_val_zero]
  continuous_toFun :=
    (seidelOverlapProjZeroMap k Y).continuous.prodMk (seidelOverlapRatio_continuous k Y)
  continuous_invFun := by
    have hmk : Continuous (fun p : Y × ℂˣ => seidelMk k (seidelOneVector p.2) p.1) := by
      apply continuous_quotient_mk'.comp
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        · apply continuous_pi
          intro i
          fin_cases i
          · simp only [seidelOneVector, Matrix.cons_val_zero]
            exact continuous_const
          · exact Units.continuous_val.comp continuous_snd
      · exact continuous_fst
    exact Continuous.subtype_mk hmk (fun p => (seidelOverlapMkPoint k Y p).2)

/-- The first coordinate of the overlap homeomorphism is the zero-chart projection. -/
@[blueprint "seidel_overlap_homeomorph_fst_apply"]
theorem seidelOverlapHomeomorph_fst_apply (x : SeidelOverlap k Y) :
    (seidelOverlapHomeomorph k Y x).1 = seidelOverlapProjZeroMap k Y x := by
  simp only [seidelOverlapHomeomorph]
  rfl

/-- The second coordinate of the overlap homeomorphism is the ratio coordinate. -/
@[blueprint "seidel_overlap_homeomorph_snd_apply"]
theorem seidelOverlapHomeomorph_snd_apply (x : SeidelOverlap k Y) :
    (seidelOverlapHomeomorph k Y x).2 = seidelOverlapRatio k Y x := by
  simp only [seidelOverlapHomeomorph]
  rfl

/-- The zero-chart projection of the overlap at a point. -/
@[blueprint "seidel_overlap_proj_zero_map_apply"]
theorem seidelOverlapProjZeroMap_apply (x : SeidelOverlap k Y) :
    seidelOverlapProjZeroMap k Y x = seidelChartProjZero k Y ⟨x.1, x.2.1⟩ := by
  simp only [seidelOverlapProjZeroMap]
  rfl

/-- The infinity-chart projection of the overlap at a point. -/
@[blueprint "seidel_overlap_proj_infinity_map_apply"]
theorem seidelOverlapProjInfinityMap_apply (x : SeidelOverlap k Y) :
    seidelOverlapProjInfinityMap k Y x = seidelChartProjInfinity k Y ⟨x.1, x.2.2⟩ := by
  simp only [seidelOverlapProjInfinityMap]
  rfl

/-- The Boolean torus action on the overlap is the ambient action on the underlying point. -/
@[blueprint "seidel_overlap_smul_val"]
theorem seidelOverlap_smul_val (t : Bool → ℂˣ) (x : SeidelOverlap k Y) :
    (t • x).1 = t • x.1 := rfl

/-- The overlap homeomorphism is equivariant for the Boolean torus action. -/
@[blueprint "seidel_overlap_homeomorph_equivariant"]
theorem seidelOverlapHomeomorph_equivariant (t : Bool → ℂˣ) (x : SeidelOverlap k Y) :
    seidelOverlapHomeomorph k Y (t • x) = t • seidelOverlapHomeomorph k Y x := by
  apply Prod.ext
  · show seidelOverlapProjZeroMap k Y (t • x) = t true • seidelOverlapProjZeroMap k Y x
    rw [seidelOverlapProjZero_equivariant]
    have hchar : seidelFibreCharacter 0 t = t true := by
      change t true * (t false) ^ (-(0 : ℤ)) = t true
      simp
    rw [hchar]
  · obtain ⟨v, y, h0, h1, hv⟩ := seidelOverlap_exists k Y x
    have hsub : x = ⟨seidelMk k v y, (seidelChartZero_mk_iff k Y).mpr h0,
        (seidelChartInfinity_mk_iff k Y).mpr h1⟩ := Subtype.ext hv.symm
    have hratio : seidelOverlapRatio k Y x =
        Units.mk0 (v.val 1) h1 / Units.mk0 (v.val 0) h0 := by
      rw [hsub]
      exact seidelOverlapRatio_mk k Y h0 h1
    have htx : (t • x).1 =
        seidelMk k (scaleSecondCoordinate (t false) v) (t true • y) := by
      have h1 : (t • x).1 = t • x.1 := rfl
      rw [h1, ← hv]
      rfl
    have hratio_tx : seidelOverlapRatio k Y (t • x) =
        Units.mk0 ((t false : ℂ) * v.val 1) (mul_ne_zero (t false).ne_zero h1) /
          Units.mk0 (v.val 0) h0 := by
      have hsubt : (t • x) = ⟨seidelMk k (scaleSecondCoordinate (t false) v) (t true • y),
          (seidelChartZero_mk_iff k Y).mpr h0,
          (seidelChartInfinity_mk_iff k Y).mpr (mul_ne_zero (t false).ne_zero h1)⟩ :=
        Subtype.ext htx
      rw [hsubt]
      exact seidelOverlapRatio_mk (v := scaleSecondCoordinate (t false) v) (y := t true • y) k Y h0
        (mul_ne_zero (t false).ne_zero h1)
    show seidelOverlapRatio k Y (t • x) = t false * seidelOverlapRatio k Y x
    rw [hratio_tx, hratio]
    apply Units.ext
    simp only [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mul, mul_div_assoc]

end


end

end HodgeAtoms

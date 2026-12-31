module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Veronese
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.DegreeOne
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Localization
import TauCeti.RingTheory.GradedAlgebra.Veronese.Basic

public section

open AlgebraicGeometry CategoryTheory DirectSum

namespace HodgeAtoms

universe u

variable {Y : Scheme.{u}} (B : CommMon (GradedObject ℕ Y.Modules))

/-- Over the open `V`, every degree `m d` section of `B` with `m ≠ 0` lies in the `m`-th power of
the degree `d` sections. -/
private def PowersFill (d : ℕ) (V : Y.Opens) : Prop :=
  ∀ m : ℕ, m ≠ 0 → B.gradedSectionsGrading V (m * d) ≤ B.gradedSectionsGrading V d ^ m

/-- Restriction of graded sections preserves degrees. -/
private theorem restrict_mem {U V : Y.Opens} (i : V ⟶ U) {d : ℕ} {x : ⨁ n, Γ(B.X n, U)}
    (hx : x ∈ B.gradedSectionsGrading U d) :
    B.restrictGradedSections i x ∈ B.gradedSectionsGrading V d := by
  simpa using (B.restrictGradedSectionsGradedHom i).map_mem hx

/-- Restriction of graded sections carries powers of a homogeneous piece into the powers. -/
private theorem restrict_mem_pow {U V : Y.Opens} (i : V ⟶ U) (d m : ℕ) (hm : m ≠ 0)
    {x : ⨁ n, Γ(B.X n, U)} (hx : x ∈ B.gradedSectionsGrading U d ^ m) :
    B.restrictGradedSections i x ∈ B.gradedSectionsGrading V d ^ m := by
  induction m generalizing x with
  | zero => exact absurd rfl hm
  | succ m ih =>
    have h1 : ∀ y ∈ B.gradedSectionsGrading U d,
        B.restrictGradedSections i y ∈ B.gradedSectionsGrading V d := fun y hy =>
      restrict_mem B i hy
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [zero_add, pow_one] at hx ⊢
      exact h1 x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on
      (C := fun z => B.restrictGradedSections i z ∈
        B.gradedSectionsGrading V d ^ m * B.gradedSectionsGrading V d) hx
      (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [map_mul]
      exact Submodule.mul_mem_mul (ih hm0 ha) (h1 b hb)
    · rw [map_add]
      exact add_mem ha hb

/-- A degree `n` section over `D(f)` is, after multiplying by a power of `f`, the restriction of a
degree `n` section over the affine open `U`. -/
private theorem exists_pow_mul_eq_restrict [∀ n, (B.X n).IsQuasicoherent] {U : Y.Opens}
    (hU : IsAffineOpen U) (f : Γ(Y, U)) {n : ℕ} {x : ⨁ k, Γ(B.X k, Y.basicOpen f)}
    (hx : x ∈ B.gradedSectionsGrading (Y.basicOpen f) n) :
    ∃ k : ℕ, ∃ s ∈ B.gradedSectionsGrading U n,
      B.restrictGradedSections (homOfLE (Y.basicOpen_le f))
          (algebraMap Γ(Y, U) (⨁ j, Γ(B.X j, U)) f ^ k) * x =
        B.restrictGradedSections (homOfLE (Y.basicOpen_le f)) s := by
  letI := (B.restrictGradedSections (homOfLE (Y.basicOpen_le f))).toAlgebra
  haveI := B.isLocalization_gradedSections_basicOpen hU f
  obtain ⟨⟨y, t, k, rfl⟩, h⟩ :=
    IsLocalization.surj (Submonoid.powers (algebraMap Γ(Y, U) (⨁ j, Γ(B.X j, U)) f)) x
  change x * B.restrictGradedSections (homOfLE (Y.basicOpen_le f))
      (algebraMap Γ(Y, U) (⨁ j, Γ(B.X j, U)) f ^ k) =
    B.restrictGradedSections (homOfLE (Y.basicOpen_le f)) y at h
  refine ⟨k, DirectSum.of (fun j => Γ(B.X j, U)) n (y n), B.of_mem_gradedSectionsGrading n _, ?_⟩
  obtain ⟨x0, rfl⟩ := DirectSum.mem_summand.mp hx
  have hf : B.restrictGradedSections (homOfLE (Y.basicOpen_le f))
      (algebraMap Γ(Y, U) (⨁ j, Γ(B.X j, U)) f ^ k) =
      algebraMap Γ(Y, Y.basicOpen f) (⨁ j, Γ(B.X j, Y.basicOpen f))
        (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op f ^ k) := by
    rw [map_pow, B.restrictGradedSections_algebraMap, ← map_pow]
  rw [B.restrictGradedSections_of]
  rw [hf, mul_comm, ← Algebra.smul_def] at h
  rw [hf, ← Algebra.smul_def]
  refine h.trans (DFunLike.ext _ _ fun j => ?_)
  by_cases hj : j = n
  · subst hj
    rw [DirectSum.of_eq_same]
    rw [B.restrictGradedSections_apply]
  · have h' := congrArg (fun z : ⨁ i, Γ(B.X i, Y.basicOpen f) => z j) h
    change _ = (B.restrictGradedSections (homOfLE (Y.basicOpen_le f)) y) j at h'
    rw [← h', DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ hj,
      DirectSum.of_eq_of_ne _ _ _ hj, smul_zero]

/-- The power-filling property passes from an affine open to its basic opens. -/
private theorem powersFill_basicOpen [∀ n, (B.X n).IsQuasicoherent] {U : Y.Opens}
    (hU : IsAffineOpen U) (f : Γ(Y, U)) {d : ℕ} (h : PowersFill B d U) :
    PowersFill B d (Y.basicOpen f) := by
  intro m hm x hx
  obtain ⟨k, s, hs, hks⟩ := exists_pow_mul_eq_restrict B hU f hx
  have hmem := restrict_mem_pow B (homOfLE (Y.basicOpen_le f)) d m hm (h m hm hs)
  have hu : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op f ^ k) :=
    (Y.toRingedSpace.isUnit_res_basicOpen f).pow k
  obtain ⟨v, hv⟩ := hu
  have hx' : x = (↑v⁻¹ : Γ(Y, Y.basicOpen f)) •
      B.restrictGradedSections (homOfLE (Y.basicOpen_le f)) s := by
    rw [← hks, map_pow, B.restrictGradedSections_algebraMap, ← map_pow, ← Algebra.smul_def,
      ← hv, smul_smul, Units.inv_mul, one_smul]
  rw [hx']
  exact Submodule.smul_mem _ _ hmem

/-- The power-filling property is local on an affine open. -/
private theorem powersFill_of_basicOpen [∀ n, (B.X n).IsQuasicoherent] {U : Y.Opens}
    (hU : IsAffineOpen U) {d : ℕ} (S : Set Γ(Y, U)) (hS : Ideal.span S = ⊤)
    (h : ∀ f ∈ S, PowersFill B d (Y.basicOpen f)) : PowersFill B d U := by
  intro m hm x hx
  let N : Submodule Γ(Y, U) (⨁ j, Γ(B.X j, U)) := B.gradedSectionsGrading U d ^ m
  let I : Ideal Γ(Y, U) := N.colon {x}
  have hI : Ideal.span S ≤ I.radical := by
    rw [Ideal.span_le]
    intro f hf
    letI := (B.restrictGradedSections (homOfLE (Y.basicOpen_le f))).toAlgebra
    haveI := B.isLocalization_gradedSections_basicOpen hU f
    let ρ := B.restrictGradedSections (homOfLE (Y.basicOpen_le f))
    let φ : Γ(Y, U) →+* (⨁ j, Γ(B.X j, U)) := algebraMap _ _
    let ψ : Γ(Y, Y.basicOpen f) →+* (⨁ j, Γ(B.X j, Y.basicOpen f)) := algebraMap _ _
    have hρφ : ∀ r, ρ (φ r) = ψ (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op r) :=
      fun r => B.restrictGradedSections_algebraMap _ r
    -- Every element of the power over `D(f)` comes from `N` after multiplying by a power of `f`.
    have key : ∀ y ∈ B.gradedSectionsGrading (Y.basicOpen f) d ^ m,
        ∃ k : ℕ, ∃ z ∈ N, ρ (φ f ^ k) * y = ρ z := by
      clear hx I
      change ∀ y ∈ B.gradedSectionsGrading (Y.basicOpen f) d ^ m,
        ∃ k : ℕ, ∃ z ∈ B.gradedSectionsGrading U d ^ m, ρ (φ f ^ k) * y = ρ z
      clear N
      induction m with
      | zero => exact absurd rfl hm
      | succ m ih =>
        have h1 : ∀ y ∈ B.gradedSectionsGrading (Y.basicOpen f) d,
            ∃ k : ℕ, ∃ z ∈ B.gradedSectionsGrading U d, ρ (φ f ^ k) * y = ρ z :=
          fun y hy => exists_pow_mul_eq_restrict B hU f hy
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa only [zero_add, pow_one] using h1
        intro y hy
        rw [pow_succ] at hy
        refine Submodule.mul_induction_on
          (C := fun y => ∃ k : ℕ, ∃ z ∈ B.gradedSectionsGrading U d ^ (m + 1),
            ρ (φ f ^ k) * y = ρ z) hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
        · obtain ⟨k, z, hz, e⟩ := ih hm0 a ha
          obtain ⟨l, w, hw, e'⟩ := h1 b hb
          refine ⟨k + l, z * w, ?_, ?_⟩
          · rw [pow_succ]; exact Submodule.mul_mem_mul hz hw
          · rw [pow_add, map_mul, map_mul, ← e, ← e']; ring
        · obtain ⟨k, z, hz, e⟩ := ha
          obtain ⟨l, w, hw, e'⟩ := hb
          refine ⟨k + l, φ f ^ l * z + φ f ^ k * w, ?_, ?_⟩
          · refine add_mem ?_ ?_
            · rw [← map_pow, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hz
            · rw [← map_pow, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hw
          · simp only [map_add, map_mul, pow_add]
            rw [← e, ← e']; ring
    have hρx : ρ x ∈ B.gradedSectionsGrading (Y.basicOpen f) d ^ m :=
      h f hf m hm (restrict_mem B (homOfLE (Y.basicOpen_le f)) hx)
    obtain ⟨k, z, hz, e⟩ := key _ hρx
    have e' : algebraMap (⨁ j, Γ(B.X j, U)) (⨁ j, Γ(B.X j, Y.basicOpen f)) (φ f ^ k * x) =
        algebraMap (⨁ j, Γ(B.X j, U)) (⨁ j, Γ(B.X j, Y.basicOpen f)) z := by
      change ρ (φ f ^ k * x) = ρ z
      rw [map_mul, e]
    obtain ⟨⟨c, l, rfl⟩, hc⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers (φ f)) e'
    change φ f ^ l * (φ f ^ k * x) = φ f ^ l * z at hc
    refine ⟨l + k, ?_⟩
    change f ^ (l + k) ∈ N.colon {x}
    rw [Submodule.mem_colon_singleton, Algebra.smul_def]
    change φ (f ^ (l + k)) * x ∈ N
    rw [map_pow, pow_add, mul_assoc, hc, ← map_pow, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hz
  have h1 : (1 : Γ(Y, U)) ∈ I.radical := hI (hS ▸ Submodule.mem_top)
  obtain ⟨k, hk⟩ := h1
  rw [one_pow] at hk
  have := Submodule.mem_colon_singleton.mp hk
  rwa [one_smul] at this

/-- Over one affine open with finitely generated graded sections, all sufficiently divisible
degrees fill the powers. -/
private theorem exists_powersFill {U : Y.Opens}
    [Algebra.FiniteType Γ(Y, U) (⨁ n, Γ(B.X n, U))] :
    ∃ e : ℕ, 0 < e ∧ ∀ d : ℕ, e ∣ d → PowersFill B d U := by
  haveI : Algebra.FiniteType (B.gradedSectionsGrading U 0) (⨁ n, Γ(B.X n, U)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType Γ(Y, U) (B.gradedSectionsGrading U 0) _
  obtain ⟨e, he, h⟩ := TauCeti.GradedAlgebra.exists_grade_mul_eq_pow (B.gradedSectionsGrading U)
  exact ⟨e, he, fun d hd m hm => (h hd hm).le⟩

/-- If over every affine open the degree `m d` sections are products of degree `d` sections, then
the `d`-th Veronese subalgebra is generated in degree one. -/
private theorem veronese_isGeneratedInDegreeOne_of_powersFill {d : ℕ} (hd : d ≠ 0)
    (h : ∀ U : Y.Opens, IsAffineOpen U → PowersFill B d U) :
    (B.veronese d).IsGeneratedInDegreeOne := by
  rw [CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top]
  intro U hU
  set S0 := ((B.veronese d).gradedSectionsGrading U 0 :
    Set (⨁ n, Γ((B.veronese d).X n, U)))
  set S1 := ((B.veronese d).gradedSectionsGrading U 1 :
    Set (⨁ n, Γ((B.veronese d).X n, U)))
  set K := Algebra.adjoin Γ(Y, U) (S0 ∪ S1)
  set F := B.veroneseSectionsAlgHom d U
  have hhom : ∀ (k : ℕ), ∀ x ∈ (B.veronese d).gradedSectionsGrading U k, x ∈ K := by
    intro k x hx
    rcases eq_or_ne k 0 with rfl | hk
    · exact Algebra.subset_adjoin (Or.inl hx)
    have h1 : B.gradedSectionsGrading U d ≤ Subalgebra.toSubmodule (K.map F) := by
      intro y hy
      have hy' : y ∈ B.gradedSectionsGrading U (d * 1) := by rwa [mul_one]
      have hv : (⟨y, TauCeti.GradedAlgebra.mem_veronese_of_mem hy'⟩ :
          TauCeti.GradedAlgebra.veronese (B.gradedSectionsGrading U) d) ∈
          TauCeti.GradedAlgebra.veroneseGrading (B.gradedSectionsGrading U) d 1 :=
        TauCeti.GradedAlgebra.mem_veroneseGrading.mpr hy'
      rw [← B.map_veroneseSectionsEquiv_gradedSectionsGrading d U hd 1] at hv
      obtain ⟨z, hz, e⟩ := Submodule.mem_map.mp hv
      refine ⟨z, Algebra.subset_adjoin (Or.inr hz), ?_⟩
      have e1 := congrArg Subtype.val e
      simp only [AlgEquiv.toLinearEquiv_toLinearMap, AlgEquiv.toLinearMap_apply,
        CommMon.coe_veroneseSectionsEquiv] at e1
      exact e1
    have h2 : F x ∈ B.gradedSectionsGrading U d ^ k := by
      have := B.veroneseSectionsAlgHom_mem_gradedSectionsGrading d U hx
      rw [mul_comm] at this
      exact h U hU k hk this
    have h3 : ∀ j : ℕ, B.gradedSectionsGrading U d ^ (j + 1) ≤
        Subalgebra.toSubmodule (K.map F) := by
      intro j
      induction j with
      | zero => rwa [zero_add, pow_one]
      | succ j ih =>
        rw [pow_succ]
        exact Submodule.mul_le.mpr fun a ha b hb => (K.map F).mul_mem (ih ha) (h1 hb)
    have h4 : F x ∈ Subalgebra.toSubmodule (K.map F) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact h3 j h2
    obtain ⟨z, hz, e⟩ := h4
    rwa [← B.veroneseSectionsAlgHom_injective d U hd e]
  rw [eq_top_iff]
  rintro x -
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of k y => exact hhom k _ ((B.veronese d).of_mem_gradedSectionsGrading k y)
  | add a b ha hb => exact add_mem ha hb

/-- A graded quasi-coherent algebra on a quasi-compact scheme whose rings of sections over affine
opens are finitely generated has a Veronese subalgebra generated in degree one. -/
@[blueprint "veronese_generated_in_degree_one_of_finite_type"]
theorem exists_veronese_isGeneratedInDegreeOne_of_finiteType [∀ n, (B.X n).IsQuasicoherent]
    [CompactSpace Y]
    (hft : ∀ W : Y.affineOpens, Algebra.FiniteType Γ(Y, W.1) (⨁ n, Γ(B.X n, W.1))) :
    ∃ d : ℕ, 0 < d ∧ (B.veronese d).IsGeneratedInDegreeOne := by
  have hloc : ∀ W : Y.affineOpens, ∃ e : ℕ, 0 < e ∧ ∀ d : ℕ, e ∣ d → PowersFill B d W.1 := by
    intro W
    haveI := hft W
    exact exists_powersFill B
  choose e he h using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun W : Y.affineOpens => (W.1 : Set Y))
    (fun W => W.1.isOpen) (by
      intro y _
      obtain ⟨V, hV, hy, -⟩ := exists_isAffineOpen_mem_and_subset
        (TopologicalSpace.Opens.mem_top y)
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hy⟩)
  let d := ∏ W ∈ t, e W
  have hd : 0 < d := Finset.prod_pos fun W _ => he W
  refine ⟨d, hd, veronese_isGeneratedInDegreeOne_of_powersFill B hd.ne' fun U hU => ?_⟩
  refine powersFill_of_basicOpen B hU {f | PowersFill B d (Y.basicOpen f)} ?_ fun f hf => hf
  apply hU.self_le_iSup_basicOpen_iff.mp
  intro x hx
  obtain ⟨W, hWt, hxW⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter hU W.2 x ⟨hx, hxW⟩
  have hf : PowersFill B d (Y.basicOpen f) :=
    hfg ▸ powersFill_basicOpen B W.2 g (h W d (Finset.dvd_prod_of_mem e hWt))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hf⟩, hxf⟩

end HodgeAtoms

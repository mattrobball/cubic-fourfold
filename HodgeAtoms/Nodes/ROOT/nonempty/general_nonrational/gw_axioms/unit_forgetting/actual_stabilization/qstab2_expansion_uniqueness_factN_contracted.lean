module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L3_pole
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_chart

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **FACT N for functions.** Let `j` embed the projective line as a closed subscheme of `X`, let
`P` be the image of the point at infinity, and let `t` generate the ideal of `P` on an affine
neighbourhood `N` of `P`. Let `f` be a function on an open `D` containing the affine line such that
`t * f` extends to a function `ψ` on `N` which does not vanish at `P`, so that `f` has a simple
pole at `P`. Then `f` takes distinct values at distinct points of the affine line. -/
theorem eval_injective_of_closedImmersion_simple_pole (K : Type u) [Field K] [Infinite K]
    {X : Scheme.{u}} (j : projectiveLine K ⟶ X) [IsClosedImmersion j]
    (D N : X.Opens) (hN : IsAffineOpen N) (hD : chartOpen K 0 ≤ j ⁻¹ᵁ D)
    (hinf : j (projectiveLine.infinitySection K (IsLocalRing.closedPoint K)) ∈ N)
    (t ψ : Γ(X, N)) (f : Γ(X, D))
    (hker : (projectiveLine.infinitySection K ≫ j).ker.ideal ⟨N, hN⟩ = Ideal.span {t})
    (hψ : (projectiveLine.infinitySection K ≫ j).app N ψ ≠ 0)
    (hrel : X.presheaf.map (homOfLE (inf_le_right : D ⊓ N ≤ N)).op t *
        X.presheaf.map (homOfLE (inf_le_left : D ⊓ N ≤ D)).op f =
      X.presheaf.map (homOfLE (inf_le_right : D ⊓ N ≤ N)).op ψ) :
    Function.Injective fun a : K =>
      ((projectiveLine.chartSectionsEquiv K 0) (j.appLE D (chartOpen K 0) hD f)).eval a := by
  set ι := projectiveLine.infinitySection K with hι
  set z : projectiveLine K := ι (IsLocalRing.closedPoint K) with hz
  have hpt : ∀ x : Spec (.of K), x = IsLocalRing.closedPoint K := fun x =>
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  -- the point at infinity is the only point off the first chart, and it lies on the second
  have hchart : chartOpen K 0 = (projectiveLine.polynomialChartι K 0).opensRange := by
    rw [chartOpen, Scheme.Hom.image_top_eq_opensRange,
      projectiveLine.opensRange_polynomialChartι, ← projectiveLine.image_awayι_top,
      ← Scheme.Hom.image_top_eq_opensRange]
  have hcompl : ∀ x : projectiveLine K, x ∉ chartOpen K 0 → x = z := by
    intro x hx
    rw [hchart] at hx
    have hx' : x ∈ (Set.range (projectiveLine.polynomialChartι K 0))ᶜ := hx
    rw [← projectiveLine.range_infinitySection] at hx'
    obtain ⟨y, hy⟩ := hx'
    rw [← hy, hpt y]
  have hle1 : (⊤ : (Spec (.of K)).Opens) ≤ ι ⁻¹ᵁ chartOpen K 1 := by
    have h := top_le_polynomialPoint_preimage_chartOpen K 1 0
    rwa [projectiveLine.polynomialPoint_zero] at h
  have hz1 : z ∈ chartOpen K 1 := hle1 (show IsLocalRing.closedPoint K ∈ ⊤ from trivial)
  -- shrink `N` so that its preimage lies in the second chart
  have hzN : z ∈ j ⁻¹ᵁ N := hinf
  have hA : IsAffineOpen (j ⁻¹ᵁ N) := hN.preimage j
  obtain ⟨r, hr, hzr⟩ := hA.exists_basicOpen_le (V := j ⁻¹ᵁ N ⊓ chartOpen K 1)
    ⟨z, hzN, hz1⟩ hzN
  obtain ⟨ρ, hρ⟩ := j.app_surjective N hN r
  set N' : X.Opens := X.basicOpen ρ with hN'def
  have hN' : IsAffineOpen N' := hN.basicOpen ρ
  have hN'N : N' ≤ N := X.basicOpen_le ρ
  set M : (projectiveLine K).Opens := j ⁻¹ᵁ N' with hMdef
  have hM : M = (projectiveLine K).basicOpen r := by
    rw [hMdef, hN'def, Scheme.preimage_basicOpen]
    exact congrArg _ hρ
  have hzM : z ∈ M := hM ▸ hzr
  have hM1 : M ≤ chartOpen K 1 := hM ▸ hr.trans inf_le_right
  set t' : Γ(X, N') := X.presheaf.map (homOfLE hN'N).op t with ht'
  set ψ' : Γ(X, N') := X.presheaf.map (homOfLE hN'N).op ψ with hψ'
  have hker' : (ι ≫ j).ker.ideal ⟨N', hN'⟩ = Ideal.span {t'} := by
    have h := (ι ≫ j).ker.map_ideal_basicOpen ⟨N, hN⟩ ρ
    rw [hker, Ideal.map_span, Set.image_singleton] at h
    exact h.symm
  -- the coordinate of the second chart is a multiple of the local equation
  set s1 : Γ(projectiveLine K, chartOpen K 1) :=
    (projectiveLine.chartSectionsEquiv K 1).symm Polynomial.X with hs1def
  set s : Γ(projectiveLine K, M) := (projectiveLine K).presheaf.map (homOfLE hM1).op s1 with hsdef
  have hs1 : ι.appLE (chartOpen K 1) ⊤ hle1 s1 = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).1
    rw [map_zero]
    have h0 : (⊤ : (Spec (.of K)).Opens) ≤
        (projectiveLine.polynomialPoint K (RingHom.id K) 1 0) ⁻¹ᵁ chartOpen K 1 :=
      top_le_polynomialPoint_preimage_chartOpen K 1 0
    have h := chartSection_eval K 1 0 s1
    have hc := appLE_congr (projectiveLine.polynomialPoint_zero K) (chartOpen K 1) ⊤ h0 hle1
    rw [hc] at h
    refine h.trans ?_
    rw [hs1def, RingEquiv.apply_symm_apply, Polynomial.eval_X]
  have hpre : (⊤ : (Spec (.of K)).Opens) ≤ ι ⁻¹ᵁ M := by
    intro x _
    show ι x ∈ M
    rw [hpt x]
    exact hzM
  have hinj : ∀ {U : (Spec (.of K)).Opens} (h : ⊤ ≤ U),
      Function.Injective ((Spec (.of K)).presheaf.map (homOfLE h).op) := by
    intro U h
    obtain rfl : U = ⊤ := top_le_iff.mp h
    rw [show (homOfLE h).op = 𝟙 (op (⊤ : (Spec (.of K)).Opens)) from Subsingleton.elim _ _,
      CategoryTheory.Functor.map_id]
    exact fun a b hab => hab
  have hιs : ι.app M s = 0 := by
    apply hinj hpre
    rw [map_zero]
    have h := appLE_restrict_eq ι hM1 hpre hle1 s1
    exact h.trans hs1
  obtain ⟨v, hv⟩ := j.app_surjective N' hN' s
  have hvker : v ∈ (ι ≫ j).ker.ideal ⟨N', hN'⟩ := by
    rw [Scheme.Hom.ker_apply]
    change ι.app M (j.app N' v) = 0
    rw [hv]
    exact hιs
  rw [hker'] at hvker
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hvker
  set T : Γ(projectiveLine K, M) := j.app N' t' with hT
  set W : Γ(projectiveLine K, M) := j.app N' w with hW
  set Ψ : Γ(projectiveLine K, M) := j.app N' ψ' with hΨ
  have hsWT : s = W * T := by
    rw [← hv, ← hw, map_mul]
  -- the function `s * f` is regular on the second chart
  set f0 : Γ(projectiveLine K, chartOpen K 0) := j.appLE D (chartOpen K 0) hD f with hf0
  let V0 : (projectiveLine K).Opens := chartOpen K 0 ⊓ chartOpen K 1
  let Z : (projectiveLine K).Opens := V0 ⊓ M
  have hZM : Z ≤ M := inf_le_right
  have hZ0 : Z ≤ chartOpen K 0 := inf_le_left.trans inf_le_left
  have hZ1 : Z ≤ chartOpen K 1 := inf_le_left.trans inf_le_right
  have hZrel : (projectiveLine K).presheaf.map (homOfLE hZM).op T *
        (projectiveLine K).presheaf.map (homOfLE hZ0).op f0 =
      (projectiveLine K).presheaf.map (homOfLE hZM).op Ψ := by
    have hZD : Z ≤ j ⁻¹ᵁ D := hZ0.trans hD
    have hZN : Z ≤ j ⁻¹ᵁ N := hZM.trans (j.preimage_mono hN'N)
    have hZDN : Z ≤ j ⁻¹ᵁ (D ⊓ N) := le_inf hZD hZN
    have h := congrArg (j.appLE (D ⊓ N) Z hZDN) hrel
    rw [map_mul, appLE_restrict_eq j inf_le_right hZDN hZN,
      appLE_restrict_eq j inf_le_left hZDN hZD,
      appLE_restrict_eq j inf_le_right hZDN hZN] at h
    have e1 : (projectiveLine K).presheaf.map (homOfLE hZM).op T = j.appLE N Z hZN t :=
      appLE_restrict_eq j hN'N hZM hZN t
    have e2 : (projectiveLine K).presheaf.map (homOfLE hZM).op Ψ = j.appLE N Z hZN ψ :=
      appLE_restrict_eq j hN'N hZM hZN ψ
    have e3 : (projectiveLine K).presheaf.map (homOfLE hZ0).op f0 = j.appLE D Z hZD f := by
      rw [hf0, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    rw [e1, e2, e3]
    exact h
  let a0 : Γ(projectiveLine K, V0) :=
    (projectiveLine K).presheaf.map (homOfLE (inf_le_left : V0 ≤ chartOpen K 0)).op f0 *
      (projectiveLine K).presheaf.map (homOfLE (inf_le_right : V0 ≤ chartOpen K 1)).op s1
  let a1 : Γ(projectiveLine K, M) := W * Ψ
  have hcompat : (projectiveLine K).presheaf.map (homOfLE (inf_le_left : V0 ⊓ M ≤ V0)).op a0 =
      (projectiveLine K).presheaf.map (homOfLE (inf_le_right : V0 ⊓ M ≤ M)).op a1 := by
    have hres0 : (projectiveLine K).presheaf.map (homOfLE (inf_le_left : V0 ⊓ M ≤ V0)).op a0 =
        (projectiveLine K).presheaf.map (homOfLE hZ0).op f0 *
          (projectiveLine K).presheaf.map (homOfLE hZM).op s := by
      simp only [a0, hsdef, map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    have hres1 : (projectiveLine K).presheaf.map (homOfLE (inf_le_right : V0 ⊓ M ≤ M)).op a1 =
        (projectiveLine K).presheaf.map (homOfLE hZM).op W *
          (projectiveLine K).presheaf.map (homOfLE hZM).op Ψ := by
      simp only [a1, map_mul]
    rw [hres0, hres1, ← hZrel, hsWT, map_mul]
    ring
  let G := (TopCat.Sheaf.objSupIsoProdEqLocus (projectiveLine K).sheaf V0 M).inv
    ⟨(a0, a1), hcompat⟩
  have hG0 : (projectiveLine K).presheaf.map (homOfLE (le_sup_left : V0 ≤ V0 ⊔ M)).op G = a0 :=
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_fst _ _ _ _
  have hcover : chartOpen K 1 ≤ V0 ⊔ M := by
    intro x hx
    by_cases h0 : x ∈ chartOpen K 0
    · exact Or.inl ⟨h0, hx⟩
    · rw [hcompl x h0]
      exact Or.inr hzM
  let g : Γ(projectiveLine K, chartOpen K 1) :=
    (projectiveLine K).presheaf.map (homOfLE hcover).op G
  have hg : (projectiveLine K).presheaf.map
          (homOfLE (inf_le_right : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 1)).op g =
        (projectiveLine K).presheaf.map
            (homOfLE (inf_le_left : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 0)).op f0 *
          (projectiveLine K).presheaf.map
            (homOfLE (inf_le_right : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 1)).op s1 := by
    refine Eq.trans ?_ hG0
    simp only [g, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  -- hence `f` has degree at most one; it is not constant
  refine eval_injective_of_chart_relation K f0 g hg ?_
  intro hdeg
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  let c' : Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).inv c
  let κ : Γ(projectiveLine K, ⊤) := (projectiveLine K ↘ Spec (.of K)).appTop c'
  have hκ : f0 = (projectiveLine K).presheaf.map (homOfLE (le_top : chartOpen K 0 ≤ ⊤)).op κ := by
    apply (projectiveLine.chartSectionsEquiv K 0).injective
    rw [← hc]
    refine Polynomial.funext fun a => ?_
    rw [Polynomial.eval_C, ← chartSection_eval K 0 a]
    set p := projectiveLine.polynomialPoint K (RingHom.id K) 0 a with hp
    have h0 : (⊤ : (Spec (.of K)).Opens) ≤ p ⁻¹ᵁ chartOpen K 0 :=
      top_le_polynomialPoint_preimage_chartOpen K 0 a
    have htop : (⊤ : (Spec (.of K)).Opens) ≤ p ⁻¹ᵁ (⊤ : (projectiveLine K).Opens) := le_top
    have h1 := appLE_restrict_eq p (le_top : chartOpen K 0 ≤ ⊤) h0 htop κ
    have h2 : p ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ := by
      rw [hp, projectiveLine.polynomialPoint_over, CommRingCat.ofHom_id, Spec.map_id]
    have h3 : p.appLE ⊤ ⊤ htop κ = c' := by
      have h4 : p.appLE ⊤ ⊤ htop = p.appTop := by
        exact Scheme.Hom.appLE_eq_app p
      have h5 : p.appTop κ = (p ≫ (projectiveLine K ↘ Spec (.of K))).appTop c' := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [h4, h5, h2, Scheme.Hom.id_appTop]
      rfl
    have h6 := h1.trans h3
    have h7 : (Scheme.ΓSpecIso (.of K)).hom c' = c :=
      Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of K)) c
    exact h7.symm.trans (congrArg (Scheme.ΓSpecIso (.of K)).hom h6.symm)
  let κM : Γ(projectiveLine K, M) :=
    (projectiveLine K).presheaf.map (homOfLE (le_top : M ≤ ⊤)).op κ
  have hZne : Nonempty Z := by
    obtain ⟨⟨y, hy⟩⟩ : Nonempty (projectiveLine.awayι K 0 ''ᵁ ⊤) := inferInstance
    obtain ⟨x, hxM, hx0⟩ := nonempty_preirreducible_inter M.isOpen (chartOpen K 0).isOpen
      ⟨z, hzM⟩ ⟨y, hy⟩
    exact ⟨⟨x, ⟨hx0, hM1 hxM⟩, hxM⟩⟩
  have hΨ_eq : Ψ = T * κM := by
    apply map_injective_of_isIntegral (projectiveLine K) (homOfLE hZM)
    rw [map_mul, ← hZrel]
    congr 1
    rw [hκ]
    simp only [κM, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  apply hψ
  have hιT : ι.app M T = 0 := by
    have htmem : t' ∈ (ι ≫ j).ker.ideal ⟨N', hN'⟩ := by
      rw [hker']
      exact Ideal.mem_span_singleton_self t'
    rw [Scheme.Hom.ker_apply] at htmem
    exact htmem
  have hιΨ : (ι ≫ j).app N' ψ' = 0 := by
    change ι.app M Ψ = 0
    rw [hΨ_eq, map_mul, hιT, zero_mul]
  have hpreN : (⊤ : (Spec (.of K)).Opens) ≤ (ι ≫ j) ⁻¹ᵁ N' := hpre
  have hnat : (ι ≫ j).app N' ψ' = (Spec (.of K)).presheaf.map
      ((Opens.map (ι ≫ j).base).map (homOfLE hN'N)).op ((ι ≫ j).app N ψ) :=
    ConcreteCategory.congr_hom ((ι ≫ j).naturality (homOfLE hN'N).op) ψ
  have hinj' : Function.Injective ((Spec (.of K)).presheaf.map
      ((Opens.map (ι ≫ j).base).map (homOfLE hN'N)).op) := by
    have htop : (ι ≫ j) ⁻¹ᵁ N' = (ι ≫ j) ⁻¹ᵁ N :=
      (top_le_iff.mp hpreN).trans (top_le_iff.mp (hpreN.trans ((ι ≫ j).preimage_mono hN'N))).symm
    have : IsIso ((Opens.map (ι ≫ j).base).map (homOfLE hN'N)) :=
      ⟨homOfLE htop.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact (ConcreteCategory.bijective_of_isIso _).1
  apply hinj'
  rw [map_zero, ← hnat]
  exact hιΨ

/-- **FACT N.** Let `σ` be the canonical section of the marking line bundle of a marking `P` which
lies on a closed subscheme `Z ≅ ℙ¹` of a pointed prestable family over a field, as the point at
infinity. Let `h` be a section of the line bundle which generates it near `P`. Then on the
complement `D` of the marking one has `h = f σ`, and the function `f` takes distinct values at
distinct points of `Z` away from `P`. -/
theorem exists_ratio_eval_injective (K : Type u) [Field K] [Infinite K] {n : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) n) (i : Fin n)
    (j : projectiveLine K ⟶ P.total) [IsClosedImmersion j]
    (hj : projectiveLine.infinitySection K ≫ j = P.marking i)
    (σ : Γ((markingSectionLineBundle P i).obj, ⊤))
    (hσ : ∀ x : P.total,
      ∃ (U : P.total.affineOpens) (g : Γ(P.total, U))
        (e : Γ((markingSectionLineBundle P i).obj, U)),
        x ∈ (U : P.total.Opens) ∧ IsSMulRegular Γ(P.total, U) g ∧
        (P.marking i).ker.ideal U = Ideal.span {g} ∧
        (markingSectionLineBundle P i).obj.presheaf.map (homOfLE le_top).op σ = g • e ∧
        ∀ (W : P.total.Opens) (h : W ≤ (U : P.total.Opens))
          (s : Γ((markingSectionLineBundle P i).obj, W)),
          ∃! a : Γ(P.total, W),
            s = a • (markingSectionLineBundle P i).obj.presheaf.map (homOfLE h).op e)
    (h : Γ((markingSectionLineBundle P i).obj, ⊤))
    (W : P.total.Opens) (hW : P.marking i (IsLocalRing.closedPoint K) ∈ W)
    (hgen : ∀ (W' : P.total.Opens), W' ≤ W → ∀ s : Γ((markingSectionLineBundle P i).obj, W'),
      ∃ a : Γ(P.total, W'),
        s = a • (markingSectionLineBundle P i).obj.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op h)
    (D : P.total.Opens) (hDmark : ∀ x : P.total, x ∈ D ↔ x ∉ Set.range (P.marking i)) :
    ∃ (f : Γ(P.total, D)) (hD : chartOpen K 0 ≤ j ⁻¹ᵁ D),
      (markingSectionLineBundle P i).obj.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op h =
        f • (markingSectionLineBundle P i).obj.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op σ ∧
      Function.Injective fun a : K =>
        ((projectiveLine.chartSectionsEquiv K 0) (j.appLE D (chartOpen K 0) hD f)).eval a := by
  have hpt : ∀ x : Spec (.of K), x = IsLocalRing.closedPoint K := fun x =>
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  let L : P.total.Modules := (markingSectionLineBundle P i).obj
  -- `f` exists on the complement of the marking
  have hr : ∀ V : P.total.Opens, IsIso ((𝟙 P.total : P.total ⟶ P.total).app V) := fun V => by
    rw [Scheme.Hom.id_app]
    exact inferInstanceAs (IsIso (𝟙 (P.total.presheaf.obj (op V))))
  have hδD : (P.marking i).app D (1 : Γ(P.total, D)) = 0 := by
    have hbot : (P.marking i) ⁻¹ᵁ D = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      exact absurd ⟨x, rfl⟩ ((hDmark _).mp hx)
    have : Subsingleton Γ(Spec (.of K), (P.marking i) ⁻¹ᵁ D) := by
      rw [hbot]
      exact CommRingCat.subsingleton_of_isTerminal ((Spec (.of K)).sheaf.isTerminalOfEmpty)
    exact Subsingleton.elim _ _
  obtain ⟨f, hf, -⟩ := existsUnique_smul_markingSection_of_comp_eq P i (𝟙 _) hr (P.marking i)
    (Category.comp_id _) σ hσ D 1 hδD (L.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op h)
  have hfσ : L.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op h =
      (show Γ(P.total, D) from f) • L.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op σ := by
    have h1 : (𝟙 P.total : P.total ⟶ P.total).app D (1 : Γ(P.total, D)) =
        (1 : Γ(P.total, D)) := map_one _
    have h2 : (𝟙 P.total : P.total ⟶ P.total).app D f = f := by
      rw [Scheme.Hom.id_app]
      rfl
    rw [h1, h2] at hf
    exact (one_smul Γ(P.total, D) _).symm.trans hf
  set f' : Γ(P.total, D) := f with hf'
  -- the affine line of `Z` misses the marking
  have hjinf : j (projectiveLine.infinitySection K (IsLocalRing.closedPoint K)) =
      P.marking i (IsLocalRing.closedPoint K) := by
    rw [← hj]
    rfl
  have hD : chartOpen K 0 ≤ j ⁻¹ᵁ D := by
    intro x hx
    show j x ∈ D
    rw [hDmark]
    rintro ⟨y, hy⟩
    rw [hpt y, ← hjinf] at hy
    have hxz := j.isClosedEmbedding.injective hy
    have hchart : chartOpen K 0 = (projectiveLine.polynomialChartι K 0).opensRange := by
      rw [chartOpen, Scheme.Hom.image_top_eq_opensRange,
        projectiveLine.opensRange_polynomialChartι, ← projectiveLine.image_awayι_top,
        ← Scheme.Hom.image_top_eq_opensRange]
    rw [← hxz, hchart] at hx
    exact projectiveLine.infinitySection_notMem_range_polynomialChartι K _ hx
  refine ⟨f', hD, hfσ, ?_⟩
  -- the local equation at the marking
  set x := P.marking i (IsLocalRing.closedPoint K) with hx
  obtain ⟨U, g, e, hxU, -, hIg, hσg, hframe⟩ := hσ x
  obtain ⟨k, hk, hxk⟩ := U.2.exists_basicOpen_le (V := (U : P.total.Opens) ⊓ W)
    ⟨x, hxU, hW⟩ hxU
  set N : P.total.Opens := P.total.basicOpen k with hNdef
  have hN : IsAffineOpen N := U.2.basicOpen k
  have hNU : N ≤ (U : P.total.Opens) := hk.trans inf_le_left
  have hNW : N ≤ W := hk.trans inf_le_right
  set gN : Γ(P.total, N) := P.total.presheaf.map (homOfLE hNU).op g with hgN
  set eN : Γ(L, N) := L.presheaf.map (homOfLE hNU).op e with heN
  obtain ⟨b, hb, -⟩ := hframe N hNU (L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op h)
  have hbunit : IsUnit b := by
    obtain ⟨a, ha⟩ := hgen N hNW eN
    obtain ⟨d, -, huniq⟩ := hframe N hNU eN
    have e1 : (1 : Γ(P.total, N)) = d := huniq _ (by exact (one_smul _ _).symm)
    have e2 : a * b = d := huniq _ (by
      show eN = (a * b) • eN
      rw [mul_smul, ← hb]
      exact ha)
    exact IsUnit.of_mul_eq_one_right a (e2.trans e1.symm)
  have hrel : P.total.presheaf.map (homOfLE (inf_le_right : D ⊓ N ≤ N)).op gN *
        P.total.presheaf.map (homOfLE (inf_le_left : D ⊓ N ≤ D)).op f' =
      P.total.presheaf.map (homOfLE (inf_le_right : D ⊓ N ≤ N)).op b := by
    set Y : P.total.Opens := D ⊓ N with hY
    have hYU : Y ≤ (U : P.total.Opens) := inf_le_right.trans hNU
    set eY : Γ(L, Y) := L.presheaf.map (homOfLE hYU).op e with heY
    set gY : Γ(P.total, Y) := P.total.presheaf.map (homOfLE (inf_le_right : Y ≤ N)).op gN
    set bY : Γ(P.total, Y) := P.total.presheaf.map (homOfLE (inf_le_right : Y ≤ N)).op b
    set fY : Γ(P.total, Y) := P.total.presheaf.map (homOfLE (inf_le_left : Y ≤ D)).op f'
    have heNY : L.presheaf.map (homOfLE (inf_le_right : Y ≤ N)).op eN = eY := by
      rw [heN, heY, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have hhY : L.presheaf.map (homOfLE (le_top : Y ≤ ⊤)).op h = bY • eY := by
      have h1 := congrArg (L.presheaf.map (homOfLE (inf_le_right : Y ≤ N)).op) hb
      rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        heNY] at h1
      exact h1
    have hσY : L.presheaf.map (homOfLE (le_top : Y ≤ ⊤)).op σ = gY • eY := by
      have h1 := congrArg (L.presheaf.map (homOfLE hYU).op) hσg
      rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
      have h2 : P.total.presheaf.map (homOfLE hYU).op g = gY := by
        simp only [gY, hgN, ← CommRingCat.comp_apply, ← Functor.map_comp]
        rfl
      rw [h2] at h1
      exact h1
    have hhfY : L.presheaf.map (homOfLE (le_top : Y ≤ ⊤)).op h =
        fY • L.presheaf.map (homOfLE (le_top : Y ≤ ⊤)).op σ := by
      have h1 := congrArg (L.presheaf.map (homOfLE (inf_le_left : Y ≤ D)).op) hfσ
      rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
      exact h1
    obtain ⟨d, -, huniq⟩ := hframe Y hYU (L.presheaf.map (homOfLE (le_top : Y ≤ ⊤)).op h)
    have e1 : bY = d := huniq _ hhY
    have e2 : gY * fY = d := huniq _ (by
      show L.presheaf.map (homOfLE (le_top : Y ≤ ⊤)).op h = (gY * fY) • eY
      rw [mul_comm, mul_smul, ← hσY]
      exact hhfY)
    exact e2.trans e1.symm
  have hker : (projectiveLine.infinitySection K ≫ j).ker.ideal ⟨N, hN⟩ = Ideal.span {gN} := by
    rw [hj]
    have h1 := (P.marking i).ker.map_ideal_basicOpen U k
    rw [hIg, Ideal.map_span, Set.image_singleton] at h1
    exact h1.symm
  have hinf : j (projectiveLine.infinitySection K (IsLocalRing.closedPoint K)) ∈ N := by
    rw [hjinf]
    exact hxk
  have hψ : (projectiveLine.infinitySection K ≫ j).app N b ≠ 0 := by
    have : Nonempty ((projectiveLine.infinitySection K ≫ j) ⁻¹ᵁ N) :=
      ⟨⟨IsLocalRing.closedPoint K, hinf⟩⟩
    exact (hbunit.map ((projectiveLine.infinitySection K ≫ j).app N).hom).ne_zero
  exact eval_injective_of_closedImmersion_simple_pole K j D N hN hD hinf gN b f' hker hψ hrel

end HodgeAtoms

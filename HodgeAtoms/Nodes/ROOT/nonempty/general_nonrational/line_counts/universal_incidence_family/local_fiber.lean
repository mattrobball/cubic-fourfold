module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_exists_frame.incidence_zero_ideal_of_test_points
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- A ring homomorphism between two rings with the same `Spec` is the same map. -/
theorem ringHom_eq_of_specMap_eq {R S : Type} [CommRing R] [CommRing S]
    {f g : R →+* S}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g := by
  have h' := Spec.map_injective (R := CommRingCat.of R) (S := CommRingCat.of S) h
  exact congrArg CommRingCat.Hom.hom h'

/-- In a local ring, a family generating the unit ideal contains a unit. -/
theorem exists_isUnit_of_span_range_eq_top_local {A : Type} [CommRing A] [IsLocalRing A]
    {ι : Type} (u : ι → A) (hu : Ideal.span (Set.range u) = ⊤) : ∃ i, IsUnit (u i) := by
  by_contra h
  have h' : ∀ i, ¬ IsUnit (u i) := fun i hi => h ⟨i, hi⟩
  have hle : Ideal.span (Set.range u) ≤ IsLocalRing.maximalIdeal A := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal (R := A) (u i)).mpr (by simpa [mem_nonunits_iff] using h' i)
  have htop : IsLocalRing.maximalIdeal A = ⊤ := top_unique (hu ▸ hle)
  have hne : IsLocalRing.maximalIdeal A ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  exact hne htop

/-- The base map of `p ≫ univSectionAt x` is evaluation at `x` followed by `ℂ → A`. -/
theorem sectionAt_base_map_local
    (a b : ℕ) (x : ParamIdx a b → ℂ)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (w : ((projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom)) :
    let p : Spec (CommRingCat.of A) ⟶ projPair a b :=
      pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
    (p ≫ univSectionAt a b x) ≫ univAmbientToBase a b =
      Spec.map (CommRingCat.ofHom ((algebraMap ℂ A).comp (MvPolynomial.eval x))) := by
  intro p
  have hpbase : p ≫ projPairToBase a b =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    unfold projPairToBase
    rw [← Category.assoc, show p ≫ pullback.fst (standardProjectiveO1 a).1.hom
        (standardProjectiveO1 b).1.hom =
        projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv from
      pullback.lift_fst _ _ _]
    rw [Category.assoc, standardProjectiveComparison_inv_toBase,
      projectiveCoordinatePoint_toBase]
  calc
    (p ≫ univSectionAt a b x) ≫ univAmbientToBase a b
        = p ≫ (univSectionAt a b x ≫ univAmbientToBase a b) := by rw [Category.assoc]
    _ = p ≫ (projPairToBase a b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) := by
          rw [sectionAt_snd]
    _ = (p ≫ projPairToBase a b) ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) :=
        (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) := by rw [hpbase]
    _ = Spec.map (CommRingCat.ofHom ((algebraMap ℂ A).comp (MvPolynomial.eval x))) := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]


/-- If a ring map from the `s`-th chart ring reproduces the projective point of `u` after
composition with the comparison, then it sends the normalized coordinates to `u` rescaled
by the inverse of the `s`-th coordinate. -/
theorem chartProjO1_ringMap_coord
    (a : ℕ) {A : Type} [CommRing A] [Algebra ℂ A]
    (s : Fin (a + 1)) (u : Fin (a + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hs : IsUnit (u s))
    (α : chartRing a s →+* A)
    (hα : ∀ c : ℂ, α (algebraMap ℂ (chartRing a s) c) = algebraMap ℂ A c)
    (hαproj : Spec.map (CommRingCat.ofHom α) ≫ chartProjO1 a s =
      projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) :
    ∀ i, α (chartCoord a s i) = ((IsUnit.unit hs)⁻¹ : Aˣ).val * u i := by
  let αA : chartRing a s →ₐ[ℂ] A := { toRingHom := α, commutes' := hα }
  have hαspan : Ideal.span (Set.range fun i => αA (chartCoord a s i)) = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, ?_⟩) isUnit_one
    simp [chartCoord_self]
  have hαcoord : Spec.map (CommRingCat.ofHom α) ≫
      projectiveCoordinatePoint (R := ℂ) (chartCoord a s) (chartCoord_span a s) =
      projectiveCoordinatePoint (R := ℂ) u hu := by
    calc
      Spec.map (CommRingCat.ofHom α) ≫
          projectiveCoordinatePoint (R := ℂ) (chartCoord a s) (chartCoord_span a s)
          = Spec.map (CommRingCat.ofHom α) ≫
              (chartProjO1 a s ≫ (standardProjectiveComparison a).hom) := by
                rw [chartProjO1_comp_comparison]
      _ = (Spec.map (CommRingCat.ofHom α) ≫ chartProjO1 a s) ≫
            (standardProjectiveComparison a).hom := (Category.assoc _ _ _).symm
      _ = (projectiveCoordinatePoint (R := ℂ) u hu ≫
            (standardProjectiveComparison a).inv) ≫
            (standardProjectiveComparison a).hom := by rw [hαproj]
      _ = projectiveCoordinatePoint (R := ℂ) u hu := by
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcoord : projectiveCoordinatePoint (R := ℂ)
        (fun i => αA (chartCoord a s i)) hαspan =
      projectiveCoordinatePoint (R := ℂ) u hu := by
    rw [← hαcoord]
    exact (projectiveCoordinatePoint_map (R := ℂ) αA (chartCoord a s)
      (chartCoord_span a s) hαspan).symm
  obtain ⟨cu, hcu⟩ := projective_coordinate_proportional (R := ℂ) u
    (fun i => αA (chartCoord a s i)) hu hαspan hcoord.symm
  let wu : Aˣ := IsUnit.unit hs
  have hwu : (wu : A) = u s := IsUnit.unit_spec hs
  have hcu_s : (cu : A) * (wu : A) = 1 := by
    rw [hwu, ← hcu s]
    simp [chartCoord_self]
  have hcu_wu : cu * wu = 1 := Units.ext hcu_s
  have hcu_eq : cu = wu⁻¹ := (inv_eq_of_mul_eq_one_left hcu_wu).symm
  intro i
  have hi := hcu i
  change α (chartCoord a s i) = (cu : A) * u i at hi
  rw [hi]
  change (cu : A) * u i = ((wu⁻¹ : Aˣ) : A) * u i
  rw [hcu_eq]


/-- A lift to the `(s,t)` chart of `W` sends the universal matrix entries and normalized
projective coordinates to their values at the local test point. -/
theorem chartW_lift_coordValues_local
    (a b : ℕ) (x : ParamIdx a b → ℂ)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (w : ((projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom))
    (s : Fin (a + 1)) (t : Fin (b + 1))
    (hs : IsUnit (u s)) (ht : IsUnit (v t))
    (h : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (chartParamRing a b s t)))
    (σ : chartParamRing a b s t →+* A)
    (hσ : h = Spec.map (CommRingCat.ofHom σ))
    (hh : h ≫ univChartW a b s t =
      (pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
          univSectionAt a b x) :
    let wu : Aˣ := IsUnit.unit hs
    let wv : Aˣ := IsUnit.unit ht
    (∀ c : ℂ, σ (algebraMap ℂ (chartParamRing a b s t) c) = algebraMap ℂ A c) ∧
    (∀ ι : ParamIdx a b, σ (chartX a b s t ι) = algebraMap ℂ A (x ι)) ∧
    (∀ i : Fin (a + 1), σ (chartU a b s t i) = ((wu⁻¹ : Aˣ) : A) * u i) ∧
    (∀ j : Fin (b + 1), σ (chartV a b s t j) = ((wv⁻¹ : Aˣ) : A) * v j) := by
  intro wu wv
  let p : Spec (CommRingCat.of A) ⟶ projPair a b :=
    pullback.lift
      (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
      (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
  let q : Spec (CommRingCat.of A) ⟶ univAmbient a b := p ≫ univSectionAt a b x
  have hh' : h ≫ univChartW a b s t = q := hh
  have hq_proj : q ≫ univAmbientToProjPair a b = p := by
    dsimp [q]
    rw [Category.assoc, sectionAt_fst, Category.comp_id]
  have hp_base : p ≫ projPairToBase a b =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    unfold projPairToBase
    rw [← Category.assoc, show p ≫ pullback.fst (standardProjectiveO1 a).1.hom
        (standardProjectiveO1 b).1.hom =
        projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv from
      pullback.lift_fst _ _ _]
    rw [Category.assoc, standardProjectiveComparison_inv_toBase,
      projectiveCoordinatePoint_toBase]
  -- algebra structure compatibility
  have hσ_alg_spec : Spec.map (CommRingCat.ofHom σ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartParamRing a b s t))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    calc
      Spec.map (CommRingCat.ofHom σ) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartParamRing a b s t)))
          = h ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartParamRing a b s t))) := by
              rw [hσ]
      _ = h ≫ (univChartW a b s t ≫ univAmbientToBase a b ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b)))) := by
              rw [chartW_toSpec]
      _ = (h ≫ univChartW a b s t) ≫ univAmbientToBase a b ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) := by
              simp only [Category.assoc]
      _ = q ≫ univAmbientToBase a b ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) := by rw [hh']
      _ = (q ≫ univAmbientToBase a b) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) :=
          (Category.assoc _ _ _).symm
      _ = Spec.map (CommRingCat.ofHom ((algebraMap ℂ A).comp (MvPolynomial.eval x))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) := by
              rw [sectionAt_base_map_local a b x u v hu hv w]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
            rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
            congr 1
            ext c
            simp [MvPolynomial.algebraMap_eq]
  have hσ_alg : σ.comp (algebraMap ℂ (chartParamRing a b s t)) =
      algebraMap ℂ A := by
    apply ringHom_eq_of_specMap_eq
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    exact hσ_alg_spec
  have hσalg : ∀ c : ℂ,
      σ (algebraMap ℂ (chartParamRing a b s t) c) = algebraMap ℂ A c :=
    fun c => RingHom.congr_fun hσ_alg c
  -- matrix entries
  have hbase_eq : Spec.map (CommRingCat.ofHom
        (σ.comp (chartParamInclRight a b s t))) =
      Spec.map (CommRingCat.ofHom ((algebraMap ℂ A).comp (MvPolynomial.eval x))) := by
    calc
      Spec.map (CommRingCat.ofHom (σ.comp (chartParamInclRight a b s t)))
          = Spec.map (CommRingCat.ofHom σ) ≫
              Spec.map (CommRingCat.ofHom (chartParamInclRight a b s t)) := by
                rw [CommRingCat.ofHom_comp, Spec.map_comp]
      _ = h ≫ Spec.map (CommRingCat.ofHom (chartParamInclRight a b s t)) := by rw [hσ]
      _ = h ≫ (univChartW a b s t ≫ univAmbientToBase a b) := by rw [chartW_toBase]
      _ = (h ≫ univChartW a b s t) ≫ univAmbientToBase a b := (Category.assoc _ _ _).symm
      _ = q ≫ univAmbientToBase a b := by rw [hh']
      _ = Spec.map (CommRingCat.ofHom ((algebraMap ℂ A).comp (MvPolynomial.eval x))) :=
            sectionAt_base_map_local a b x u v hu hv w
  have hXring : σ.comp (chartParamInclRight a b s t) =
      (algebraMap ℂ A).comp (MvPolynomial.eval x) :=
    ringHom_eq_of_specMap_eq hbase_eq
  have hXval : ∀ ι : ParamIdx a b, σ (chartX a b s t ι) = algebraMap ℂ A (x ι) := by
    intro ι
    change σ (chartParamInclRight a b s t (MvPolynomial.X ι)) = _
    rw [← RingHom.comp_apply, hXring]
    simp
  -- pairChart component
  have hPair : Spec.map (CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t))) ≫
      pairChart a b s t = p := by
    calc
      Spec.map (CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t))) ≫
          pairChart a b s t
          = (Spec.map (CommRingCat.ofHom σ) ≫
              Spec.map (CommRingCat.ofHom (chartParamInclLeft a b s t))) ≫
              pairChart a b s t := by
                rw [CommRingCat.ofHom_comp, Spec.map_comp]
      _ = h ≫ (Spec.map (CommRingCat.ofHom (chartParamInclLeft a b s t)) ≫
              pairChart a b s t) := by
                rw [hσ, Category.assoc]
      _ = h ≫ (univChartW a b s t ≫ univAmbientToProjPair a b) := by rw [chartW_toProjPair]
      _ = (h ≫ univChartW a b s t) ≫ univAmbientToProjPair a b :=
            (Category.assoc _ _ _).symm
      _ = q ≫ univAmbientToProjPair a b := by rw [hh']
      _ = p := hq_proj
  let α : chartRing a s →+* A :=
    (σ.comp (chartParamInclLeft a b s t)).comp (pairChartInclLeft a b s t)
  let β : chartRing b t →+* A :=
    (σ.comp (chartParamInclLeft a b s t)).comp (pairChartInclRight a b s t)
  have hαalg : ∀ c : ℂ, α (algebraMap ℂ (chartRing a s) c) = algebraMap ℂ A c := by
    intro c
    calc
      α (algebraMap ℂ (chartRing a s) c)
          = σ (chartParamInclLeft a b s t
                (pairChartInclLeft a b s t (algebraMap ℂ (chartRing a s) c))) := rfl
      _ = σ (chartParamInclLeft a b s t
              (algebraMap ℂ (pairChartRing a b s t) c)) := by
            rw [pairChartInclLeft_algebraMap]
      _ = σ (algebraMap ℂ (chartParamRing a b s t) c) := by
            rw [chartParamInclLeft_algebraMap]
      _ = algebraMap ℂ A c := hσalg c
  have hβalg : ∀ c : ℂ, β (algebraMap ℂ (chartRing b t) c) = algebraMap ℂ A c := by
    intro c
    calc
      β (algebraMap ℂ (chartRing b t) c)
          = σ (chartParamInclLeft a b s t
                (pairChartInclRight a b s t (algebraMap ℂ (chartRing b t) c))) := rfl
      _ = σ (chartParamInclLeft a b s t
              (algebraMap ℂ (pairChartRing a b s t) c)) := by
            rw [pairChartInclRight_algebraMap]
      _ = σ (algebraMap ℂ (chartParamRing a b s t) c) := by
            rw [chartParamInclLeft_algebraMap]
      _ = algebraMap ℂ A c := hσalg c
  have hαproj : Spec.map (CommRingCat.ofHom α) ≫ chartProjO1 a s =
      projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv := by
    calc
      Spec.map (CommRingCat.ofHom α) ≫ chartProjO1 a s
          = Spec.map (CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t))) ≫
              (Spec.map (CommRingCat.ofHom (pairChartInclLeft a b s t)) ≫
                chartProjO1 a s) := by
                have hαhom : CommRingCat.ofHom α =
                    CommRingCat.ofHom (pairChartInclLeft a b s t) ≫
                      CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t)) := by
                  rw [← CommRingCat.ofHom_comp]
                rw [hαhom, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t))) ≫
              (pairChart a b s t ≫ pullback.fst (standardProjectiveO1 a).1.hom
                (standardProjectiveO1 b).1.hom) := by
                rw [← pairChart_fst a b s t]
      _ = (Spec.map (CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t))) ≫
              pairChart a b s t) ≫ pullback.fst (standardProjectiveO1 a).1.hom
                (standardProjectiveO1 b).1.hom :=
            (Category.assoc _ _ _).symm
      _ = p ≫ pullback.fst (standardProjectiveO1 a).1.hom
              (standardProjectiveO1 b).1.hom := by rw [hPair]
      _ = projectiveCoordinatePoint (R := ℂ) u hu ≫
            (standardProjectiveComparison a).inv := pullback.lift_fst _ _ _
  have hβproj : Spec.map (CommRingCat.ofHom β) ≫ chartProjO1 b t =
      projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv := by
    calc
      Spec.map (CommRingCat.ofHom β) ≫ chartProjO1 b t
          = Spec.map (CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t))) ≫
              (Spec.map (CommRingCat.ofHom (pairChartInclRight a b s t)) ≫
                chartProjO1 b t) := by
                have hβhom : CommRingCat.ofHom β =
                    CommRingCat.ofHom (pairChartInclRight a b s t) ≫
                      CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t)) := by
                  rw [← CommRingCat.ofHom_comp]
                rw [hβhom, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t))) ≫
              (pairChart a b s t ≫ pullback.snd (standardProjectiveO1 a).1.hom
                (standardProjectiveO1 b).1.hom) := by
                rw [← pairChart_snd a b s t]
      _ = (Spec.map (CommRingCat.ofHom (σ.comp (chartParamInclLeft a b s t))) ≫
              pairChart a b s t) ≫ pullback.snd (standardProjectiveO1 a).1.hom
                (standardProjectiveO1 b).1.hom :=
            (Category.assoc _ _ _).symm
      _ = p ≫ pullback.snd (standardProjectiveO1 a).1.hom
              (standardProjectiveO1 b).1.hom := by rw [hPair]
      _ = projectiveCoordinatePoint (R := ℂ) v hv ≫
            (standardProjectiveComparison b).inv := pullback.lift_snd _ _ _
  have hαcoordval := chartProjO1_ringMap_coord a s u hu hs α hαalg hαproj
  have hβcoordval := chartProjO1_ringMap_coord b t v hv ht β hβalg hβproj
  have hUval : ∀ i : Fin (a + 1), σ (chartU a b s t i) = ((wu⁻¹ : Aˣ) : A) * u i := by
    intro i
    by_cases hi : i = s
    · subst i
      rw [chartU_self]
      have hwu : (wu : A) = u s := IsUnit.unit_spec hs
      rw [← hwu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      simp
    · rw [chartU_of_ne a b s t i hi]
      change α (MvPolynomial.X ⟨i, hi⟩) = _
      have hcoord : chartCoord a s i = MvPolynomial.X ⟨i, hi⟩ := by
        simp [chartCoord, hi]
      rw [← hcoord]
      exact hαcoordval i
  have hVval : ∀ j : Fin (b + 1), σ (chartV a b s t j) = ((wv⁻¹ : Aˣ) : A) * v j := by
    intro j
    by_cases hj : j = t
    · subst j
      rw [chartV_self]
      have hwv : (wv : A) = v t := IsUnit.unit_spec ht
      rw [← hwv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      simp
    · rw [chartV_of_ne a b s t j hj]
      change β (MvPolynomial.X ⟨j, hj⟩) = _
      have hcoord : chartCoord b t j = MvPolynomial.X ⟨j, hj⟩ := by
        simp [chartCoord, hj]
      rw [← hcoord]
      exact hβcoordval j
  exact ⟨hσalg, hXval, hUval, hVval⟩


/-- The universal coefficient pulled back along a lift to the `(s,t)` chart is the binary-form
coefficient at the normalized local coordinates. -/
theorem chartW_lift_coeff_local
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ) (x : ParamIdx a b → ℂ)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (w : ((projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom))
    (s : Fin (a + 1)) (t : Fin (b + 1))
    (hs : IsUnit (u s)) (ht : IsUnit (v t))
    (h : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (chartParamRing a b s t)))
    (σ : chartParamRing a b s t →+* A)
    (hσ : h = Spec.map (CommRingCat.ofHom σ))
    (hh : h ≫ univChartW a b s t =
      (pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
          univSectionAt a b x)
    (k : Fin 4) :
    σ (chartCoeff a b F s t k) =
      binCoeff a b F A (fun ι => algebraMap ℂ A (x ι))
        (fun i => ((IsUnit.unit hs)⁻¹ : Aˣ).val * u i)
        (fun j => ((IsUnit.unit ht)⁻¹ : Aˣ).val * v j) k := by
  obtain ⟨hσalg, hXval, hUval, hVval⟩ :=
    chartW_lift_coordValues_local a b x u v hu hv w s t hs ht h σ hσ hh
  rw [chartCoeff_eq]
  rw [binCoeff_naturality a b F σ hσalg (chartX a b s t) (chartU a b s t) (chartV a b s t) k]
  simp only [hXval, hUval, hVval]

/-- Vanishing of the pulled-back universal coefficient is equivalent to vanishing of the
binary-form coefficient at the unnormalized test coordinates. -/
theorem chartW_lift_coeff_zero_iff_local
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (x : ParamIdx a b → ℂ)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (w : ((projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom))
    (s : Fin (a + 1)) (t : Fin (b + 1))
    (hs : IsUnit (u s)) (ht : IsUnit (v t))
    (h : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (chartParamRing a b s t)))
    (σ : chartParamRing a b s t →+* A)
    (hσ : h = Spec.map (CommRingCat.ofHom σ))
    (hh : h ≫ univChartW a b s t =
      (pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
          univSectionAt a b x)
    (k : Fin 4) :
    σ (chartCoeff a b F s t k) = 0 ↔
      binCoeff a b F A (fun ι => algebraMap ℂ A (x ι)) u v k = 0 := by
  let cu : Aˣ := (IsUnit.unit hs)⁻¹
  let cv : Aˣ := (IsUnit.unit ht)⁻¹
  have hF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
  have heq := chartW_lift_coeff_local a b F x u v hu hv w s t hs ht h σ hσ hh k
  have hscale : binCoeff a b F A (fun ι => algebraMap ℂ A (x ι))
        (fun i => (cu : A) * u i) (fun j => (cv : A) * v j) k =
      (((cu ^ 3 * (cv * cu⁻¹) ^ (k : ℕ) : Aˣ) : A)) *
        binCoeff a b F A (fun ι => algebraMap ℂ A (x ι)) u v k := by
    have hfun : (fun j => ((cv * cu⁻¹ : Aˣ) : A) * ((cu : A) * v j)) =
        fun j => (cv : A) * v j := by
      funext j
      rw [← mul_assoc]
      congr 1
      change (((cv * cu⁻¹) * cu : Aˣ) : A) = (cv : A)
      rw [mul_assoc, inv_mul_cancel, mul_one]
    have hvstep := binCoeff_smul_v a b F A (fun ι => algebraMap ℂ A (x ι))
      (fun i => (cu : A) * u i) (fun j => (cu : A) * v j)
      ((cv * cu⁻¹ : Aˣ) : A) (k : ℕ)
    rw [hfun] at hvstep
    rw [hvstep, binCoeff_smul_both a b F hF A (fun ι => algebraMap ℂ A (x ι)) u v (cu : A) (k : ℕ)]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  change σ (chartCoeff a b F s t k) = 0 ↔
    binCoeff a b F A (fun ι => algebraMap ℂ A (x ι)) u v k = 0
  rw [heq, hscale]
  exact Units.mul_right_eq_zero (cu ^ 3 * (cv * cu⁻¹) ^ (k : ℕ))


/-- Lifting a local test point to the `(s,t)` chart of `W`. -/
theorem exists_chartW_lift_local
    (a b : ℕ) (x : ParamIdx a b → ℂ)
    {A : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (w : ((projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom))
    (s : Fin (a + 1)) (t : Fin (b + 1))
    (hs : IsUnit (u s)) (ht : IsUnit (v t)) :
    ∃ h : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (chartParamRing a b s t)),
      h ≫ univChartW a b s t =
        (pullback.lift
          (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
          (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
            univSectionAt a b x := by
  let p : Spec (CommRingCat.of A) ⟶ projPair a b :=
    pullback.lift
      (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
      (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
  let q : Spec (CommRingCat.of A) ⟶ univAmbient a b := p ≫ univSectionAt a b x
  have hq_proj : q ≫ univAmbientToProjPair a b = p := by
    dsimp [q]
    rw [Category.assoc, sectionAt_fst, Category.comp_id]
  have hp_first : p ≫ pullback.fst (standardProjectiveO1 a).1.hom
      (standardProjectiveO1 b).1.hom =
      projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv :=
    pullback.lift_fst _ _ _
  have hp_second : p ≫ pullback.snd (standardProjectiveO1 a).1.hom
      (standardProjectiveO1 b).1.hom =
      projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv :=
    pullback.lift_snd _ _ _
  have hmemA : ∀ z : Spec (CommRingCat.of A),
      (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) z ∈
        (chartProjO1 a s).opensRange := by
    intro z
    have htop : ((projectiveCoordinatePoint (R := ℂ) u hu ≫
        (standardProjectiveComparison a).inv) ⁻¹ᵁ (chartProjO1 a s).opensRange) = ⊤ := by
      rw [projectiveCoordinatePoint_preimage_standardChart]
      apply Scheme.basicOpen_of_isUnit
      exact hs.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.toMonoidHom
    exact (show z ∈ ((projectiveCoordinatePoint (R := ℂ) u hu ≫
        (standardProjectiveComparison a).inv) ⁻¹ᵁ (chartProjO1 a s).opensRange) from by
      rw [htop]; trivial)
  have hmemB : ∀ z : Spec (CommRingCat.of A),
      (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) z ∈
        (chartProjO1 b t).opensRange := by
    intro z
    have htop : ((projectiveCoordinatePoint (R := ℂ) v hv ≫
        (standardProjectiveComparison b).inv) ⁻¹ᵁ (chartProjO1 b t).opensRange) = ⊤ := by
      rw [projectiveCoordinatePoint_preimage_standardChart]
      apply Scheme.basicOpen_of_isUnit
      exact ht.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.toMonoidHom
    exact (show z ∈ ((projectiveCoordinatePoint (R := ℂ) v hv ≫
        (standardProjectiveComparison b).inv) ⁻¹ᵁ (chartProjO1 b t).opensRange) from by
      rw [htop]; trivial)
  have hrange : Set.range q ⊆ Set.range (univChartW a b s t) := by
    rintro _ ⟨z, rfl⟩
    rw [chartW_range]
    have hpz : univAmbientToProjPair a b (q z) = p z := by
      have := congrArg (fun f => f z) hq_proj
      simpa only [Scheme.Hom.comp_apply] using this
    change univAmbientToProjPair a b (q z) ∈ Set.range (pairChart a b s t)
    rw [hpz, pairChart_range]
    constructor
    · change pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
          (p z) ∈ Set.range (chartProjO1 a s)
      have h := congrArg (fun f => f z) hp_first
      have h' : pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
          (p z) =
          (projectiveCoordinatePoint (R := ℂ) u hu ≫
            (standardProjectiveComparison a).inv) z := by
        simpa only [Scheme.Hom.comp_apply] using h
      rw [h']
      exact Scheme.Hom.mem_opensRange.mp (hmemA z)
    · change pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
          (p z) ∈ Set.range (chartProjO1 b t)
      have h := congrArg (fun f => f z) hp_second
      have h' : pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
          (p z) =
          (projectiveCoordinatePoint (R := ℂ) v hv ≫
            (standardProjectiveComparison b).inv) z := by
        simpa only [Scheme.Hom.comp_apply] using h
      rw [h']
      exact Scheme.Hom.mem_opensRange.mp (hmemB z)
  exact ⟨IsOpenImmersion.lift (univChartW a b s t) q hrange,
    IsOpenImmersion.lift_fac (univChartW a b s t) q hrange⟩

/-- Over a local ring, the pullback of the universal incidence ideal along a test section
vanishes exactly when all four specialized binary-form coefficients vanish. -/
theorem universalIncidenceIdeal_comap_sectionAt_local
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (x : ParamIdx a b → ℂ)
    {A : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (w : ((projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom)) :
    (universalIncidenceIdeal a b F hhom).comap
      ((pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
          univSectionAt a b x) = ⊥ ↔
      ∀ k : Fin 4, binCoeff a b F A (fun ι => algebraMap ℂ A (x ι)) u v k = 0 := by
  let p : Spec (CommRingCat.of A) ⟶ projPair a b :=
    pullback.lift
      (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
      (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
  let q : Spec (CommRingCat.of A) ⟶ univAmbient a b := p ≫ univSectionAt a b x
  obtain ⟨s, hs⟩ := exists_isUnit_of_span_range_eq_top_local u hu
  obtain ⟨t, ht⟩ := exists_isUnit_of_span_range_eq_top_local v hv
  obtain ⟨h, hh⟩ := exists_chartW_lift_local a b x u v hu hv w s t hs ht
  have hh' : h ≫ univChartW a b s t = q := hh
  obtain ⟨σCat, hσCat⟩ := Spec.map_surjective
    (R := CommRingCat.of (chartParamRing a b s t)) (S := CommRingCat.of A) h
  let σ : chartParamRing a b s t →+* A := σCat.hom
  have hσ : h = Spec.map (CommRingCat.ofHom σ) := by
    change h = Spec.map (CommRingCat.ofHom σCat.hom)
    simpa using hσCat.symm
  have hcomap : (universalIncidenceIdeal a b F hhom).comap q =
      (chartIdealSheaf a b F s t).comap (Spec.map (CommRingCat.ofHom σ)) := by
    calc
      (universalIncidenceIdeal a b F hhom).comap q
          = (universalIncidenceIdeal a b F hhom).comap (h ≫ univChartW a b s t) := by rw [hh']
      _ = ((universalIncidenceIdeal a b F hhom).comap (univChartW a b s t)).comap h :=
            Scheme.IdealSheafData.comap_comp _ h (univChartW a b s t)
      _ = (chartIdealSheaf a b F s t).comap h := by
            rw [universalIncidenceIdeal_comap_chartW]
      _ = (chartIdealSheaf a b F s t).comap (Spec.map (CommRingCat.ofHom σ)) := by rw [hσ]
  have hchart : (chartIdealSheaf a b F s t).comap (Spec.map (CommRingCat.ofHom σ)) = ⊥ ↔
      ∀ k : Fin 4, σ (chartCoeff a b F s t k) = 0 := by
    unfold chartIdealSheaf
    rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv
      (CommRingCat.ofHom σ) (chartIdeal a b F s t)]
    rw [Scheme.IdealSheafData.ofIdealTop_eq_bot_iff]
    have hbij : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by
      have hI : IsIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv := inferInstance
      have hbij' := (CategoryTheory.ConcreteCategory.isIso_iff_bijective
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv).mp hI
      simpa using hbij'
    rw [Ideal.map_eq_bot_iff_of_injective hbij.1]
    rw [chartIdeal_eq, Ideal.map_span, Ideal.span_eq_bot]
    simp [Set.range]
  rw [hcomap, hchart]
  constructor
  · intro hk k
    exact (chartW_lift_coeff_zero_iff_local a b F hhom x u v hu hv w s t hs ht
      h σ hσ hh' k).mp (hk k)
  · intro hk k
    exact (chartW_lift_coeff_zero_iff_local a b F hhom x u v hu hv w s t hs ht
      h σ hσ hh' k).mpr (hk k)



/-- A ring map sends a family generating the unit ideal to a family generating the unit ideal. -/
theorem span_range_comp_eq_top
    {A B : Type} [CommRing A] [CommRing B] {ι : Type}
    (f : A →+* B) (u : ι → A) (hu : Ideal.span (Set.range u) = ⊤) :
    Ideal.span (Set.range fun i => f (u i)) = ⊤ := by
  have hmap := congrArg (Ideal.map f) hu
  rw [Ideal.map_top, Ideal.map_span] at hmap
  have hset : f '' Set.range u = Set.range (fun i => f (u i)) := by
    ext y
    simp
  rwa [hset] at hmap

/-- Compatibility of the two structure maps to `Spec ℂ` is preserved by a `ℂ`-algebra map. -/
theorem compatibility_map
    (a b : ℕ)
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B)
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (huB : Ideal.span (Set.range fun i => f (u i)) = ⊤)
    (hvB : Ideal.span (Set.range fun j => f (v j)) = ⊤)
    (w : ((projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom)) :
    ((projectiveCoordinatePoint (R := ℂ) (fun i => f (u i)) huB ≫
        (standardProjectiveComparison a).inv) ≫ (standardProjectiveO1 a).1.hom =
      (projectiveCoordinatePoint (R := ℂ) (fun j => f (v j)) hvB ≫
        (standardProjectiveComparison b).inv) ≫ (standardProjectiveO1 b).1.hom) := by
  have hfu : projectiveCoordinatePoint (R := ℂ) (fun i => f (u i)) huB ≫
      (standardProjectiveComparison a).inv =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        (projectiveCoordinatePoint (R := ℂ) u hu ≫
          (standardProjectiveComparison a).inv) := by
    rw [← projectiveCoordinatePoint_map (R := ℂ) f u hu huB]
    exact Category.assoc _ _ _
  have hfv : projectiveCoordinatePoint (R := ℂ) (fun j => f (v j)) hvB ≫
      (standardProjectiveComparison b).inv =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        (projectiveCoordinatePoint (R := ℂ) v hv ≫
          (standardProjectiveComparison b).inv) := by
    rw [← projectiveCoordinatePoint_map (R := ℂ) f v hv hvB]
    exact Category.assoc _ _ _
  calc
    (projectiveCoordinatePoint (R := ℂ) (fun i => f (u i)) huB ≫
        (standardProjectiveComparison a).inv) ≫ (standardProjectiveO1 a).1.hom
        = (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
            (projectiveCoordinatePoint (R := ℂ) u hu ≫
              (standardProjectiveComparison a).inv)) ≫ (standardProjectiveO1 a).1.hom := by
              rw [hfu]
    _ = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
          ((projectiveCoordinatePoint (R := ℂ) u hu ≫
            (standardProjectiveComparison a).inv) ≫ (standardProjectiveO1 a).1.hom) :=
          Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
          ((projectiveCoordinatePoint (R := ℂ) v hv ≫
            (standardProjectiveComparison b).inv) ≫ (standardProjectiveO1 b).1.hom) := by
              rw [w]
    _ = (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
          (projectiveCoordinatePoint (R := ℂ) v hv ≫
            (standardProjectiveComparison b).inv)) ≫ (standardProjectiveO1 b).1.hom :=
          (Category.assoc _ _ _).symm
    _ = (projectiveCoordinatePoint (R := ℂ) (fun j => f (v j)) hvB ≫
          (standardProjectiveComparison b).inv) ≫ (standardProjectiveO1 b).1.hom := by
              rw [hfv]

/-- The test-point morphism to `ℙ^a × ℙ^b` is natural in the coefficient ring. -/
theorem pullback_lift_naturality
    (a b : ℕ)
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B)
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (huB : Ideal.span (Set.range fun i => f (u i)) = ⊤)
    (hvB : Ideal.span (Set.range fun j => f (v j)) = ⊤)
    (w : ((projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom)) :
    let wB := compatibility_map a b f u v hu hv huB hvB w
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      (pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) =
      pullback.lift
        (projectiveCoordinatePoint (R := ℂ) (fun i => f (u i)) huB ≫
          (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) (fun j => f (v j)) hvB ≫
          (standardProjectiveComparison b).inv) wB := by
  intro wB
  apply pullback.hom_ext
  · calc
      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
          pullback.lift
            (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
            (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
          pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
          = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
              (pullback.lift
                (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
                (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w ≫
                pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) :=
            Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
            (projectiveCoordinatePoint (R := ℂ) u hu ≫
              (standardProjectiveComparison a).inv) := by rw [pullback.lift_fst]
      _ = (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
            projectiveCoordinatePoint (R := ℂ) u hu) ≫
              (standardProjectiveComparison a).inv := (Category.assoc _ _ _).symm
      _ = (projectiveCoordinatePoint (R := ℂ) (fun i => f (u i)) huB) ≫
            (standardProjectiveComparison a).inv := by
              rw [projectiveCoordinatePoint_map (R := ℂ) f u hu huB]
      _ = (pullback.lift
            (projectiveCoordinatePoint (R := ℂ) (fun i => f (u i)) huB ≫
              (standardProjectiveComparison a).inv)
            (projectiveCoordinatePoint (R := ℂ) (fun j => f (v j)) hvB ≫
              (standardProjectiveComparison b).inv) wB) ≫
            pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom := by
              rw [pullback.lift_fst]
  · calc
      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
          pullback.lift
            (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
            (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
          pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
          = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
              (pullback.lift
                (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
                (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w ≫
                pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) :=
            Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
            (projectiveCoordinatePoint (R := ℂ) v hv ≫
              (standardProjectiveComparison b).inv) := by rw [pullback.lift_snd]
      _ = (Spec.map (CommRingCat.ofHom f.toRingHom) ≫
            projectiveCoordinatePoint (R := ℂ) v hv) ≫
              (standardProjectiveComparison b).inv := (Category.assoc _ _ _).symm
      _ = (projectiveCoordinatePoint (R := ℂ) (fun j => f (v j)) hvB) ≫
            (standardProjectiveComparison b).inv := by
              rw [projectiveCoordinatePoint_map (R := ℂ) f v hv hvB]
      _ = (pullback.lift
            (projectiveCoordinatePoint (R := ℂ) (fun i => f (u i)) huB ≫
              (standardProjectiveComparison a).inv)
            (projectiveCoordinatePoint (R := ℂ) (fun j => f (v j)) hvB ≫
              (standardProjectiveComparison b).inv) wB) ≫
            pullback.snd (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom := by
              rw [pullback.lift_snd]


end

end HodgeAtoms

end

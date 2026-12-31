module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.proper_lfp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.fiber_eq

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- Evaluation at a complex point is a retraction of the structure map `ℂ ⟶ R`. -/
theorem eval_comp_algebraMap
    (a b : ℕ) (x : ParamIdx a b → ℂ) :
    (MvPolynomial.eval x).comp (algebraMap ℂ (paramRing a b)) = RingHom.id ℂ := by
  refine RingHom.ext fun c => ?_
  simp [MvPolynomial.algebraMap_eq]

theorem specMap_eval_comp_algebraMap
    (a b : ℕ) (x : ParamIdx a b → ℂ) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) =
      𝟙 (Spec (CommRingCat.of ℂ)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eval_comp_algebraMap a b x,
    CommRingCat.ofHom_id, Spec.map_id]

/-- A map into `W` over the base point `eval x` equals its projection to `ℙ^a × ℙ^b` followed
by the section `univSectionAt x`. -/
theorem sectionAt_retract_of_base_eq
    (a b : ℕ) (x : ParamIdx a b → ℂ)
    {T : Scheme.{0}} (h : T ⟶ univAmbient a b) (g : T ⟶ Spec (CommRingCat.of ℂ))
    (hg : h ≫ univAmbientToBase a b =
      g ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) :
    (h ≫ univAmbientToProjPair a b) ≫ univSectionAt a b x = h := by
  apply pullback.hom_ext
  · rw [Category.assoc, sectionAt_fst, Category.comp_id]
  · calc
      ((h ≫ univAmbientToProjPair a b) ≫ univSectionAt a b x) ≫ univAmbientToBase a b
          = h ≫ univAmbientToProjPair a b ≫
              (univSectionAt a b x ≫ univAmbientToBase a b) := by
              simp only [Category.assoc]
      _ = h ≫ univAmbientToProjPair a b ≫
            (projPairToBase a b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) := by
              rw [sectionAt_snd]
      _ = (h ≫ univAmbientToProjPair a b ≫ projPairToBase a b) ≫
            Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) := by
              simp only [Category.assoc]
      _ = (h ≫ (univAmbientToProjPair a b ≫ projPairToBase a b)) ≫
            Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) := by
              simp only [Category.assoc]
      _ = (h ≫ (univAmbientToBase a b ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))))) ≫
            Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) := by
              rw [pullback.condition]
      _ = ((h ≫ univAmbientToBase a b) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b)))) ≫
            Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) := by
              simp only [Category.assoc]
      _ = ((g ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b)))) ≫
            Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) := by
              rw [hg]
      _ = g ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b)))) ≫
            Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) := by
              simp only [Category.assoc]
      _ = g ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) := by
              rw [specMap_eval_comp_algebraMap a b x]
              simp only [Category.id_comp]
      _ = h ≫ univAmbientToBase a b := hg.symm

/-- Transporting the inclusion of an ideal subscheme along an equality of ideal sheaves. -/
theorem eqToIso_subschemeι {X : Scheme.{0}} {I J : X.IdealSheafData} (h : I = J) :
    (eqToIso (congrArg AlgebraicGeometry.Scheme.IdealSheafData.subscheme h)).hom ≫
        J.subschemeι =
      I.subschemeι := by
  cases h
  simp

/-- The fiber of the universal incidence family at `x` is `Spec` of the comap of the universal
incidence ideal along the section at `x`. -/
theorem fiber_pullback_iso_comap
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (x : ParamIdx a b → ℂ) :
    ∃ e : pullback ((universalIncidenceIdeal a b F hhom).subschemeι ≫ univAmbientToBase a b)
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)))
      ≅ ((universalIncidenceIdeal a b F hhom).comap (univSectionAt a b x)).subscheme,
      e.hom ≫
          (((universalIncidenceIdeal a b F hhom).comap (univSectionAt a b x)).subschemeι ≫
            (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
              (standardProjectiveO1 a).1.hom)) =
        pullback.snd
          ((universalIncidenceIdeal a b F hhom).subschemeι ≫ univAmbientToBase a b)
          (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) := by
  let J := universalIncidenceIdeal a b F hhom
  let t : Spec (CommRingCat.of ℂ) ⟶ paramBase a b :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))
  let π : J.subscheme ⟶ paramBase a b := J.subschemeι ≫ univAmbientToBase a b
  let P := pullback π t
  let Q := pullback (univSectionAt a b x) J.subschemeι
  have hφcond :
      (pullback.fst π t ≫ J.subschemeι ≫ univAmbientToProjPair a b) ≫ univSectionAt a b x
        = pullback.fst π t ≫ J.subschemeι := by
    refine sectionAt_retract_of_base_eq a b x (pullback.fst π t ≫ J.subschemeι)
      (pullback.snd π t) ?_
    rw [Category.assoc]
    exact pullback.condition
  let φ : P ⟶ Q :=
    pullback.lift (f := univSectionAt a b x) (g := J.subschemeι)
      (pullback.fst π t ≫ J.subschemeι ≫ univAmbientToProjPair a b)
      (pullback.fst π t) hφcond
  have hψcond :
      pullback.snd (univSectionAt a b x) J.subschemeι ≫ π =
        (pullback.fst (univSectionAt a b x) J.subschemeι ≫ projPairToBase a b) ≫ t := by
    have hQ : pullback.fst (univSectionAt a b x) J.subschemeι ≫ univSectionAt a b x =
        pullback.snd (univSectionAt a b x) J.subschemeι ≫ J.subschemeι :=
      pullback.condition
    calc
      pullback.snd (univSectionAt a b x) J.subschemeι ≫ π
          = (pullback.snd (univSectionAt a b x) J.subschemeι ≫ J.subschemeι) ≫
              univAmbientToBase a b := by
              simp only [π, Category.assoc]
      _ = (pullback.fst (univSectionAt a b x) J.subschemeι ≫ univSectionAt a b x) ≫
            univAmbientToBase a b := by rw [hQ]
      _ = pullback.fst (univSectionAt a b x) J.subschemeι ≫
            (univSectionAt a b x ≫ univAmbientToBase a b) :=
            Category.assoc _ _ _
      _ = pullback.fst (univSectionAt a b x) J.subschemeι ≫
            (projPairToBase a b ≫ t) := by rw [sectionAt_snd]
      _ = (pullback.fst (univSectionAt a b x) J.subschemeι ≫ projPairToBase a b) ≫ t :=
            (Category.assoc _ _ _).symm
  let ψ : Q ⟶ P :=
    pullback.lift (f := π) (g := t)
      (pullback.snd (univSectionAt a b x) J.subschemeι)
      (pullback.fst (univSectionAt a b x) J.subschemeι ≫ projPairToBase a b) hψcond
  have hφ_fst : φ ≫ pullback.fst (univSectionAt a b x) J.subschemeι =
      pullback.fst π t ≫ J.subschemeι ≫ univAmbientToProjPair a b := by
    dsimp [φ]
    rw [pullback.lift_fst]
  have hφ_snd : φ ≫ pullback.snd (univSectionAt a b x) J.subschemeι = pullback.fst π t := by
    dsimp [φ]
    rw [pullback.lift_snd]
  have hψ_fst : ψ ≫ pullback.fst π t = pullback.snd (univSectionAt a b x) J.subschemeι := by
    dsimp [ψ]
    rw [pullback.lift_fst]
  have hψ_snd : ψ ≫ pullback.snd π t =
      pullback.fst (univSectionAt a b x) J.subschemeι ≫ projPairToBase a b := by
    dsimp [ψ]
    rw [pullback.lift_snd]
  have hφψ : φ ≫ ψ = 𝟙 P := by
    apply pullback.hom_ext
    · rw [Category.assoc, hψ_fst, hφ_snd, Category.id_comp]
    · calc
        (φ ≫ ψ) ≫ pullback.snd π t
            = φ ≫ (ψ ≫ pullback.snd π t) := Category.assoc _ _ _
        _ = φ ≫ (pullback.fst (univSectionAt a b x) J.subschemeι ≫ projPairToBase a b) := by
              rw [hψ_snd]
        _ = (φ ≫ pullback.fst (univSectionAt a b x) J.subschemeι) ≫ projPairToBase a b :=
              (Category.assoc _ _ _).symm
        _ = (pullback.fst π t ≫ J.subschemeι ≫ univAmbientToProjPair a b) ≫
              projPairToBase a b := by rw [hφ_fst]
        _ = pullback.fst π t ≫ J.subschemeι ≫
              (univAmbientToProjPair a b ≫ projPairToBase a b) := by
              simp only [Category.assoc]
        _ = pullback.fst π t ≫ J.subschemeι ≫
              (univAmbientToBase a b ≫
                Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b)))) := by
              rw [pullback.condition]
        _ = (pullback.fst π t ≫ J.subschemeι ≫ univAmbientToBase a b) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) := by
              simp only [Category.assoc]
        _ = (pullback.fst π t ≫ π) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) := by rfl
        _ = (pullback.snd π t ≫ t) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) := by
              rw [pullback.condition]
        _ = pullback.snd π t := by
              rw [Category.assoc, specMap_eval_comp_algebraMap a b x, Category.comp_id]
        _ = 𝟙 P ≫ pullback.snd π t := (Category.id_comp _).symm
  have hψφ : ψ ≫ φ = 𝟙 Q := by
    apply pullback.hom_ext
    · calc
        (ψ ≫ φ) ≫ pullback.fst (univSectionAt a b x) J.subschemeι
            = ψ ≫ (φ ≫ pullback.fst (univSectionAt a b x) J.subschemeι) := Category.assoc _ _ _
        _ = ψ ≫ (pullback.fst π t ≫ J.subschemeι ≫ univAmbientToProjPair a b) := by
              rw [hφ_fst]
        _ = (ψ ≫ pullback.fst π t) ≫ J.subschemeι ≫ univAmbientToProjPair a b := by
              simp only [Category.assoc]
        _ = (pullback.snd (univSectionAt a b x) J.subschemeι ≫ J.subschemeι) ≫
              univAmbientToProjPair a b := by
              rw [hψ_fst]
              exact (Category.assoc _ _ _).symm
        _ = (pullback.fst (univSectionAt a b x) J.subschemeι ≫ univSectionAt a b x) ≫
              univAmbientToProjPair a b := by
              rw [pullback.condition]
        _ = pullback.fst (univSectionAt a b x) J.subschemeι ≫
              (univSectionAt a b x ≫ univAmbientToProjPair a b) :=
              Category.assoc _ _ _
        _ = pullback.fst (univSectionAt a b x) J.subschemeι := by
              rw [sectionAt_fst, Category.comp_id]
        _ = (𝟙 Q) ≫ pullback.fst (univSectionAt a b x) J.subschemeι := (Category.id_comp _).symm
    · rw [Category.assoc, hφ_snd, hψ_fst, Category.id_comp]
  let isoPQ : P ≅ Q := { hom := φ, inv := ψ, hom_inv_id := hφψ, inv_hom_id := hψφ }
  let e : P ≅ (J.comap (univSectionAt a b x)).subscheme :=
    isoPQ.trans ((J.comapIso (univSectionAt a b x)).symm)
  refine ⟨e, ?_⟩
  have hsub : e.hom ≫ (J.comap (univSectionAt a b x)).subschemeι =
      pullback.fst (f := π) (g := t) ≫ J.subschemeι ≫ univAmbientToProjPair a b := by
    have he_hom : e.hom = isoPQ.hom ≫ (J.comapIso (univSectionAt a b x)).inv := rfl
    rw [he_hom, Category.assoc, Scheme.IdealSheafData.comapIso_inv_subschemeι]
    exact hφ_fst
  have hmain :
      e.hom ≫ ((J.comap (univSectionAt a b x)).subschemeι ≫
          (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
            (standardProjectiveO1 a).1.hom)) =
        pullback.snd (f := π) (g := t) := by
    calc
      e.hom ≫ ((J.comap (univSectionAt a b x)).subschemeι ≫
          (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
            (standardProjectiveO1 a).1.hom))
          = (e.hom ≫ (J.comap (univSectionAt a b x)).subschemeι) ≫
              (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
                (standardProjectiveO1 a).1.hom) := by rw [Category.assoc]
      _ = (pullback.fst (f := π) (g := t) ≫ J.subschemeι ≫
            univAmbientToProjPair a b) ≫
              (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
                (standardProjectiveO1 a).1.hom) := by rw [hsub]
      _ = pullback.fst (f := π) (g := t) ≫ J.subschemeι ≫
            (univAmbientToProjPair a b ≫ projPairToBase a b) := by
            simp only [Category.assoc, projPairToBase]
      _ = pullback.fst (f := π) (g := t) ≫ J.subschemeι ≫
            (univAmbientToBase a b ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b)))) := by
            rw [pullback.condition]
      _ = (pullback.fst (f := π) (g := t) ≫ J.subschemeι ≫ univAmbientToBase a b) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) := by
            simp only [Category.assoc]
      _ = (pullback.fst (f := π) (g := t) ≫ π) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) := by rfl
      _ = (pullback.snd (f := π) (g := t) ≫ t) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) := by
            rw [pullback.condition]
      _ = pullback.snd (f := π) (g := t) := by
            rw [Category.assoc, specMap_eval_comp_algebraMap a b x, Category.comp_id]
  exact hmain

/-- The fiber isomorphism respects the structure maps to `Spec ℂ`. -/
theorem universal_family_fiber_iso
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (x : ParamIdx a b → ℂ) :
    ∃ e : pullback ((universalIncidenceIdeal a b F hhom).subschemeι ≫ univAmbientToBase a b)
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)))
      ≅ (incidenceZeroIdeal a b F hhom
          (fun i j => x (Sum.inl (i, j)))
          (fun j l => x (Sum.inr (j, l)))).subscheme,
      e.hom ≫
          ((incidenceZeroIdeal a b F hhom
              (fun i j => x (Sum.inl (i, j)))
              (fun j l => x (Sum.inr (j, l)))).subschemeι ≫
            (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
              (standardProjectiveO1 a).1.hom)) =
        pullback.snd
          ((universalIncidenceIdeal a b F hhom).subschemeι ≫ univAmbientToBase a b)
          (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) := by
  let J := universalIncidenceIdeal a b F hhom
  let Z := incidenceZeroIdeal a b F hhom
    (fun i j => x (Sum.inl (i, j)))
    (fun j l => x (Sum.inr (j, l)))
  obtain ⟨e, he⟩ := fiber_pullback_iso_comap a b F hhom x
  have hcomap : J.comap (univSectionAt a b x) = Z :=
    universalIncidenceIdeal_comap_sectionAt_eq a b F hhom x
  let hsch : (J.comap (univSectionAt a b x)).subscheme = Z.subscheme :=
    congrArg AlgebraicGeometry.Scheme.IdealSheafData.subscheme hcomap
  let e' : pullback (J.subschemeι ≫ univAmbientToBase a b)
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) ≅ Z.subscheme :=
    e.trans (eqToIso hsch)
  refine ⟨e', ?_⟩
  have he_sub : (eqToIso hsch).hom ≫ Z.subschemeι =
      (J.comap (univSectionAt a b x)).subschemeι :=
    eqToIso_subschemeι hcomap
  calc
    e'.hom ≫ (Z.subschemeι ≫
        (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
          (standardProjectiveO1 a).1.hom))
        = e.hom ≫ ((eqToIso hsch).hom ≫
            (Z.subschemeι ≫
              (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
                (standardProjectiveO1 a).1.hom))) := by
            change (e.hom ≫ (eqToIso hsch).hom) ≫
                (Z.subschemeι ≫
                  (pullback.fst (standardProjectiveO1 a).1.hom
                      (standardProjectiveO1 b).1.hom ≫
                    (standardProjectiveO1 a).1.hom)) = _
            rw [Category.assoc]
    _ = e.hom ≫ (((eqToIso hsch).hom ≫ Z.subschemeι) ≫
            (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
              (standardProjectiveO1 a).1.hom)) := by
            simp only [Category.assoc]
    _ = e.hom ≫ ((J.comap (univSectionAt a b x)).subschemeι ≫
            (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
              (standardProjectiveO1 a).1.hom)) := by rw [he_sub]
    _ = pullback.snd (f := J.subschemeι ≫ univAmbientToBase a b)
          (g := Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))) := he

end

end HodgeAtoms

end

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- The section of `W = P^a × P^b × Spec R ⟶ Spec R` over the complex point `x`. -/
noncomputable def univSectionAt (a b : ℕ) (x : ParamIdx a b → ℂ) :
    projPair a b ⟶ univAmbient a b :=
  pullback.lift (𝟙 (projPair a b))
    (projPairToBase a b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)))
    (by
      rw [Category.id_comp, Category.assoc]
      have hspec : Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))) =
          𝟙 (Spec (CommRingCat.of ℂ)) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have hcomp : (MvPolynomial.eval x).comp (algebraMap ℂ (paramRing a b)) =
            RingHom.id ℂ := by
          refine RingHom.ext fun c => ?_
          simp [MvPolynomial.algebraMap_eq]
        rw [hcomp]
        simp
      rw [hspec, Category.comp_id])

theorem sectionAt_fst (a b : ℕ) (x : ParamIdx a b → ℂ) :
    univSectionAt a b x ≫ univAmbientToProjPair a b = 𝟙 (projPair a b) :=
  pullback.lift_fst _ _ _

theorem sectionAt_snd (a b : ℕ) (x : ParamIdx a b → ℂ) :
    univSectionAt a b x ≫ univAmbientToBase a b =
      projPairToBase a b ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) :=
  pullback.lift_snd _ _ _

/-- Rescaling homogeneous coordinates by a unit does not change the projective point. -/
theorem projectiveCoordinatePoint_rescale
    {ι : Type} [Fintype ι]
    {A : Type} [CommRing A] [Algebra ℂ A]
    (x x' : ι → A) (hx : Ideal.span (Set.range x) = ⊤)
    (hx' : Ideal.span (Set.range x') = ⊤)
    (c : Aˣ) (h : ∀ k, x' k = (c : A) * x k) :
    projectiveCoordinatePoint (R := ℂ) x' hx' =
      projectiveCoordinatePoint (R := ℂ) x hx := by
  let R₀ := ULift.{0, 0} ℤ
  let 𝒜 := homogeneousSubmodule ι R₀
  let eA := Scheme.ΓSpecIso (CommRingCat.of A)
  let ev : (ι → A) → MvPolynomial ι R₀ →+* A := fun y =>
    MvPolynomial.eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) y
  apply pullback.hom_ext
  · exact (projectiveCoordinatePoint_toBase (R := ℂ) x' hx').trans
      (projectiveCoordinatePoint_toBase (R := ℂ) x hx).symm
  · obtain ⟨hf, hp⟩ := projectiveCoordinatePoint_snd (R := ℂ) x hx
    obtain ⟨hf', hp'⟩ := projectiveCoordinatePoint_snd (R := ℂ) x' hx'
    let f : MvPolynomial ι R₀ →+* Γ(Spec (CommRingCat.of A), ⊤) :=
      eA.inv.hom.comp (ev x)
    let g : MvPolynomial ι R₀ →+* Γ(Spec (CommRingCat.of A), ⊤) :=
      eA.inv.hom.comp (ev x')
    let cΓ : Γ(Spec (CommRingCat.of A), ⊤)ˣ :=
      c.map eA.inv.hom.toMonoidHom
    have hrescale : ∀ n, ∀ a ∈ 𝒜 n, g a = cΓ ^ n * f a := by
      intro n a ha
      have ha' : a.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n a).mp ha
      have hx'' : (fun k => x' k) = fun k => x k * (c : A) := by
        funext k
        rw [h k, mul_comm]
      have hev : ev x' a = (c : A) ^ n * ev x a := by
        change MvPolynomial.eval₂ _ (fun k => x' k) a = _
        rw [hx'']
        exact AlgebraicGeometry.Proj.eval₂_mul_right_of_isHomogeneous R₀ _ _ (c : A) ha'
      change eA.inv.hom (ev x' a) = cΓ ^ n * eA.inv.hom (ev x a)
      rw [hev, map_mul, map_pow]
      rfl
    have hfrom := TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
      (𝒜 := 𝒜) (X := Spec (CommRingCat.of A)) f g cΓ hrescale hf
    calc
      projectiveCoordinatePoint (R := ℂ) x' hx' ≫
          pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
            (terminal.from (Proj 𝒜)) =
        Proj.fromOfGlobalSections 𝒜 g hf' := hp'
      _ = Proj.fromOfGlobalSections 𝒜 f hf := hfrom
      _ = projectiveCoordinatePoint (R := ℂ) x hx ≫
          pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
            (terminal.from (Proj 𝒜)) := hp.symm

/-- The preimage of a standard projective chart under a coordinate point is the basic open
where the corresponding homogeneous coordinate is nonzero. -/
theorem projectiveCoordinatePoint_preimage_standardChart
    (a : ℕ) {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Fin (a + 1) → A) (hu : Ideal.span (Set.range u) = ⊤) (s : Fin (a + 1)) :
    (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ⁻¹ᵁ
        (chartProjO1 a s).opensRange =
      (Spec (CommRingCat.of A)).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (u s)) := by
  let R₀ := ULift.{0, 0} ℤ
  let 𝒜 := homogeneousSubmodule (Fin (a + 1)) R₀
  let projBasic := Proj.basicOpen 𝒜 (MvPolynomial.X s)
  let U : (ProjectiveSpace.{0, 0} (Fin (a + 1)) (Spec (CommRingCat.of ℂ))).Opens :=
    pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj 𝒜)) ⁻¹ᵁ projBasic
  have hchart : (chartProjO1 a s).opensRange =
      (standardProjectiveComparison a).hom ⁻¹ᵁ U := by
    rw [chartProjO1_opensRange]
    rw [show (standardProjectiveComparison a).hom ⁻¹ᵁ U =
        ((standardProjectiveComparison a).hom ≫
          pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
            (terminal.from (Proj 𝒜))) ⁻¹ᵁ projBasic from
      (Scheme.Hom.comp_preimage _ _ _).symm]
    rw [standardProjectiveComparison_hom_snd]
    change Proj.basicOpen (projGrading a) (MvPolynomial.X s) =
      (Proj.map (Proj.gradedMap R₀ ℂ)
        (Proj.irrelevant_le_map_gradedMap (Fin (a + 1)) R₀ ℂ)) ⁻¹ᵁ projBasic
    rw [Proj.map_preimage_basicOpen, Proj.gradedMap_X]
  have hpre : (projectiveCoordinatePoint (R := ℂ) u hu ≫
      (standardProjectiveComparison a).inv) ⁻¹ᵁ (chartProjO1 a s).opensRange =
      projectiveCoordinatePoint (R := ℂ) u hu ⁻¹ᵁ U := by
    rw [hchart]
    rw [show (projectiveCoordinatePoint (R := ℂ) u hu ≫
        (standardProjectiveComparison a).inv) ⁻¹ᵁ
          ((standardProjectiveComparison a).hom ⁻¹ᵁ U) =
        ((projectiveCoordinatePoint (R := ℂ) u hu ≫
          (standardProjectiveComparison a).inv) ≫
          (standardProjectiveComparison a).hom) ⁻¹ᵁ U from
      (Scheme.Hom.comp_preimage _ _ _).symm]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hpre]
  have hcomb : projectiveCoordinatePoint (R := ℂ) u hu ⁻¹ᵁ U =
      (projectiveCoordinatePoint (R := ℂ) u hu ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
          (terminal.from (Proj 𝒜))) ⁻¹ᵁ projBasic :=
    (Scheme.Hom.comp_preimage _ _ _).symm
  rw [hcomb]
  obtain ⟨hf, hp⟩ := projectiveCoordinatePoint_snd (R := ℂ) u hu
  rw [hp]
  dsimp only [projBasic]
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.zero_lt_one
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X R₀ s))]
  congr 1
  simp [MvPolynomial.eval₂Hom_X']

end

end HodgeAtoms

end

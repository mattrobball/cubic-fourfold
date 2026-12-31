module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.SchemeDerivedIsFlatOver
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.affine_stalk_comparison.restricted_fiber_chart.residue_comparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Scalar-extension part of `properFlatAffineCohomologyModelBaseChange`: for every ring map
`f : R → A`, the homology of the scalar extension of `P` is the cohomology of the pullback of
`E` to `C_A`. -/
@[blueprint "proper_flat_affine_cohomology_model_base_change_part1"]
theorem properFlatAffineCohomologyModelBaseChange_part1 {C S : Scheme.{u}} (π : C ⟶ S)
    [IsProper π] [LocallyOfFinitePresentation π]
    (E : C.Modules) (hE : E.IsFinitePresentation)
    (hEflat : Nodes.Concepts.isFlatOverBase π E)
    (U : S.Opens) (hU : IsAffineOpen U) :
    let R := Γ(S, U)
    let X := pullback (hU.fromSpec) π
    letI : X.Over (Spec (.of R)) := ⟨pullback.fst (hU.fromSpec) π⟩
    let M := (Scheme.Modules.pullback (pullback.snd (hU.fromSpec) π)).obj E
    ∀ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ),
      P.IsStrictlyGE 0 → P.IsStrictlyLE (b : ℤ) →
      (∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j)) →
      ∀ (n : ℕ) (V : ULift (Fin n) → X.Opens),
        (∀ s : Finset (ULift (Fin n)), s.Nonempty → IsAffineOpen (s.inf V)) →
        (⨆ i, V i) = ⊤ →
        (∃ ψ : P ⟶ TauCeti.AlgebraicGeometry.orderedCechComplex R
          (ι := ULift (Fin n)) V M, QuasiIso ψ) →
    ∀ (A : Type u) [CommRing A] (f : Γ(S, U) →+* A) (i : ℕ),
          Nonempty ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ)).obj
            P).homology (i : ℤ) ≃+ Scheme.Modules.Cohomology
              ((Scheme.Modules.pullback
                (pullback.snd (Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec) π)).obj E) i)
 := by
  intro R X M P b hGE hLE hP n V hV hcover hψ
  obtain ⟨ψ, hψ⟩ := hψ
  haveI : QuasiIso ψ := hψ
  haveI : P.IsStrictlyLE (b : ℤ) := hLE
  haveI : M.IsQuasicoherent := by infer_instance
  letI : X.Over (Spec (.of R)) := ⟨pullback.fst hU.fromSpec π⟩
  have hMflat : ∀ x : X, Module.Flat R (M.presheaf.stalk x) :=
    fun x ↦ hEflat U hU x
  have hCechLE : (TauCeti.AlgebraicGeometry.orderedCechComplex R V M).IsStrictlyLE
      ((Nat.card (ULift (Fin n)) - 1 : ℕ) : ℤ) := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ i)
    exact (TauCeti.CategoryTheory.isZero_strictMonoCechComplexFunctor_obj_X V (by omega) _).of_iso
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f m))
  haveI := hCechLE
  have hCechFlat : ∀ i : ℤ, Module.Flat R
      ((TauCeti.AlgebraicGeometry.orderedCechComplex R V M).X i) := by
    intro i
    rcases lt_or_ge i 0 with hi | hi
    · have := ModuleCat.subsingleton_of_isZero
        ((TauCeti.AlgebraicGeometry.orderedCechComplex R V M).isZero_of_isStrictlyGE
          0 i hi)
      infer_instance
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    let P' := (AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor R).obj M
    have := AlgebraicGeometry.Scheme.Modules.flat_cechComplexFunctor_obj_X_of_flat_stalk
      R V M hV (fun _ x ↦ hMflat x) m
    have hO : Module.Flat R
        (((TauCeti.CategoryTheory.strictMonoCechComplexFunctor V).obj P').X m) :=
      Module.Flat.of_retract
        (CategoryTheory.section_
          (((TauCeti.CategoryTheory.toStrictMonoCechComplex V).app P').f m)).hom
        (((TauCeti.CategoryTheory.toStrictMonoCechComplex V).app P').f m).hom
        (by rw [← ModuleCat.hom_comp, IsSplitEpi.id, ModuleCat.hom_id])
    exact Module.Flat.of_linearEquiv
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f m)).toLinearEquiv
  have hPflat : ∀ i : ℤ, Module.Flat R (P.X i) := fun i ↦ by
    haveI := (hP i).2
    infer_instance
  have hpart1 : ∀ (A : Type u) [CommRing A] (f : R →+* A) (i : ℕ),
      Nonempty ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homology (i : ℤ) ≃+
        Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback
            (pullback.snd (Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec) π)).obj E) i) := by
    intro A _ f i
    letI : Algebra R A := f.toAlgebra
    set α := Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec with hα
    set Y := pullback α π with hY
    letI : Y.Over (Spec (.of A)) := ⟨pullback.fst α π⟩
    let g : Y ⟶ X := pullback.lift
      (pullback.fst α π ≫ Spec.map (CommRingCat.ofHom f)) (pullback.snd α π)
      (by rw [Category.assoc]; exact pullback.condition)
    have hg_snd : g ≫ pullback.snd hU.fromSpec π = pullback.snd α π :=
      pullback.lift_snd _ _ _
    have hg_fst : g ≫ pullback.fst hU.fromSpec π =
        pullback.fst α π ≫ Spec.map (CommRingCat.ofHom f) :=
      pullback.lift_fst _ _ _
    have hαpb : CategoryTheory.IsPullback (pullback.fst α π) (pullback.snd α π) α π :=
      CategoryTheory.IsPullback.of_isLimit' ⟨pullback.condition⟩ (pullbackIsPullback α π)
    have hXpb : CategoryTheory.IsPullback (pullback.fst hU.fromSpec π)
        (pullback.snd hU.fromSpec π) hU.fromSpec π :=
      CategoryTheory.IsPullback.of_isLimit' ⟨pullback.condition⟩
        (pullbackIsPullback hU.fromSpec π)
    have hcomp : CategoryTheory.IsPullback (g ≫ pullback.snd hU.fromSpec π)
        (pullback.fst α π) π (Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec) := by
      rw [hg_snd]
      exact hαpb.flip
    have Hpb : CategoryTheory.IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact (IsPullback.paste_horiz_iff hXpb.flip hg_fst).mp hcomp
    obtain ⟨e2⟩ := TauCeti.AlgebraicGeometry.nonempty_linearEquiv_homology_extendScalars_orderedCechComplex
      V M hV hcover Hpb i
    haveI : P.IsStrictlyLE (max (b : ℤ) ((Nat.card (ULift (Fin n)) - 1 : ℕ) : ℤ)) :=
      CochainComplex.isStrictlyLE_of_le P _ _ (le_max_left _ _)
    haveI : (TauCeti.AlgebraicGeometry.orderedCechComplex R V M).IsStrictlyLE
        (max (b : ℤ) ((Nat.card (ULift (Fin n)) - 1 : ℕ) : ℤ)) :=
      CochainComplex.isStrictlyLE_of_le _ _ _ (le_max_right _ _)
    haveI := CochainComplex.quasiIso_mapHomologicalComplex_extendScalars_map f ψ
      (max (b : ℤ) ((Nat.card (ULift (Fin n)) - 1 : ℕ) : ℤ)) hPflat hCechFlat
    let e1 := (asIso (HomologicalComplex.homologyMap
      (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ)
      (i : ℤ))).toLinearEquiv
    have hs : (Scheme.Modules.pullback (pullback.snd α π)).obj E ≅
        (Scheme.Modules.pullback g).obj M := by
      rw [← hg_snd]
      exact ((Scheme.Modules.pullbackComp g (pullback.snd hU.fromSpec π)).app E).symm
    let isoC := (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor Y i).mapIso hs
    have e3 := AddEquiv.ofBijective isoC.hom.hom (Function.bijective_iff_has_inverse.mpr
      ⟨isoC.inv.hom, fun x ↦ ConcreteCategory.congr_hom isoC.hom_inv_id x,
        fun x ↦ ConcreteCategory.congr_hom isoC.inv_hom_id x⟩)
    exact ⟨e1.toAddEquiv.trans (e2.toAddEquiv.trans e3.symm)⟩
  exact hpart1

/-- Fibre computation for `properFlatAffineCohomologyModelBaseChange_part2`: given the
residue-field comparison data at a point `y` of the affine open `U` lying over the prime `p₀`,
the scalar extension of `P` to the residue field at `p₀` computes the cohomology of the pullback
of `E` to the fibre over the image of `p₀`. -/
@[blueprint "proper_flat_affine_cohomology_model_base_change_part2_fibre"]
theorem properFlatAffineCohomologyModelBaseChange_part2_fibre {C S : Scheme.{u}} (π : C ⟶ S)
    [IsProper π] [LocallyOfFinitePresentation π]
    (E : C.Modules) (hE : E.IsFinitePresentation)
    (hEflat : Nodes.Concepts.isFlatOverBase π E)
    (U : S.Opens) (hU : IsAffineOpen U) :
    let R := Γ(S, U)
    let X := pullback (hU.fromSpec) π
    letI : X.Over (Spec (.of R)) := ⟨pullback.fst (hU.fromSpec) π⟩
    let M := (Scheme.Modules.pullback (pullback.snd (hU.fromSpec) π)).obj E
    ∀ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ),
      P.IsStrictlyGE 0 → P.IsStrictlyLE (b : ℤ) →
      (∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j)) →
      ∀ (n : ℕ) (V : ULift (Fin n) → X.Opens),
        (∀ s : Finset (ULift (Fin n)), s.Nonempty → IsAffineOpen (s.inf V)) →
        (⨆ i, V i) = ⊤ →
      ∀ (ψ : P ⟶ TauCeti.AlgebraicGeometry.orderedCechComplex R
          (ι := ULift (Fin n)) V M), QuasiIso ψ →
      ∀ (p₀ : PrimeSpectrum Γ(S, U))
        (evC : Γ(S, U) ⟶ CommRingCat.of (S.residueField (hU.fromSpec p₀)))
        (hαev : Spec.map (CommRingCat.ofHom evC.hom) ≫ hU.fromSpec =
          S.fromSpecResidueField (hU.fromSpec p₀))
        (αfield₀ : S.residueField (hU.fromSpec p₀) ≅ CommRingCat.of p₀.asIdeal.ResidueField)
        (hevα₀ : evC ≫ αfield₀.hom =
          CommRingCat.ofHom (algebraMap Γ(S, U) p₀.asIdeal.ResidueField))
        (h1ev : evC = CommRingCat.ofHom (algebraMap Γ(S, U) p₀.asIdeal.ResidueField) ≫
          αfield₀.inv)
        (i : ℕ) [p₀.asIdeal.IsPrime],
        Nonempty ((((ModuleCat.extendScalars.{u, u, u}
            (algebraMap Γ(S, U) p₀.asIdeal.ResidueField)).mapHomologicalComplex (.up ℤ)).obj
            P).homology (i : ℤ) ≃+ Scheme.Modules.Cohomology
              ((Scheme.Modules.pullback (π.fiberι (hU.fromSpec p₀))).obj E) i)
 := by
  intro R X M P b hGE hLE hP n V hV hcover ψ hψ p₀ evC hαev αfield₀ hevα₀ h1ev i instP
  haveI : QuasiIso ψ := hψ
  letI : X.Over (Spec (.of R)) := ⟨pullback.fst hU.fromSpec π⟩
  haveI : P.IsStrictlyLE (b : ℤ) := hLE
  haveI : M.IsQuasicoherent := by infer_instance
  have hMflat : ∀ x : X, Module.Flat R (M.presheaf.stalk x) :=
    fun x ↦ hEflat U hU x
  have hCechLE : (TauCeti.AlgebraicGeometry.orderedCechComplex R V M).IsStrictlyLE
      ((Nat.card (ULift (Fin n)) - 1 : ℕ) : ℤ) := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ i)
    exact (TauCeti.CategoryTheory.isZero_strictMonoCechComplexFunctor_obj_X V (by omega) _).of_iso
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f m))
  haveI := hCechLE
  have hCechFlat : ∀ i : ℤ, Module.Flat R
      ((TauCeti.AlgebraicGeometry.orderedCechComplex R V M).X i) := by
    intro i
    rcases lt_or_ge i 0 with hi | hi
    · have := ModuleCat.subsingleton_of_isZero
        ((TauCeti.AlgebraicGeometry.orderedCechComplex R V M).isZero_of_isStrictlyGE
          0 i hi)
      infer_instance
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    let P' := (AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor R).obj M
    have := AlgebraicGeometry.Scheme.Modules.flat_cechComplexFunctor_obj_X_of_flat_stalk
      R V M hV (fun _ x ↦ hMflat x) m
    have hO : Module.Flat R
        (((TauCeti.CategoryTheory.strictMonoCechComplexFunctor V).obj P').X m) :=
      Module.Flat.of_retract
        (CategoryTheory.section_
          (((TauCeti.CategoryTheory.toStrictMonoCechComplex V).app P').f m)).hom
        (((TauCeti.CategoryTheory.toStrictMonoCechComplex V).app P').f m).hom
        (by rw [← ModuleCat.hom_comp, IsSplitEpi.id, ModuleCat.hom_id])
    exact Module.Flat.of_linearEquiv
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f m)).toLinearEquiv
  have hPflat : ∀ i : ℤ, Module.Flat R (P.X i) := fun i ↦ by
    haveI := (hP i).2
    infer_instance
  obtain ⟨eP⟩ : Nonempty ((((ModuleCat.extendScalars.{u, u, u}
        (algebraMap Γ(S, U) p₀.asIdeal.ResidueField)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homology (i : ℤ) ≃+
        Scheme.Modules.Cohomology ((Scheme.Modules.pullback (π.fiberι (hU.fromSpec p₀))).obj E) i) := by
    letI : Algebra R p₀.asIdeal.ResidueField :=
      (algebraMap Γ(S, U) p₀.asIdeal.ResidueField).toAlgebra
    set Yf := π.fiber (hU.fromSpec p₀) with hYf
    letI : Yf.Over (Spec (.of p₀.asIdeal.ResidueField)) :=
      ⟨π.fiberToSpecResidueField (hU.fromSpec p₀) ≫ Spec.map αfield₀.inv⟩
    let g : Yf ⟶ X := pullback.lift
      (π.fiberToSpecResidueField (hU.fromSpec p₀) ≫ Spec.map αfield₀.inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p₀.asIdeal.ResidueField)))
      (π.fiberι (hU.fromSpec p₀))
      (by rw [Category.assoc, Category.assoc,
            ← Category.assoc (Spec.map αfield₀.inv)
              (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p₀.asIdeal.ResidueField)))
              hU.fromSpec,
            ← Spec.map_comp, ← h1ev, ← CommRingCat.ofHom_hom (f := evC), hαev]
          exact (Scheme.Hom.fiber_fac π (hU.fromSpec p₀)).symm)
    have hg_snd : g ≫ pullback.snd hU.fromSpec π = π.fiberι (hU.fromSpec p₀) :=
      pullback.lift_snd _ _ _
    have hg_fst : g ≫ pullback.fst hU.fromSpec π =
        (π.fiberToSpecResidueField (hU.fromSpec p₀) ≫ Spec.map αfield₀.inv) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p₀.asIdeal.ResidueField)) := by
      rw [pullback.lift_fst, ← Category.assoc]
    have hXpb : CategoryTheory.IsPullback (pullback.fst hU.fromSpec π)
        (pullback.snd hU.fromSpec π) hU.fromSpec π :=
      CategoryTheory.IsPullback.of_isLimit' ⟨pullback.condition⟩
        (pullbackIsPullback hU.fromSpec π)
    have hApb : CategoryTheory.IsPullback (π.fiberι (hU.fromSpec p₀)) (π.fiberToSpecResidueField (hU.fromSpec p₀)) π
        (S.fromSpecResidueField (hU.fromSpec p₀)) :=
      CategoryTheory.IsPullback.of_isLimit' ⟨pullback.condition⟩
        (pullbackIsPullback π (S.fromSpecResidueField (hU.fromSpec p₀)))
    have hBcomm : Spec.map αfield₀.inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p₀.asIdeal.ResidueField)) ≫
          hU.fromSpec) = S.fromSpecResidueField (hU.fromSpec p₀) := by
      rw [← Category.assoc, ← Spec.map_comp, ← h1ev, ← CommRingCat.ofHom_hom (f := evC), hαev]
    have hBpb : CategoryTheory.IsPullback (Spec.map αfield₀.inv)
        (S.fromSpecResidueField (hU.fromSpec p₀)) (Spec.map (CommRingCat.ofHom
          (algebraMap Γ(S, U) p₀.asIdeal.ResidueField)) ≫ hU.fromSpec) (𝟙 S) :=
      CategoryTheory.IsPullback.of_horiz_isIso_mono ⟨by rw [Category.comp_id]; exact hBcomm⟩
    have hcomp : CategoryTheory.IsPullback (g ≫ pullback.snd hU.fromSpec π)
        (π.fiberToSpecResidueField (hU.fromSpec p₀) ≫ Spec.map αfield₀.inv) π
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p₀.asIdeal.ResidueField)) ≫
          hU.fromSpec) := by
      rw [hg_snd]
      have h := (CategoryTheory.IsPullback.paste_vert_iff hBpb.flip
        (Scheme.Hom.fiber_fac π (hU.fromSpec p₀))).mpr hApb
      rwa [Category.comp_id] at h
    have Hpb : CategoryTheory.IsPullback g (Yf ↘ Spec (.of p₀.asIdeal.ResidueField))
        (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p₀.asIdeal.ResidueField))) := by
      rw [RingHom.algebraMap_toAlgebra]
      exact (IsPullback.paste_horiz_iff hXpb.flip hg_fst).mp hcomp
    obtain ⟨e2⟩ := TauCeti.AlgebraicGeometry.nonempty_linearEquiv_homology_extendScalars_orderedCechComplex
      V M hV hcover Hpb i
    haveI : P.IsStrictlyLE (max (b : ℤ) ((Nat.card (ULift (Fin n)) - 1 : ℕ) : ℤ)) :=
      CochainComplex.isStrictlyLE_of_le P _ _ (le_max_left _ _)
    haveI : (TauCeti.AlgebraicGeometry.orderedCechComplex R V M).IsStrictlyLE
        (max (b : ℤ) ((Nat.card (ULift (Fin n)) - 1 : ℕ) : ℤ)) :=
      CochainComplex.isStrictlyLE_of_le _ _ _ (le_max_right _ _)
    haveI := CochainComplex.quasiIso_mapHomologicalComplex_extendScalars_map
      (algebraMap Γ(S, U) p₀.asIdeal.ResidueField) ψ
      (max (b : ℤ) ((Nat.card (ULift (Fin n)) - 1 : ℕ) : ℤ)) hPflat hCechFlat
    let e1 := (asIso (HomologicalComplex.homologyMap
      (((ModuleCat.extendScalars (algebraMap Γ(S, U) p₀.asIdeal.ResidueField)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map ψ) (i : ℤ))).toLinearEquiv
    have hs : (Scheme.Modules.pullback (π.fiberι (hU.fromSpec p₀))).obj E ≅
        (Scheme.Modules.pullback g).obj M := by
      rw [← hg_snd]
      exact ((Scheme.Modules.pullbackComp g (pullback.snd hU.fromSpec π)).app E).symm
    let isoC := (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor Yf i).mapIso hs
    have e3 := AddEquiv.ofBijective isoC.hom.hom (Function.bijective_iff_has_inverse.mpr
      ⟨isoC.inv.hom, fun x ↦ ConcreteCategory.congr_hom isoC.hom_inv_id x,
        fun x ↦ ConcreteCategory.congr_hom isoC.inv_hom_id x⟩)
    exact ⟨e1.toAddEquiv.trans (e2.toAddEquiv.trans e3.symm)⟩
  exact ⟨eP⟩

/-- Fibre part of `properFlatAffineCohomologyModelBaseChange`: for every prime `p` of `R`,
the homology of the scalar extension of `P` to the residue field at `p` is the cohomology of
the pullback of `E` to the fibre over the image of `p` in `S`. -/
@[blueprint "proper_flat_affine_cohomology_model_base_change_part2"]
theorem properFlatAffineCohomologyModelBaseChange_part2 {C S : Scheme.{u}} (π : C ⟶ S)
    [IsProper π] [LocallyOfFinitePresentation π]
    (E : C.Modules) (hE : E.IsFinitePresentation)
    (hEflat : Nodes.Concepts.isFlatOverBase π E)
    (U : S.Opens) (hU : IsAffineOpen U) :
    let R := Γ(S, U)
    let X := pullback (hU.fromSpec) π
    letI : X.Over (Spec (.of R)) := ⟨pullback.fst (hU.fromSpec) π⟩
    let M := (Scheme.Modules.pullback (pullback.snd (hU.fromSpec) π)).obj E
    ∀ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ),
      P.IsStrictlyGE 0 → P.IsStrictlyLE (b : ℤ) →
      (∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j)) →
      ∀ (n : ℕ) (V : ULift (Fin n) → X.Opens),
        (∀ s : Finset (ULift (Fin n)), s.Nonempty → IsAffineOpen (s.inf V)) →
        (⨆ i, V i) = ⊤ →
        (∃ ψ : P ⟶ TauCeti.AlgebraicGeometry.orderedCechComplex R
          (ι := ULift (Fin n)) V M, QuasiIso ψ) →
    ∀ (p : PrimeSpectrum Γ(S, U)) (i : ℕ),
          Nonempty ((((ModuleCat.extendScalars.{u, u, u}
            (algebraMap Γ(S, U) p.asIdeal.ResidueField)).mapHomologicalComplex (.up ℤ)).obj
            P).homology (i : ℤ) ≃+ Scheme.Modules.Cohomology
              ((Scheme.Modules.pullback (π.fiberι (hU.fromSpec p))).obj E) i)
:= by
  intro R X M P b hGE hLE hP n V hV hcover hψ
  obtain ⟨ψ, hψ⟩ := hψ
  haveI : QuasiIso ψ := hψ
  haveI : P.IsStrictlyLE (b : ℤ) := hLE
  haveI : M.IsQuasicoherent := by infer_instance
  letI : X.Over (Spec (.of R)) := ⟨pullback.fst hU.fromSpec π⟩
  intro p₀ i
  obtain ⟨y, hy, hy_def⟩ : ∃ y : S, y ∈ U ∧ y = hU.fromSpec p₀ :=
    ⟨hU.fromSpec p₀, by
      have hmem := Set.mem_range_self (f := hU.fromSpec) p₀
      rwa [hU.range_fromSpec] at hmem, rfl⟩
  have hp' : hU.isoSpec.hom ⟨y, hy⟩ = p₀ := by
    have h1 : (⟨y, hy⟩ : U.toScheme) = hU.isoSpec.inv p₀ := by
      apply Subtype.ext
      show y = U.ι (hU.isoSpec.inv p₀)
      rw [hy_def, ← hU.isoSpec_inv_ι]
      rfl
    rw [h1]
    show ((hU.isoSpec.inv ≫ hU.isoSpec.hom) p₀) = p₀
    rw [Iso.inv_hom_id]
    rfl
  haveI : (hU.isoSpec.hom ⟨y, hy⟩).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  set evC : Γ(S, U) ⟶ CommRingCat.of (S.residueField y) :=
    S.presheaf.germ U y hy ≫ S.residue y with hevC
  have key := HodgeAtoms.restrictedFiberResidueComparison U hU y hy
  obtain ⟨αfield, hvι, hevα', hv⟩ : ∃ e : S.residueField y ≅
        CommRingCat.of (hU.isoSpec.hom ⟨y, hy⟩).asIdeal.ResidueField,
      (IsOpenImmersion.lift U.ι (S.fromSpecResidueField y) (by
        intro x hx
        rcases hx with ⟨z, rfl⟩
        simpa using hy) ≫ U.ι = S.fromSpecResidueField y) ∧
      evC ≫ e.hom =
        CommRingCat.ofHom (algebraMap Γ(S, U) (hU.isoSpec.hom ⟨y, hy⟩).asIdeal.ResidueField) ∧
      (IsOpenImmersion.lift U.ι (S.fromSpecResidueField y) (by
        intro x hx
        rcases hx with ⟨z, rfl⟩
        simpa using hy) ≫ hU.isoSpec.hom =
        Spec.map e.inv ≫ Spec.map (CommRingCat.ofHom
          (algebraMap Γ(S, U) (hU.isoSpec.hom ⟨y, hy⟩).asIdeal.ResidueField))) :=
    ⟨_, key.1, key.2.2.1, key.2.2.2⟩
  have hαev : Spec.map (CommRingCat.ofHom evC.hom) ≫ hU.fromSpec =
      S.fromSpecResidueField y := by
    have h1 : evC = CommRingCat.ofHom (algebraMap Γ(S, U)
        (hU.isoSpec.hom ⟨y, hy⟩).asIdeal.ResidueField) ≫ αfield.inv := by
      rw [← hevα', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hevmap : Spec.map (CommRingCat.ofHom evC.hom) =
        Spec.map αfield.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U)
          (hU.isoSpec.hom ⟨y, hy⟩).asIdeal.ResidueField)) := by
      calc Spec.map (CommRingCat.ofHom evC.hom) = Spec.map evC := rfl
        _ = Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U)
            (hU.isoSpec.hom ⟨y, hy⟩).asIdeal.ResidueField) ≫ αfield.inv) := by rw [h1]
        _ = _ := Spec.map_comp _ _
    rw [← hvι, hevmap, ← hU.isoSpec_inv_ι, ← Category.assoc, cancel_mono]
    refine (cancel_mono hU.isoSpec.hom).mp ?_
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hv.symm
  let αfield₀ : S.residueField y ≅ CommRingCat.of p₀.asIdeal.ResidueField :=
    αfield.trans (eqToIso (congrArg (fun q : PrimeSpectrum Γ(S, U) =>
      CommRingCat.of q.asIdeal.ResidueField) hp'))
  haveI : p₀.asIdeal.IsPrime := PrimeSpectrum.isPrime _
  have hevα₀ : evC ≫ αfield₀.hom =
      CommRingCat.ofHom (algebraMap Γ(S, U) p₀.asIdeal.ResidueField) := by
    rw [show αfield₀.hom = αfield.hom ≫ eqToHom _ from rfl, ← Category.assoc, hevα']
    ext r
    cases hp'
    · rfl
    · congr 1
      exact congrArg (fun q : PrimeSpectrum Γ(S, U) => q.asIdeal.ResidueField) hp'
      cases hp'
      rfl
  have h1ev : evC = CommRingCat.ofHom (algebraMap Γ(S, U) p₀.asIdeal.ResidueField) ≫
      αfield₀.inv := by
    rw [← hevα₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  subst hy_def
  exact properFlatAffineCohomologyModelBaseChange_part2_fibre π E hE hEflat U hU P b hGE hLE hP n V hV hcover ψ hψ p₀ evC hαev αfield₀ hevα₀ h1ev i

/-- A Čech comparison from a bounded projective model transports its homology through every
affine scalar extension and to every fibre. -/
@[blueprint "proper_flat_affine_cohomology_model_base_change"]
theorem properFlatAffineCohomologyModelBaseChange {C S : Scheme.{u}} (π : C ⟶ S)
    [IsProper π] [LocallyOfFinitePresentation π]
    (E : C.Modules) (hE : E.IsFinitePresentation)
    (hEflat : Nodes.Concepts.isFlatOverBase π E)
    (U : S.Opens) (hU : IsAffineOpen U) :
    let R := Γ(S, U)
    let X := pullback (hU.fromSpec) π
    letI : X.Over (Spec (.of R)) := ⟨pullback.fst (hU.fromSpec) π⟩
    let M := (Scheme.Modules.pullback (pullback.snd (hU.fromSpec) π)).obj E
    ∀ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ),
      P.IsStrictlyGE 0 → P.IsStrictlyLE (b : ℤ) →
      (∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j)) →
      ∀ (n : ℕ) (V : ULift (Fin n) → X.Opens),
        (∀ s : Finset (ULift (Fin n)), s.Nonempty → IsAffineOpen (s.inf V)) →
        (⨆ i, V i) = ⊤ →
        (∃ ψ : P ⟶ TauCeti.AlgebraicGeometry.orderedCechComplex R
          (ι := ULift (Fin n)) V M, QuasiIso ψ) →
        (∀ (A : Type u) [CommRing A] (f : Γ(S, U) →+* A) (i : ℕ),
          Nonempty ((((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ)).obj
            P).homology (i : ℤ) ≃+ Scheme.Modules.Cohomology
              ((Scheme.Modules.pullback
                (pullback.snd (Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec) π)).obj E) i)) ∧
        ∀ (p : PrimeSpectrum Γ(S, U)) (i : ℕ),
          Nonempty ((((ModuleCat.extendScalars.{u, u, u}
            (algebraMap Γ(S, U) p.asIdeal.ResidueField)).mapHomologicalComplex (.up ℤ)).obj
            P).homology (i : ℤ) ≃+ Scheme.Modules.Cohomology
              ((Scheme.Modules.pullback (π.fiberι (hU.fromSpec p))).obj E) i)
:= by
  intro R X M P b hGE hLE hP n V hV hcover hψ
  exact ⟨properFlatAffineCohomologyModelBaseChange_part1 π E hE hEflat U hU P b hGE hLE hP n V hV hcover hψ,
    properFlatAffineCohomologyModelBaseChange_part2 π E hE hEflat U hU P b hGE hLE hP n V hV hcover hψ⟩

end HodgeAtoms

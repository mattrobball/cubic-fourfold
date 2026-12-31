module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.field_linear_forms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.local_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.iso_of_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- A point of projective space over a field, defined over that field, comes from homogeneous
coordinates generating the unit ideal. -/
theorem projectiveCoordinatePoint_of_field_point
    {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {ι : Type} [Fintype ι]
    (p : Spec (CommRingCat.of K) ⟶
      ProjectiveSpace.{0, 0} ι (Spec (CommRingCat.of R)))
    (hp : p ≫ ProjectiveSpace.toBase ι (Spec (CommRingCat.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    ∃ (x : ι → K) (hx : Ideal.span (Set.range x) = ⊤),
      p = projectiveCoordinatePoint (R := R) x hx := by
  classical
  obtain ⟨s, hs, hloc⟩ :=
    HodgeAtoms.projective_local_coordinates (R := R) (A := K) (ι := ι) p hp
  have hex : ∃ r : s, (r : K) ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : Ideal.span s = (⊥ : Ideal K) := by
      rw [eq_bot_iff, Ideal.span_le]
      intro a ha
      exact h ⟨a, ha⟩
    have htopbot : (⊤ : Ideal K) = (⊥ : Ideal K) := by rw [← hs, hzero]
    have hmem : (1 : K) ∈ (⊥ : Ideal K) := by
      rw [← htopbot]
      trivial
    exact one_ne_zero (Ideal.mem_bot.mp hmem)
  obtain ⟨r, hr⟩ := hex
  obtain ⟨x, hx, hmap⟩ := hloc r
  let B := Localization.Away r.val
  let alg : K →+* B := algebraMap K B
  have hru : IsUnit r.val := isUnit_iff_ne_zero.mpr hr
  let ψ : B →+* K := IsLocalization.Away.lift (x := r.val) (g := RingHom.id K) hru
  have hψ_left : ψ.comp (algebraMap K B) = RingHom.id K := by
    simpa [ψ] using IsLocalization.Away.lift_comp (x := r.val) (g := RingHom.id K) hru
  have hψ_right : (algebraMap K B).comp ψ = RingHom.id B := by
    refine IsLocalization.ringHom_ext (Submonoid.powers r.val) ?_
    rw [RingHom.comp_assoc, hψ_left]
    rfl
  let ψA : B →ₐ[R] K :=
    { toRingHom := ψ
      commutes' := fun c => by
        have hB : algebraMap R B c = algebraMap K B (algebraMap R K c) :=
          (IsScalarTower.algebraMap_apply R K B c).symm
        rw [hB]
        exact RingHom.congr_fun hψ_left (algebraMap R K c) }
  have hcat1 : (CommRingCat.ofHom (algebraMap K B)) ≫ (CommRingCat.ofHom ψ) =
      (𝟙 (CommRingCat.of K)) := by
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact RingHom.congr_fun hψ_left c
  have hspec1 : Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K B)) =
      (𝟙 (Spec (CommRingCat.of K)) : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) := by
    rw [← Spec.map_comp, hcat1, Spec.map_id]
  have hp_eq : p = Spec.map (CommRingCat.ofHom ψ) ≫
      projectiveCoordinatePoint (R := R) x hx := by
    calc
      p = (𝟙 (Spec (CommRingCat.of K))) ≫ p := (Category.id_comp _).symm
      _ = (Spec.map (CommRingCat.ofHom ψ) ≫
            Spec.map (CommRingCat.ofHom (algebraMap K B))) ≫ p := by rw [hspec1]
      _ = Spec.map (CommRingCat.ofHom ψ) ≫
            (Spec.map (CommRingCat.ofHom (algebraMap K B)) ≫ p) := by
              rw [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom ψ) ≫
            projectiveCoordinatePoint (R := R) x hx := by rw [hmap]
  have hx' : Ideal.span (Set.range fun i => ψA (x i)) = ⊤ :=
    ideal_span_range_algHom_eq_top (R := R) ψA hx
  refine ⟨fun i => ψA (x i), hx', ?_⟩
  rw [hp_eq]
  simpa [ψA] using
    projectiveCoordinatePoint_map (R := R) ψA x hx hx'

/-- The field-level linear forms property obtained from a fibre isomorphism and its twist. -/
theorem linear_forms_of_fibreIso
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (hf : f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (K : Type) [Field K] [Algebra ℂ K] [Algebra A K] [IsScalarTower ℂ A K]
    (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K))
    (he : e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
      pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap A K))))
    (hTwist : Nonempty
      ((Scheme.Modules.pullback
          (e.inv ≫ pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≫ f ≫
            (standardProjectiveComparison 5).inv)).obj
        (standardProjectiveO1 5).2.obj ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)) :
    ∃ α β : Fin 6 → K,
      ∀ (B : Type) [CommRing B] [Algebra K B] [Algebra ℂ B] [IsScalarTower ℂ K B]
        (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤),
        let w : Fin 6 → B := fun k =>
          v 0 * algebraMap K B (α k) + v 1 * algebraMap K B (β k)
        Ideal.span (Set.range w) = ⊤ ∧
          (∀ hw : Ideal.span (Set.range w) = ⊤,
            projectiveCoordinatePoint (R := K) v hv ≫
                (projectiveSpaceProjIso (Fin 2) K).inv ≫
                (e.inv ≫ pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≫ f) =
              projectiveCoordinatePoint (R := ℂ) w hw) := by
  classical
  let t := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let h' : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ P5 :=
    e.inv ≫ pullback.fst π t ≫ f
  have hOver : h' ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
    have h1 : e.inv ≫ pullback.snd π t =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by
      calc
        e.inv ≫ pullback.snd π t =
            e.inv ≫ (e.hom ≫ Proj.toSpecCoeff
              (MvPolynomial.homogeneousSubmodule (Fin 2) K)) := by rw [he]
        _ = (e.inv ≫ e.hom) ≫ Proj.toSpecCoeff
              (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by rw [Category.assoc]
        _ = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by
              rw [Iso.inv_hom_id, Category.id_comp]
    calc
      h' ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
          = e.inv ≫ (pullback.fst π t ≫
              (f ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))) := by
                dsimp only [h']
                simp only [Category.assoc]
      _ = e.inv ≫ (pullback.fst π t ≫
            (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))) := by rw [hf]
      _ = e.inv ≫ ((pullback.fst π t ≫ π) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) := by
                simp only [Category.assoc]
      _ = e.inv ≫ ((pullback.snd π t ≫ t) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) := by
                rw [pullback.condition]
      _ = e.inv ≫ pullback.snd π t ≫
            (t ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) := by
                simp only [Category.assoc]
      _ = e.inv ≫ pullback.snd π t ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
                congr 1
                dsimp only [t]
                rw [← Spec.map_comp]
                have hring : (CommRingCat.ofHom (algebraMap ℂ A)) ≫
                    (CommRingCat.ofHom (algebraMap A K)) =
                    CommRingCat.ofHom (algebraMap ℂ K) := by
                  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
                  exact (IsScalarTower.algebraMap_apply ℂ A K c).symm
                rw [hring]
      _ = Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
                rw [← Category.assoc, h1]
  have hTwist' : Nonempty
      ((Scheme.Modules.pullback (h' ≫ (standardProjectiveComparison 5).inv)).obj
        (standardProjectiveO1 5).2.obj ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) := by
    simpa [h'] using hTwist
  obtain ⟨α, β, hαβ⟩ := field_linear_forms K h' hOver hTwist'
  refine ⟨α, β, ?_⟩
  intro B _ _ _ _ v hv
  have h := hαβ B v hv
  simpa [h', t] using h

/-- A point of `C` over a field, read through a fibre isomorphism, is given in projective
coordinates by the linear forms from the fibre. -/
theorem field_point_fibre_formula
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (K : Type) [Field K] [Algebra ℂ K] [Algebra A K] [IsScalarTower ℂ A K]
    (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K))
    (he : e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
      pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap A K))))
    (h' : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ P5)
    (hh' : e.hom ≫ h' =
      pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≫ f)
    (α β : Fin 6 → K)
    (hlinK : ∀ (v : Fin 2 → K) (hv : Ideal.span (Set.range v) = ⊤),
      Ideal.span (Set.range fun k => v 0 * α k + v 1 * β k) = ⊤ ∧
        ∀ (hw : Ideal.span (Set.range fun k => v 0 * α k + v 1 * β k) = ⊤),
          projectiveCoordinatePoint (R := K) v hv ≫
              (projectiveSpaceProjIso (Fin 2) K).inv ≫ h' =
            projectiveCoordinatePoint (R := ℂ)
              (fun k => v 0 * α k + v 1 * β k) hw)
    (k : Spec (CommRingCat.of K) ⟶ C)
    (hk : k ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A K))) :
    ∃ (v : Fin 2 → K) (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun l => v 0 * α l + v 1 * β l) = ⊤),
      k ≫ f = projectiveCoordinatePoint (R := ℂ)
        (fun l => v 0 * α l + v 1 * β l) hw := by
  classical
  let t := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let T := projectiveSpaceProjIso (Fin 2) K
  let r : Spec (CommRingCat.of K) ⟶ pullback π t :=
    pullback.lift k (𝟙 (Spec (CommRingCat.of K))) (by
      simpa [t] using hk)
  have hr_fst : r ≫ pullback.fst π t = k := pullback.lift_fst _ _ _
  have hr_snd : r ≫ pullback.snd π t = 𝟙 (Spec (CommRingCat.of K)) :=
    pullback.lift_snd _ _ _
  let p : Spec (CommRingCat.of K) ⟶ P1 K := r ≫ e.hom ≫ T.hom
  have hp : p ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    calc
      p ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K))
          = r ≫ e.hom ≫ (T.hom ≫
              ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K))) := by
                dsimp only [p]
                simp only [Category.assoc]
      _ = r ≫ e.hom ≫ Proj.projToSpec (Fin 2) K := by
            rw [projectiveSpaceProjIso_hom_toBase (Fin 2) K]
      _ = r ≫ e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) := by
            congr 1
            simp [Proj.projToSpec, Proj.toSpecCoeff_def]
      _ = r ≫ pullback.snd π t := by rw [he]
      _ = 𝟙 (Spec (CommRingCat.of K)) := hr_snd
      _ = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
            simp
  obtain ⟨v, hv, hpv⟩ :=
    projectiveCoordinatePoint_of_field_point (R := K) (ι := Fin 2) p hp
  have hre : r ≫ e.hom = p ≫ T.inv := by
    dsimp only [p]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨hw, hpt⟩ := hlinK v hv
  refine ⟨v, hv, hw, ?_⟩
  calc
    k ≫ f = (r ≫ pullback.fst π t) ≫ f := by rw [hr_fst]
    _ = r ≫ (e.hom ≫ h') := by rw [Category.assoc, ← hh']
    _ = (r ≫ e.hom) ≫ h' := by rw [Category.assoc]
    _ = (p ≫ T.inv) ≫ h' := by rw [hre]
    _ = (projectiveCoordinatePoint (R := K) v hv ≫ T.inv) ≫ h' := by rw [hpv]
    _ = projectiveCoordinatePoint (R := K) v hv ≫ T.inv ≫ h' := by rw [Category.assoc]
    _ = projectiveCoordinatePoint (R := ℂ)
          (fun l => v 0 * α l + v 1 * β l) hw := by simpa [T] using hpt hw

/-- The minors of the two evaluation coordinate vectors are nonzero at every field point. -/
theorem field_fibre_minor_ne_zero
    {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    (π : C ⟶ Spec (CommRingCat.of A)) (f : C ⟶ P5)
    (K : Type) [Field K] [Algebra ℂ K] [Algebra A K] [IsScalarTower ℂ A K]
    (e : pullback π (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K))
    (he : e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
      pullback.snd π (Spec.map (CommRingCat.ofHom (algebraMap A K))))
    (h' : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ P5)
    (hh' : e.hom ≫ h' =
      pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≫ f)
    (α β : Fin 6 → K)
    (hlinK : ∀ (v : Fin 2 → K) (hv : Ideal.span (Set.range v) = ⊤),
      Ideal.span (Set.range fun k => v 0 * α k + v 1 * β k) = ⊤ ∧
        ∀ (hw : Ideal.span (Set.range fun k => v 0 * α k + v 1 * β k) = ⊤),
          projectiveCoordinatePoint (R := K) v hv ≫
              (projectiveSpaceProjIso (Fin 2) K).inv ≫ h' =
            projectiveCoordinatePoint (R := ℂ)
              (fun k => v 0 * α k + v 1 * β k) hw)
    (σ₀ σ₁ : Spec (CommRingCat.of A) ⟶ C)
    (h₀ : σ₀ ≫ π = 𝟙 (Spec (CommRingCat.of A)))
    (h₁ : σ₁ ≫ π = 𝟙 (Spec (CommRingCat.of A)))
    (x y : Fin 6 → A) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤)
    (hσx : σ₀ ≫ f = projectiveCoordinatePoint (R := ℂ) x hx)
    (hσy : σ₁ ≫ f = projectiveCoordinatePoint (R := ℂ) y hy)
    (i j : Fin 6) (hxi : x i = 1)
    (d : Aˣ) (hd : (d : A) = y j - x j * y i) :
    α i * β j - α j * β i ≠ 0 := by
  classical
  let t := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let xK : Fin 6 → K := fun k => algebraMap A K (x k)
  let yK : Fin 6 → K := fun k => algebraMap A K (y k)
  have hxK : Ideal.span (Set.range xK) = ⊤ := by
    simpa [xK] using ideal_span_range_algHom_eq_top (R := ℂ)
      (IsScalarTower.toAlgHom ℂ A K) hx
  have hyK : Ideal.span (Set.range yK) = ⊤ := by
    simpa [yK] using ideal_span_range_algHom_eq_top (R := ℂ)
      (IsScalarTower.toAlgHom ℂ A K) hy
  have hσx_base : t ≫ σ₀ ≫ f =
      projectiveCoordinatePoint (R := ℂ) xK hxK := by
    rw [hσx]
    dsimp only [t, xK]
    simpa using projectiveCoordinatePoint_map (R := ℂ)
      (IsScalarTower.toAlgHom ℂ A K) x hx hxK
  have hσy_base : t ≫ σ₁ ≫ f =
      projectiveCoordinatePoint (R := ℂ) yK hyK := by
    rw [hσy]
    dsimp only [t, yK]
    simpa using projectiveCoordinatePoint_map (R := ℂ)
      (IsScalarTower.toAlgHom ℂ A K) y hy hyK
  have htx : (t ≫ σ₀) ≫ π = t := by
    rw [Category.assoc, h₀, Category.comp_id]
  have hty : (t ≫ σ₁) ≫ π = t := by
    rw [Category.assoc, h₁, Category.comp_id]
  obtain ⟨v, hv, hwv, hptx⟩ :=
    field_point_fibre_formula π f K e he h' hh' α β hlinK (t ≫ σ₀) htx
  obtain ⟨v', hv', hwv', hpty⟩ :=
    field_point_fibre_formula π f K e he h' hh' α β hlinK (t ≫ σ₁) hty
  have hpx : projectiveCoordinatePoint (R := ℂ) xK hxK =
      projectiveCoordinatePoint (R := ℂ)
        (fun l => v 0 * α l + v 1 * β l) hwv :=
    hσx_base.symm.trans (by simpa only [Category.assoc] using hptx)
  have hpy : projectiveCoordinatePoint (R := ℂ) yK hyK =
      projectiveCoordinatePoint (R := ℂ)
        (fun l => v' 0 * α l + v' 1 * β l) hwv' :=
    hσy_base.symm.trans (by simpa only [Category.assoc] using hpty)
  obtain ⟨ux, hux⟩ :=
    projective_coordinate_proportional (R := ℂ)
      (fun l => v 0 * α l + v 1 * β l) xK hwv hxK hpx.symm
  obtain ⟨uy, huy⟩ :=
    projective_coordinate_proportional (R := ℂ)
      (fun l => v' 0 * α l + v' 1 * β l) yK hwv' hyK hpy.symm
  have hLHS : xK i * yK j - xK j * yK i = algebraMap A K (d : A) := by
    have hdmap : algebraMap A K (d : A) = algebraMap A K (y j - x j * y i) := by rw [hd]
    calc
      xK i * yK j - xK j * yK i =
          algebraMap A K (x i) * algebraMap A K (y j) -
            algebraMap A K (x j) * algebraMap A K (y i) := rfl
      _ = algebraMap A K (x i * y j - x j * y i) := by
            rw [map_sub, map_mul, map_mul]
      _ = algebraMap A K (y j - x j * y i) := by rw [hxi]; simp
      _ = algebraMap A K (d : A) := hdmap.symm
  have hLHSne : xK i * yK j - xK j * yK i ≠ 0 := by
    rw [hLHS]
    have hdu : IsUnit (algebraMap A K (d : A)) :=
      d.isUnit.map (algebraMap A K).toMonoidHom
    obtain ⟨u, hu⟩ := hdu
    rw [← hu]
    exact u.ne_zero
  have hprod : xK i * yK j - xK j * yK i =
      ((ux : K) * (uy : K)) * (v 0 * v' 1 - v 1 * v' 0) *
        (α i * β j - α j * β i) := by
    rw [hux i, hux j, huy i, huy j]
    ring
  intro hdet
  apply hLHSne
  rw [hprod, hdet, mul_zero]

end HodgeAtoms

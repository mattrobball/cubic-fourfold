module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_scaling

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine

namespace HodgeAtoms

universe u

/-- Two ring maps into the global functions of `Z` which induce the same morphism from `Z`
to the spectrum are equal. -/
theorem ringHom_eq_of_toSpecΓ_comp_specMap {Z : Scheme.{u}} {B : CommRingCat.{u}}
    (a b : B ⟶ Γ(Z, ⊤)) (h : Z.toSpecΓ ≫ Spec.map a = Z.toSpecΓ ≫ Spec.map b) :
    a = b := by
  have h' := congrArg (fun k : Z ⟶ Spec B => (Scheme.ΓSpecIso B).inv ≫ k.appTop) h
  simpa only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id] using h'

variable (R : Type u) [CommRing R]

/-- Pulling a chart point of the projective line back along a morphism of schemes pulls back
its coefficient map and its coordinate. -/
theorem comp_toSpecΓ_polynomialPoint {Z W : Scheme.{u}} (a : Z ⟶ W) (φ : R →+* Γ(W, ⊤))
    (i : Fin 2) (c : Γ(W, ⊤)) :
    a ≫ W.toSpecΓ ≫ polynomialPoint R φ i c =
      Z.toSpecΓ ≫ polynomialPoint R (a.appTop.hom.comp φ) i (a.appTop c) := by
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
    ← SpecMap_polynomialPoint R φ a.appTop.hom i c]
  rfl

/-- If a point of one chart of the projective line with coordinate `c` is also the point of the
other chart with coordinate `d`, then `c * d = 1`. -/
theorem mul_eq_one_of_toSpecΓ_polynomialPoint_eq {Z : Scheme.{u}} (φ : R →+* Γ(Z, ⊤))
    {i j : Fin 2} (hij : i ≠ j) (c d : Γ(Z, ⊤))
    (h : Z.toSpecΓ ≫ polynomialPoint R φ i c = Z.toSpecΓ ≫ polynomialPoint R φ j d) :
    c * d = 1 := by
  have hb : ∀ z : Z, z ∈ Z.basicOpen c := by
    intro z
    rw [← Scheme.toSpecΓ_preimage_basicOpen]
    change c ∉ (Z.toSpecΓ z).asIdeal
    rw [← polynomialPoint_mem_range_polynomialChartι_iff_of_ne R φ hij c (Z.toSpecΓ z),
      ← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    exact polynomialPoint_mem_range_polynomialChartι R φ j d _
  have hc : IsUnit c :=
    RingedSpace.isUnit_of_isUnit_germ Z.toRingedSpace ⊤ c fun z hz =>
      (Z.mem_basicOpen c z hz).mp (hb z)
  obtain ⟨v, hv⟩ := hc
  have hrev : i.rev = j := by
    rw [Ne, Fin.ext_iff] at hij
    exact Fin.ext (by rw [Fin.val_rev]; omega)
  have h1 : polynomialPoint R φ i c = polynomialPoint R φ j ((v⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)) := by
    rw [← hrev]
    exact polynomialPoint_rev_of_mul_eq_one R φ i (by rw [← hv, Units.mul_inv])
  rw [h1, polynomialPoint_def, polynomialPoint_def, ← Category.assoc, ← Category.assoc,
    cancel_mono] at h
  have h2 := ringHom_eq_of_toSpecΓ_comp_specMap _ _ h
  have h3 := congrArg (fun k : CommRingCat.of R[X] ⟶ Γ(Z, ⊤) => k.hom Polynomial.X) h2
  have h4 : ((v⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)) = d := by
    simpa using h3
  rw [← h4, ← hv, Units.mul_inv]

/-- The points with coordinate zero in one chart of the projective line make up exactly the
complement of the other chart. -/
theorem range_polynomialPoint_zero {i j : Fin 2} (hij : i ≠ j) :
    Set.range (polynomialPoint R (RingHom.id R) i 0) =
      (Set.range (polynomialChartι R j))ᶜ := by
  have hmem : ∀ q : Spec (.of R[X]),
      polynomialChartι R i q ∈ Set.range (polynomialChartι R j) ↔
        (Polynomial.X : R[X]) ∉ q.asIdeal := by
    intro q
    rw [← polynomialPoint_X (R := R) i]
    exact polynomialPoint_mem_range_polynomialChartι_iff_of_ne R _ hij _ q
  have h0 : Polynomial.eval₂RingHom (RingHom.id R) (0 : R) = Polynomial.evalRingHom 0 := by
    ext <;> simp
  have hz : polynomialPoint R (RingHom.id R) i 0 =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) ≫ polynomialChartι R i := by
    rw [polynomialPoint_def, h0]
  have hcover : ∀ x : projectiveLine R,
      x ∈ Set.range (polynomialChartι R i) ∨ x ∈ Set.range (polynomialChartι R j) := by
    intro x
    have hx : x ∈ Set.range (polynomialChartι R 0) ∪ Set.range (polynomialChartι R 1) := by
      rw [range_polynomialChartι_union_range_polynomialChartι]
      trivial
    have hij' : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
      rw [Ne, Fin.ext_iff] at hij
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · exact hx.symm
  rw [hz]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rw [Set.mem_compl_iff, Scheme.Hom.comp_apply, hmem, not_not]
    change Polynomial.evalRingHom (0 : R) Polynomial.X ∈ p.asIdeal
    simp
  · intro hx
    obtain ⟨q, rfl⟩ := (hcover x).resolve_right hx
    rw [Set.mem_compl_iff, hmem, not_not] at hx
    refine ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) q, ?_⟩
    rw [Scheme.Hom.comp_apply]
    congr 1
    apply PrimeSpectrum.ext
    ext f
    change Polynomial.C (Polynomial.evalRingHom (0 : R) f) ∈ q.asIdeal ↔ f ∈ q.asIdeal
    have hd : (Polynomial.X : R[X]) ∣ f - Polynomial.C (Polynomial.evalRingHom (0 : R) f) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coe_evalRingHom, Polynomial.coeff_zero_eq_eval_zero, sub_self]
    have hsub : f - Polynomial.C (Polynomial.evalRingHom (0 : R) f) ∈ q.asIdeal :=
      q.asIdeal.mem_of_dvd hd hx
    constructor
    · intro h
      simpa using q.asIdeal.add_mem hsub h
    · intro h
      simpa using q.asIdeal.sub_mem h hsub

/-- The affine line over `Y` is the chart of the projective line over `Y`: it is the preimage
of the polynomial chart, and on points it takes the coordinate of the affine line to the
coordinate of the chart. -/
theorem exists_affineLine_chart {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R)) (i : Fin 2) :
    ∃ j : AffineSpace PUnit.{u+1} Y ⟶ pullback (projectiveLine R ↘ Spec (.of R)) y,
      IsOpenImmersion j ∧
      j ≫ pullback.snd (projectiveLine R ↘ Spec (.of R)) y = AffineSpace PUnit.{u+1} Y ↘ Y ∧
      Set.range j = pullback.fst (projectiveLine R ↘ Spec (.of R)) y ⁻¹'
        Set.range (polynomialChartι R i) ∧
      ∀ φ : R →+* Γ(AffineSpace PUnit.{u+1} Y, ⊤),
        (AffineSpace PUnit.{u+1} Y).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) =
          (AffineSpace PUnit.{u+1} Y ↘ Y) ≫ y →
        j ≫ pullback.fst (projectiveLine R ↘ Spec (.of R)) y =
          (AffineSpace PUnit.{u+1} Y).toSpecΓ ≫
            polynomialPoint R φ i (AffineSpace.coord Y PUnit.unit) := by
  set A : Scheme.{u} := AffineSpace PUnit.{u+1} Y with hA
  set v : A ⟶ Y := AffineSpace PUnit.{u+1} Y ↘ Y with hv
  set c : Γ(A, ⊤) := AffineSpace.coord Y PUnit.unit with hc
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : R →+* Γ(A, ⊤),
      A.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₀) = v ≫ y :=
    ⟨_, (eq_toSpecΓ_comp_specMap_appTop (v ≫ y)).symm⟩
  set l : A ⟶ Spec (.of R[X]) :=
    A.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom φ₀ c)) with hl
  have hpoint : ∀ {T : Scheme.{u}} (a : T ⟶ A),
      a ≫ l = T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (a.appTop.hom.comp φ₀) (a.appTop c))) := by
    intro T a
    rw [hl, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
    congr 2
    ext r
    · simp
    · simp
  have hring : ∀ {T : Scheme.{u}} (f : T ⟶ Spec (.of R[X])),
      ∃ g : R[X] →+* Γ(T, ⊤), f = T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g) :=
    fun f => ⟨_, eq_toSpecΓ_comp_specMap_appTop f⟩
  have hlC : l ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) = v ≫ y := by
    rw [hl, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hφ₀]
    congr 3
    ext r
    simp
  have hsq : IsPullback l v (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))) y := by
    refine IsPullback.mk' hlC (fun T a b h1 h2 => ?_) (fun T a b hab => ?_)
    · apply AffineSpace.hom_ext
      · exact h2
      · intro _
        rw [hpoint, hpoint] at h1
        have h3 := ringHom_eq_of_toSpecΓ_comp_specMap _ _ h1
        have h4 := congrArg (fun k : CommRingCat.of R[X] ⟶ Γ(T, ⊤) => k.hom Polynomial.X) h3
        simpa [hc] using h4
    · obtain ⟨g, hg⟩ := hring a
      let m : T ⟶ A := AffineSpace.homOfVector b (fun _ => g Polynomial.X)
      have hmv : m ≫ v = b := AffineSpace.homOfVector_over _ _
      have hmc : m.appTop c = g Polynomial.X := AffineSpace.homOfVector_appTop_coord _ _ _
      refine ⟨m, ?_, hmv⟩
      have hC : m.appTop.hom.comp φ₀ = g.comp Polynomial.C := by
        have h1 : T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (m.appTop.hom.comp φ₀)) =
            T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (g.comp Polynomial.C)) := by
          have h2 : T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (m.appTop.hom.comp φ₀)) =
              m ≫ v ≫ y := by
            rw [← hφ₀, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
              ← Spec.map_comp]
            rfl
          rw [h2, ← Category.assoc, hmv, ← hab, hg, Category.assoc, ← Spec.map_comp,
            ← CommRingCat.ofHom_comp]
        exact congrArg CommRingCat.Hom.hom (ringHom_eq_of_toSpecΓ_comp_specMap _ _ h1)
      have hgg : Polynomial.eval₂RingHom (m.appTop.hom.comp φ₀) (m.appTop c) = g := by
        rw [hC, hmc]
        ext r
        · simp
        · simp
      rw [hpoint, hgg, ← hg]
  have hover : ∀ φ : R →+* Γ(A, ⊤), A.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = v ≫ y →
      φ = φ₀ := fun φ h => congrArg CommRingCat.Hom.hom
    (ringHom_eq_of_toSpecΓ_comp_specMap (CommRingCat.ofHom φ) (CommRingCat.ofHom φ₀)
      (h.trans hφ₀.symm))
  have hchart : polynomialChartι R i ≫ (projectiveLine R ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])) := by
    rw [polynomialChartι_over, Polynomial.algebraMap_eq]
  have hcond : (l ≫ polynomialChartι R i) ≫ (projectiveLine R ↘ Spec (.of R)) = v ≫ y := by
    rw [Category.assoc, hchart, hlC]
  set j : A ⟶ pullback (projectiveLine R ↘ Spec (.of R)) y :=
    pullback.lift (l ≫ polynomialChartι R i) v hcond with hj
  have hj1 : j ≫ pullback.fst (projectiveLine R ↘ Spec (.of R)) y =
      l ≫ polynomialChartι R i := pullback.lift_fst _ _ _
  have hj2 : j ≫ pullback.snd (projectiveLine R ↘ Spec (.of R)) y = v := pullback.lift_snd _ _ _
  have hbig : IsPullback j l (pullback.fst (projectiveLine R ↘ Spec (.of R)) y)
      (polynomialChartι R i) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd (projectiveLine R ↘ Spec (.of R)) y)
      (v₁₃ := y) (h₂₂ := projectiveLine R ↘ Spec (.of R)) ?_ hj1
      (IsPullback.of_hasPullback (projectiveLine R ↘ Spec (.of R)) y).flip
    rw [hj2, hchart]
    exact hsq.flip
  have hjeq : j = hbig.isoPullback.hom ≫ pullback.fst
      (pullback.fst (projectiveLine R ↘ Spec (.of R)) y) (polynomialChartι R i) :=
    hbig.isoPullback_hom_fst.symm
  refine ⟨j, ?_, hj2, ?_, fun φ hφ => ?_⟩
  · rw [hjeq]
    infer_instance
  · rw [← Scheme.Pullback.range_fst]
    conv_lhs => rw [hjeq]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨hbig.isoPullback.hom a, by rw [Scheme.Hom.comp_apply]⟩
    · rintro ⟨b, rfl⟩
      refine ⟨hbig.isoPullback.inv b, ?_⟩
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
  · rw [hj1, hover φ hφ, hl, Category.assoc, polynomialPoint_def]

end HodgeAtoms

end

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_exists_frame.frame_action_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_exists_frame.fiber_eq_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_exists_frame.smooth_morphism_exists_etale_fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- For a smooth cubic fourfold and complementary dimensions `a + b = 4`, some pair of
complementary projective subspaces has a smooth zero-dimensional line-incidence scheme. -/
@[blueprint "incidence_kleiman_smooth_exists_frame"]
theorem incidence_kleiman_smooth_exists_frame
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom)
    (a b : ℕ) (hab : a + b = 4) :
    ∃ (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ),
      LinearIndependent ℂ (Sum.elim M.row N.row) ∧
        AlgebraicGeometry.SmoothOfRelativeDimension 0
          (((incidenceZeroIdeal a b F hhom M N).subschemeι) ≫
            (CategoryTheory.Limits.pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom)) := by
  classical
  -- Step 1: Instantiate `line_space` on `V = Fin 6 → ℂ` with the standard basis.
  let V : Type := Fin 6 → ℂ
  have hV : Module.finrank ℂ V = 6 := by
    dsimp [V]
    rw [Module.finrank_pi_fintype]
    simp
  let bV : Module.Basis (Fin 6) ℂ V := Pi.basisFun ℂ (Fin 6)
  let eSym := SymmetricAlgebra.equivMvPolynomial bV.dualBasis
  let Fsym := eSym.symm F
  have hFsym : Fsym ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule
      ℂ (Module.Dual ℂ V) 3 := by
    rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff
      ℂ (Module.Dual ℂ V) (b := bV.dualBasis) 3 Fsym]
    simpa [Fsym, eSym] using (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
  have hFpoly : F = eSym Fsym := by simp [Fsym]
  have hFsym0 : Fsym ≠ 0 := by
    intro hzero
    apply hF
    simp [hFpoly, hzero]
  let X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)) :=
    («def.cubic_fourfold» F hF hhom hSmooth).2.1
  have hline := HodgeAtoms.line_space hV Fsym hFsym hFsym0 bV F hFpoly hF hhom hSmooth X rfl
  rcases hline with ⟨_, _, _j, I, _hj, _hinc, hcoordI, hIsmooth⟩
  -- Abbreviations matching `line_space` and `incidence_frame_action_smooth`.
  let e : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin 6 :=
    finSumFinEquiv.trans (finCongr (by omega))
  let detPoly6 : MvPolynomial (Fin 6 × Fin 6) ℂ :=
    (Matrix.of fun (i j : Fin 6) =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin 6 × Fin 6) ℂ)).det
  let R_GL6 := Localization.Away detPoly6
  let GL6 : Scheme.{0} := Spec (CommRingCat.of R_GL6)
  let toSpecGL6 : GL6 ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ R_GL6))
  let Pab : Scheme.{0} :=
    pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  let toSpecPab : Pab ⟶ Spec (CommRingCat.of ℂ) :=
    pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
      (standardProjectiveO1 a).1.hom
  let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
  let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
    ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
  let Prod5 : Scheme.{0} := pullback toBaseP5 toBaseP5
  let diag5 : P5 ⟶ Prod5 := pullback.diagonal toBaseP5
  let Uopen5 : Prod5.Opens := ⟨(Set.range diag5)ᶜ,
    isOpen_compl_iff.mpr diag5.isClosedEmbedding.isClosed_range⟩
  let Inc : Scheme.{0} := Uopen5.toScheme
  let openImm5 : Inc ⟶ Prod5 := Uopen5.ι
  let structureInc : Inc ⟶ Spec (CommRingCat.of ℂ) :=
    openImm5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5
  -- Step 2: Obtain the smooth GL₆-action morphism Φ : GL₆ × (P^a × P^b) → Inc.
  obtain ⟨Φ, hΦ_base, hΦ_smooth, hΦ_action⟩ := incidence_frame_action_smooth 6 a b (by omega)
  -- Step 3: Verify GL₆ is integral and smooth of relative dimension 36 over Spec ℂ.
  have hdet_ne : detPoly6 ≠ 0 := by
    intro hzero
    have hev : MvPolynomial.eval (fun p : Fin 6 × Fin 6 => (1 : Matrix (Fin 6) (Fin 6) ℂ) p.1 p.2)
        detPoly6 = 1 := by
      have hmap := RingHom.map_det
        (MvPolynomial.eval (fun p : Fin 6 × Fin 6 => (1 : Matrix (Fin 6) (Fin 6) ℂ) p.1 p.2))
        (Matrix.of fun (i j : Fin 6) =>
          (MvPolynomial.X (i, j) : MvPolynomial (Fin 6 × Fin 6) ℂ))
      rw [show detPoly6 = _ from rfl, hmap]
      have hmat :
          (MvPolynomial.eval (fun p : Fin 6 × Fin 6 => (1 : Matrix (Fin 6) (Fin 6) ℂ) p.1 p.2)).mapMatrix
            (Matrix.of fun (i j : Fin 6) =>
              (MvPolynomial.X (i, j) : MvPolynomial (Fin 6 × Fin 6) ℂ)) = 1 := by
        ext i j
        simp
      rw [hmat, Matrix.det_one]
    rw [hzero, map_zero] at hev
    exact zero_ne_one hev
  have : IsDomain R_GL6 := Localization.Away.isDomain hdet_ne
  have : IsIntegral GL6 := inferInstance
  have hGL6_std : RingHom.IsStandardSmoothOfRelativeDimension 36 (algebraMap ℂ R_GL6) := by
    have : Algebra.IsStandardSmoothOfRelativeDimension 36 ℂ (MvPolynomial (Fin 6 × Fin 6) ℂ) := by
      have hmv := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial
        (R := ℂ) (ι := Fin 6 × Fin 6)
      simpa using hmv
    have : Algebra.IsStandardSmoothOfRelativeDimension 0
        (MvPolynomial (Fin 6 × Fin 6) ℂ) R_GL6 :=
      Algebra.IsStandardSmoothOfRelativeDimension.localization_away detPoly6
    have h3 : Algebra.IsStandardSmoothOfRelativeDimension (0 + 36) ℂ R_GL6 :=
      Algebra.IsStandardSmoothOfRelativeDimension.trans (n := 36) (m := 0)
        (R := ℂ) (S := MvPolynomial (Fin 6 × Fin 6) ℂ) (T := R_GL6)
    have h4 : Algebra.IsStandardSmoothOfRelativeDimension 36 ℂ R_GL6 := by
      simpa using h3
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 36)).mpr h4
  have : SmoothOfRelativeDimension 36 toSpecGL6 := by
    refine ⟨fun x => ⟨⊤, isAffineOpen_top _, ⊤, isAffineOpen_top _, trivial, le_top, ?_⟩⟩
    have happ :
        (toSpecGL6.appLE ⊤ ⊤ le_top).hom =
          ((Scheme.ΓSpecIso (CommRingCat.of R_GL6)).inv.hom.comp (algebraMap ℂ R_GL6)).comp
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom := by
      have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ R_GL6))
      have htop : toSpecGL6.appLE ⊤ ⊤ le_top = toSpecGL6.appTop := by
        simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rw [htop]
      have heq : toSpecGL6.appTop =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
            CommRingCat.ofHom (algebraMap ℂ R_GL6) ≫
            (Scheme.ΓSpecIso (CommRingCat.of R_GL6)).inv := by
        rw [← Iso.inv_comp_eq]
        exact hnat.symm
      rw [heq]
      rfl
    rw [happ]
    have hiso := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 36)
    have h1 : RingHom.IsStandardSmoothOfRelativeDimension 36
        ((Scheme.ΓSpecIso (CommRingCat.of R_GL6)).inv.hom.comp (algebraMap ℂ R_GL6)) :=
      hiso.1 _ (RingEquiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of R_GL6)).inv)) hGL6_std
    exact hiso.2 _ (RingEquiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom)) h1
  -- Step 4: Form the universal incidence family Z_univ = (GL₆ × Pab) ×_Inc I.
  let Zuniv : Scheme.{0} := pullback Φ I.subschemeι
  let π : Zuniv ⟶ GL6 :=
    pullback.fst Φ I.subschemeι ≫ pullback.fst toSpecGL6 toSpecPab
  let pZ : Zuniv ⟶ Spec (CommRingCat.of ℂ) :=
    pullback.snd Φ I.subschemeι ≫ I.subschemeι ≫ structureInc
  have hcomm : π ≫ toSpecGL6 = pZ := by
    dsimp only [π, pZ]
    rw [Category.assoc, ← hΦ_base, ← Category.assoc, pullback.condition, Category.assoc]
  have : SmoothOfRelativeDimension 30 Φ := hΦ_smooth
  have : SmoothOfRelativeDimension 30 (pullback.snd Φ I.subschemeι) := inferInstance
  have : SmoothOfRelativeDimension 6 (I.subschemeι ≫ structureInc) := hIsmooth
  have : SmoothOfRelativeDimension 36 pZ := by
    change SmoothOfRelativeDimension (30 + 6)
      (pullback.snd Φ I.subschemeι ≫ I.subschemeι ≫ structureInc)
    exact AlgebraicGeometry.smoothOfRelativeDimension_comp 30 6
      (pullback.snd Φ I.subschemeι) (I.subschemeι ≫ structureInc)
  have : IsProper toSpecPab := standardProjectivePair_isProper a b
  have : QuasiCompact (pullback.fst toSpecGL6 toSpecPab) := inferInstance
  have : QuasiCompact (pullback.fst Φ I.subschemeι) := inferInstance
  have : QuasiCompact π := inferInstance
  -- Step 5: Apply generic smoothness to π : Zuniv → GL₆.
  obtain ⟨y, hy, hfiber_smooth⟩ :=
    smooth_morphism_exists_etale_fiber 36 pZ toSpecGL6 π hcomm
  -- Step 6: Extract (M, N) from y and verify row linear independence.
  let φy : R_GL6 →+* ℂ :=
    ((Scheme.ΓSpecIso (CommRingCat.of R_GL6)).inv ≫ y.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  let g : Matrix (Fin 6) (Fin 6) ℂ :=
    Matrix.of fun i j =>
      φy (algebraMap (MvPolynomial (Fin 6 × Fin 6) ℂ) R_GL6 (MvPolynomial.X (i, j)))
  let M : Matrix (Fin (a + 1)) (Fin 6) ℂ := Matrix.of fun i j => g (e (Sum.inl i)) j
  let N : Matrix (Fin (b + 1)) (Fin 6) ℂ := Matrix.of fun i j => g (e (Sum.inr i)) j
  have hlin : LinearIndependent ℂ (Sum.elim M.row N.row) := by
    have hdet_unit : IsUnit (φy (algebraMap (MvPolynomial (Fin 6 × Fin 6) ℂ) R_GL6 detPoly6)) :=
      (IsLocalization.Away.algebraMap_isUnit detPoly6).map φy
    have hdet_eq : φy (algebraMap (MvPolynomial (Fin 6 × Fin 6) ℂ) R_GL6 detPoly6) = g.det := by
      let ψ : MvPolynomial (Fin 6 × Fin 6) ℂ →+* ℂ :=
        φy.comp (algebraMap (MvPolynomial (Fin 6 × Fin 6) ℂ) R_GL6)
      change ψ detPoly6 = g.det
      rw [show detPoly6 = _ from rfl, RingHom.map_det ψ]
      congr 1
    have hdet_ne_zero : g.det ≠ 0 := by
      rw [← hdet_eq]
      exact hdet_unit.ne_zero
    have hg_indep : LinearIndependent ℂ g.row := g.linearIndependent_rows_of_det_ne_zero hdet_ne_zero
    have hrow : g.row = (Sum.elim M.row N.row) ∘ ⇑e.symm := by
      funext k j
      dsimp only [Function.comp_apply, Matrix.row_apply]
      cases h : e.symm k with
      | inl i =>
        have hk : e (Sum.inl i) = k := by rw [← h, Equiv.apply_symm_apply]
        simp [M, hk]
      | inr i =>
        have hk : e (Sum.inr i) = k := by rw [← h, Equiv.apply_symm_apply]
        simp [N, hk]
    rw [hrow] at hg_indep
    exact (linearIndependent_equiv e.symm).mp hg_indep
  -- Step 7: Identify pullback π y with (incidenceZeroIdeal a b F hhom M N).subscheme over Spec ℂ.
  let ιy : Pab ⟶ pullback toSpecGL6 toSpecPab :=
    pullback.lift (toSpecPab ≫ y) (𝟙 Pab) (by simp [Category.assoc, hy])
  let φMN : Pab ⟶ Inc := ιy ≫ Φ
  have hI_eq : I.comap φMN = incidenceZeroIdeal a b F hhom M N :=
    incidence_fiber_eq_zero_scheme a b F hhom M N I φMN hcoordI (hΦ_action y hy)
  have hSmoothZero :
      SmoothOfRelativeDimension 0
        (((incidenceZeroIdeal a b F hhom M N).subschemeι) ≫ toSpecPab) := by
    let J : Pab.IdealSheafData := I.comap φMN
    have hJ_ker_le : I.subschemeι.ker ≤ (J.subschemeι ≫ φMN).ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_comp,
        Scheme.IdealSheafData.le_map_iff_comap_le]
      change J ≤ J.subschemeι.ker
      rw [Scheme.IdealSheafData.ker_subschemeι]
    let r : J.subscheme ⟶ I.subscheme :=
      IsClosedImmersion.lift I.subschemeι (J.subschemeι ≫ φMN) hJ_ker_le
    have hr : r ≫ I.subschemeι = J.subschemeι ≫ φMN :=
      IsClosedImmersion.lift_fac I.subschemeι (J.subschemeι ≫ φMN) hJ_ker_le
    let u : J.subscheme ⟶ Zuniv :=
      pullback.lift (J.subschemeι ≫ ιy) r (by simp [Category.assoc, hr, φMN])
    have huπ : u ≫ π = (J.subschemeι ≫ toSpecPab) ≫ y := by
      dsimp only [π, u]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [ιy]
      rw [pullback.lift_fst, ← Category.assoc]
    let fwd : J.subscheme ⟶ pullback π y :=
      pullback.lift u (J.subschemeι ≫ toSpecPab) huπ
    let q : pullback π y ⟶ Pab :=
      pullback.fst π y ≫ pullback.fst Φ I.subschemeι ≫ pullback.snd toSpecGL6 toSpecPab
    have hq_toSpec : q ≫ toSpecPab = pullback.snd π y := by
      dsimp only [q]
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc,
        ← Category.assoc]
      change (pullback.fst π y ≫ π) ≫ toSpecGL6 = pullback.snd π y
      rw [pullback.condition, Category.assoc, hy, Category.comp_id]
    have hq_ιy : q ≫ ιy = pullback.fst π y ≫ pullback.fst Φ I.subschemeι := by
      apply pullback.hom_ext
      · dsimp only [ιy]
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hq_toSpec, ← pullback.condition]
        rfl
      · dsimp only [ιy]
        rw [Category.assoc, pullback.lift_snd, Category.comp_id]
        rfl
    have hq_ker : J.subschemeι.ker ≤ q.ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      change I.comap φMN ≤ q.ker
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp,
        ← Scheme.IdealSheafData.ker_subschemeι I]
      have hfac : (pullback.fst π y ≫ pullback.snd Φ I.subschemeι) ≫ I.subschemeι = q ≫ φMN := by
        dsimp only [φMN]
        rw [← Category.assoc, hq_ιy, Category.assoc, Category.assoc,
          pullback.condition (f := Φ) (g := I.subschemeι)]
      rw [← hfac]
      exact Scheme.Hom.le_ker_comp (pullback.fst π y ≫ pullback.snd Φ I.subschemeι) I.subschemeι
    let bwd : pullback π y ⟶ J.subscheme :=
      IsClosedImmersion.lift J.subschemeι q hq_ker
    have hbwd : bwd ≫ J.subschemeι = q :=
      IsClosedImmersion.lift_fac J.subschemeι q hq_ker
    have hfb : fwd ≫ bwd = 𝟙 J.subscheme := by
      apply (cancel_mono J.subschemeι).1
      rw [Category.assoc, hbwd, Category.id_comp]
      dsimp only [q, fwd, u, ιy]
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc,
        Category.assoc, pullback.lift_snd, Category.comp_id]
    have hbf : bwd ≫ fwd = 𝟙 (pullback π y) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hbwd, hq_ιy]
        · apply (cancel_mono I.subschemeι).1
          rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, hr,
            ← Category.assoc, hbwd]
          dsimp only [φMN]
          rw [← Category.assoc, hq_ιy, Category.assoc, Category.assoc,
            pullback.condition (f := Φ) (g := I.subschemeι)]
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hbwd, hq_toSpec,
          Category.id_comp]
    let isoZ : J.subscheme ≅ pullback π y := ⟨fwd, bwd, hfb, hbf⟩
    have : IsIso isoZ.hom := Iso.isIso_hom isoZ
    have : SmoothOfRelativeDimension 0 isoZ.hom := inferInstance
    have : SmoothOfRelativeDimension 0 (pullback.snd π y) := hfiber_smooth
    have hJ_smooth : SmoothOfRelativeDimension 0 (J.subschemeι ≫ toSpecPab) := by
      have hcomp : SmoothOfRelativeDimension 0 (isoZ.hom ≫ pullback.snd π y) := inferInstance
      have heq : isoZ.hom ≫ pullback.snd π y = J.subschemeι ≫ toSpecPab :=
        pullback.lift_snd _ _ _
      rwa [heq] at hcomp
    have htr : ∀ {K₁ K₂ : Pab.IdealSheafData}, K₁ = K₂ →
        SmoothOfRelativeDimension 0 (K₁.subschemeι ≫ toSpecPab) →
        SmoothOfRelativeDimension 0 (K₂.subschemeι ≫ toSpecPab) := by
      rintro _ _ rfl h; exact h
    exact htr hI_eq hJ_smooth
  exact ⟨M, N, hlin, hSmoothZero⟩

end HodgeAtoms

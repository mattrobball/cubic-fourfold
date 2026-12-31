module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting

public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
  CategoryTheory.Limits MonoidalCategory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

section

attribute [local irreducible] Scheme.IdealSheafData.blowUp

/-- Degreewise generation in the ordinary blowup cohomology splitting: a
degree-`d` class on the blowup is a pullback from the ambient plus exceptional
pushforward terms `j_*(p^ℓ ∪ π^*β_ℓ)`. -/
theorem ordinary_splitting_degreewise_generation
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hDim : hKir.ordinaryAmbientDimension = hKir.ordinaryDivisorDimension + 1) :
    let blX := Nodes.ROOT.nonempty.general_nonrational.blowup X.scheme I
    let YX : Over Base := X.over
    let YZ : Over Base := Over.mk (I.subschemeι ≫ X.over.hom)
    let YB : Over Base := Over.mk (blX.2.1 ≫ X.over.hom)
    let YD : Over Base := Over.mk (blX.2.2.1.subschemeι ≫ YB.hom)
    let φOver : YB ⟶ YX := Over.homMk blX.2.1 rfl
    let jOver : YD ⟶ YB := Over.homMk blX.2.2.1.subschemeι rfl
    let πSch : blX.2.2.1.subscheme ⟶ I.subscheme :=
      blX.2.2.2.2.1.hom ≫ pullback.snd blX.2.1 I.subschemeι
    let πOver : YD ⟶ YZ := Over.homMk πSch (by
      change πSch ≫ (I.subschemeι ≫ X.over.hom) =
        blX.2.2.1.subschemeι ≫ blX.2.1 ≫ X.over.hom
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      simp [πSch, blX, Nodes.ROOT.nonempty.general_nonrational.blowup,
        Scheme.IdealSheafData.exceptionalDivisor])
    let TX := TopCat.of (ComplexPoint YX)
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let TB := TopCat.of (ComplexPoint YB)
    let φTop : TB ⟶ TX := TopCat.ofHom (Point.continuousMap φOver)
    let jTop : TD ⟶ TB := TopCat.ofHom (Point.continuousMap jOver)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let d := hKir.ordinaryDivisorDimension
    let n := hKir.ordinaryAmbientDimension
    letI : SmoothOfRelativeDimension d YD.hom := hKir.ordinaryDivisorSmooth
    letI : SmoothOfRelativeDimension n YB.hom := hKir.ordinaryAmbientSmooth
    letI : T2Space (ComplexPoint YD) := hKir.ordinaryDivisorHausdorff
    letI : T2Space (ComplexPoint YB) := hKir.ordinaryAmbientHausdorff
    letI : SecondCountableTopology (ComplexPoint YD) := hKir.ordinaryDivisorSecondCountable
    letI : SecondCountableTopology (ComplexPoint YB) := hKir.ordinaryAmbientSecondCountable
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective YB.hom := (blowup_projectivity (X := X.over) I).2
    letI : IsClosedImmersion jOver.left := by
      change IsClosedImmersion I.exceptionalDivisor.subschemeι
      infer_instance
    letI : CompactSpace (ComplexPoint YB) := IsProjective.complexPoint_compactSpace (X := YB)
    letI : CompactSpace (ComplexPoint YD) :=
      (ComplexPoint.isClosedEmbedding_map_of_closedImmersion jOver).compactSpace
    let orientedD := complexChartTauOrientation d (ComplexPoint YD)
    let orientedB := complexChartTauOrientation n (ComplexPoint YB)
    letI := orientedD.choose
    letI := orientedB.choose
    let oD := orientedD.choose_spec.choose
    let oB := orientedB.choose_spec.choose
    let centerDegMap (ℓ : Fin (r - 1)) (k : ℕ) :
        ↥(Hℂ TZ k) →ₗ[ℂ] ↥(Hℂ TB (k + 2 * (ℓ.val + 1))) :=
      (bettiOrientedGysinPushforward ℂ (2 * d) (2 * n)
        (ComplexPoint YD) (ComplexPoint YB) oD oB jTop
        (2 * ℓ.val + k) (k + 2 * (ℓ.val + 1)) (by omega)).comp
        ((TD.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * ℓ.val) k (2 * ℓ.val + k) rfl
            ((singularCohomologyCupPower TD hKir.p).val ℓ.val)).comp
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) πTop k).hom)
    ∀ dgr (a : ↥(Hℂ TB dgr)), ∃ α : ↥(Hℂ TX dgr),
      ∃ β : (ℓ : Fin (r - 1)) → (2 * ℓ.val + 2 ≤ dgr) → ↥(Hℂ TZ (dgr - (2 * ℓ.val + 2))),
        a = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) φTop dgr).hom α +
            ∑ ℓ : Fin (r - 1), if h : 2 * ℓ.val + 2 ≤ dgr then
              cast (congrArg (fun q => ↥(Hℂ TB q))
                (show (dgr - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = dgr from by
                  rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
                  exact Nat.sub_add_cancel h))
                (centerDegMap ℓ (dgr - (2 * ℓ.val + 2)) (β ℓ h))
              else 0 := by
  extract_lets blX YX YZ YB YD φOver jOver πSch πOver TX TZ TD TB φTop jTop πTop d n
    orientedD orientedB oD oB centerDegMap
  intro dgr a
  obtain ⟨hDim', e, he⟩ := ordinary_blowup_cohomology_splitting X I r hr hcodim gKir hKir
  set φStar : (⨁ k : ℕ, ↥(Hℂ TX k)) →ₗ[ℂ] (⨁ k : ℕ, ↥(Hℂ TB k)) :=
    DirectSum.lmap fun k =>
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) φTop k).hom with hφStardef
  set centerMap : (ℓ : Fin (r - 1)) → (⨁ k : ℕ, ↥(Hℂ TZ k)) →ₗ[ℂ]
      (⨁ k : ℕ, ↥(Hℂ TB k)) := fun ℓ =>
    DirectSum.toModule ℂ ℕ (⨁ k : ℕ, ↥(Hℂ TB k)) fun k =>
      (DirectSum.lof ℂ ℕ (fun m => ↥(Hℂ TB m)) (k + 2 * (ℓ.val + 1))).comp
        (centerDegMap ℓ k) with hcenterMapdef
  set splittingMap : ((⨁ k : ℕ, ↥(Hℂ TX k)) ×
      (⨁ _ : Fin (r - 1), ⨁ k : ℕ, ↥(Hℂ TZ k))) →ₗ[ℂ]
        (⨁ k : ℕ, ↥(Hℂ TB k)) :=
    φStar.comp (LinearMap.fst ℂ _ _) +
      (DirectSum.toModule ℂ (Fin (r - 1)) (⨁ k : ℕ, ↥(Hℂ TB k)) centerMap).comp
        (LinearMap.snd ℂ _ _) with hsplittingdef
  have he' : e.toLinearMap = splittingMap := he
  have hcast : ∀ {m n : ℕ} (h : m = n) (x y : ↥(Hℂ TB m)),
      cast (congrArg (fun q => ↥(Hℂ TB q)) h) (x + y) =
        cast (congrArg (fun q => ↥(Hℂ TB q)) h) x +
          cast (congrArg (fun q => ↥(Hℂ TB q)) h) y :=
    fun h x y => by cases h; rfl
  have hcast0 : ∀ {m n : ℕ} (h : m = n),
      cast (congrArg (fun q => ↥(Hℂ TB q)) h) (0 : ↥(Hℂ TB m)) = 0 :=
    fun h => by cases h; rfl
  have hlofcast : ∀ {m n : ℕ} (h : m = n) (x : ↥(Hℂ TB m)),
      DirectSum.lof ℂ ℕ (fun q => ↥(Hℂ TB q)) m x =
        DirectSum.lof ℂ ℕ (fun q => ↥(Hℂ TB q)) n
          (cast (congrArg (fun q => ↥(Hℂ TB q)) h) x) :=
    fun h x => by cases h; rfl
  have hoflof : ∀ {ι : Type} {M : ι → Type} [∀ i, AddCommMonoid (M i)]
      [∀ i, Module ℂ (M i)] [DecidableEq ι] (i : ι) (x : M i),
      DirectSum.of M i x = DirectSum.lof ℂ ι M i x :=
    fun i x => rfl
  have hC1 : ∀ (u : ⨁ k : ℕ, ↥(Hℂ TX k)) (s : ℕ),
      (φStar u) s = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) φTop s).hom (u s) := by
    intro u s
    induction u using DirectSum.induction_on with
    | zero => simp
    | of k y =>
        rw [hφStardef]
        by_cases hs : s = k
        · subst s
          simp [DirectSum.lmap_lof, DirectSum.lof_eq_of]
        · simp [DirectSum.lmap_lof, DirectSum.lof_eq_of, hs,
            DirectSum.of_eq_of_ne _ _ _ hs]
    | add x y hx hy => simp [hx, hy]
  have hC2 : ∀ (ℓ : Fin (r - 1)) (w : ⨁ k : ℕ, ↥(Hℂ TZ k)) (s : ℕ),
      (centerMap ℓ w) s = if h : 2 * ℓ.val + 2 ≤ s then
        cast (congrArg (fun q => ↥(Hℂ TB q))
          (show (s - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = s from by
            rw [show 2 * (ℓ.val + 1) = 2 * ℓ.val + 2 from by ring]
            exact Nat.sub_add_cancel h))
          (centerDegMap ℓ (s - (2 * ℓ.val + 2)) (w (s - (2 * ℓ.val + 2))))
        else 0 := by
    intro ℓ w s
    induction w using DirectSum.induction_on with
    | zero =>
        by_cases h : 2 * ℓ.val + 2 ≤ s
        · simp only [map_zero, DFinsupp.zero_apply, dif_pos h]
          exact (hcast0 (show (s - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = s by omega)).symm
        · simp [dif_neg h]
    | of k y =>
        rw [hcenterMapdef]
        dsimp only
        rw [hoflof]
        simp only [DirectSum.toModule_lof, LinearMap.comp_apply]
        by_cases hs : s = k + 2 * (ℓ.val + 1)
        · have hk : k = s - (2 * ℓ.val + 2) := by omega
          subst hk
          have hle : 2 * ℓ.val + 2 ≤ s := by omega
          have hm : (s - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = s := by omega
          rw [hlofcast hm, DirectSum.lof_eq_of, DirectSum.of_eq_same, dif_pos hle,
            DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · by_cases hle : 2 * ℓ.val + 2 ≤ s
          · have hne : s - (2 * ℓ.val + 2) ≠ k := by omega
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hs, dif_pos hle,
              DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne, map_zero,
              hcast0 (show (s - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = s by omega)]
          · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hs, dif_neg hle]
    | add x y hx hy =>
        by_cases h : 2 * ℓ.val + 2 ≤ s
        · rw [map_add, DFinsupp.add_apply, hx, hy, dif_pos h, dif_pos h, dif_pos h,
            DFinsupp.add_apply, map_add,
            ← hcast (show (s - (2 * ℓ.val + 2)) + 2 * (ℓ.val + 1) = s by omega)]
        · rw [map_add, DFinsupp.add_apply, hx, hy, dif_neg h, dif_neg h, dif_neg h,
            add_zero]
  have hC3 : ∀ (v : ⨁ ℓ : Fin (r - 1), ⨁ k : ℕ, ↥(Hℂ TZ k)) (s : ℕ),
      (((DirectSum.toModule ℂ (Fin (r - 1)) (⨁ k : ℕ, ↥(Hℂ TB k)) centerMap) :
          (⨁ ℓ : Fin (r - 1), ⨁ k : ℕ, ↥(Hℂ TZ k)) →ₗ[ℂ]
            (⨁ k : ℕ, ↥(Hℂ TB k))) v) s =
        ∑ ℓ : Fin (r - 1), (centerMap ℓ (v ℓ)) s := by
    intro v s
    induction v using DirectSum.induction_on with
    | zero => simp only [map_zero, DFinsupp.zero_apply, Finset.sum_const_zero]
    | of ℓ w =>
        rw [hoflof]
        simp only [DirectSum.toModule_lof]
        rw [Finset.sum_eq_single ℓ]
        · simp [DirectSum.of_eq_same]
        · intro ℓ' _ hℓ'
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hℓ', map_zero,
            DFinsupp.zero_apply]
        · simp
    | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
  set uv := e.symm (DirectSum.lof ℂ ℕ (fun k => ↥(Hℂ TB k)) dgr a) with huvdef
  have h1 : e uv = DirectSum.lof ℂ ℕ (fun k => ↥(Hℂ TB k)) dgr a :=
    e.apply_symm_apply _
  have h1' : splittingMap uv =
      DirectSum.lof ℂ ℕ (fun k => ↥(Hℂ TB k)) dgr a := by
    rw [← he']
    exact h1
  have hcomp := congrArg (fun w : ⨁ k : ℕ, ↥(Hℂ TB k) => w dgr) h1'
  simp only [hsplittingdef, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, DirectSum.add_apply, DirectSum.lof_eq_of,
    DirectSum.of_eq_same] at hcomp
  rw [hC1, hC3] at hcomp
  refine ⟨uv.1 dgr, fun ℓ _ => (uv.2 ℓ) (dgr - (2 * ℓ.val + 2)), ?_⟩
  rw [← hcomp]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ => hC2 ℓ (uv.2 ℓ) dgr

end

end HodgeAtoms

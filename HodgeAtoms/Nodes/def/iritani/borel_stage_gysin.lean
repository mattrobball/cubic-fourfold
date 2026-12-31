module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_stage_euler
public import HodgeAtoms.Nodes.«def».iritani.borel_finrank_le.e0_homeomorph
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.low_degree_sphere
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
public import TauCeti.Topology.VectorBundle.Thom.Gysin
public import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open CategoryTheory MonoidalCategory Bundle

namespace HodgeAtoms

/-- The chosen projection-compatible homeomorphism from the zero-section complement of the
pullback weight-one line bundle on a finite Borel model to the punctured coordinate space
times `Y`. -/
noncomputable def borelStageZeroSectionHomeomorph (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ) :
    ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)) ≃ₜ
      (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y) :=
  (Classical.choice (exists_pullbackWeightOne_zeroSectionCompl_homeomorph_proj Y s)).1

/-- The chosen homeomorphism is compatible with the projection to the finite Borel model. -/
theorem borelStageZeroSectionHomeomorph_proj (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ)
    (x : ↥(TauCeti.zeroSectionCompl ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))) :
    TauCeti.BalancedProduct.mk ℂˣ
        (borelStageZeroSectionHomeomorph Y s x).1
        (borelStageZeroSectionHomeomorph Y s x).2 = x.val.proj :=
  (Classical.choice (exists_pullbackWeightOne_zeroSectionCompl_homeomorph_proj Y s)).2 x

/-- The Thom map of the degree-two weight-one Thom class is bijective in every degree. -/
theorem borelStageThomMap2_bijective (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s p : ℕ) :
    Function.Bijective (TauCeti.thomMap ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)
      (ModuleCat.of ℂ ℂ) 2 p (p + 2) rfl (borelStageThomClass2 Y s)) := by
  let E : (borelApproximation Y s) → Type :=
    (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)
  have h := bijective_borelWeightOneThomMap Y s p
  have hgen : ∀ (d : ℕ) (hd : d = 2)
      (u : (TauCeti.thomPair ℂ E).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      Function.Bijective (TauCeti.thomMap ℂ E (ModuleCat.of ℂ ℂ) d p (p + d) rfl u) →
      Function.Bijective (TauCeti.thomMap ℂ E (ModuleCat.of ℂ ℂ) 2 p (p + 2) rfl
        (hd ▸ u)) := by
    intro d hd u hu
    subst hd
    exact hu
  rw [borelStageThomClass2_eq]
  exact hgen (Module.finrank ℝ ℂ) Complex.finrank_real_complex
    (borelWeightOneThomClass Y s) h

/-- The cup product with a degree-two class on a finite Borel model. -/
noncomputable def borelStageCupWith (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ)
    (e : (borelApproximation Y s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (p : ℕ) :
    (borelApproximation Y s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p →ₗ[ℂ]
      (borelApproximation Y s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + 2) :=
  (((borelApproximation Y s).singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv
      (ρ_ (ModuleCat.of ℂ ℂ)).hom p 2 (p + 2) rfl).flip e)

/-- Restriction from a finite Borel model to the fibre `Y` in a fixed degree. -/
noncomputable def borelStageRes (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s k : ℕ) :
    (borelApproximation Y s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k →ₗ[ℂ]
      (TopCat.of Y).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Y s) k).hom

/-- The Gysin boundary on a finite Borel model: `H^{q+1}(Y) → H^q(E_s ×_T Y)`. -/
noncomputable def borelStageDel (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s q : ℕ) (hq : q + 1 ≤ 2 * s) :
    (TopCat.of Y).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (q + 1) →ₗ[ℂ]
      (borelApproximation Y s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q := by
  classical
  let B : TopCat := borelApproximation Y s
  let E : ↥B → Type :=
    (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)
  let Z : TopCat := (TauCeti.thomPair ℂ E).snd
  let η : Z ⟶ TopCat.of (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y) :=
    TopCat.ofHom (borelStageZeroSectionHomeomorph Y s).toContinuousMap
  let pY : TopCat.of (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y) ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  let pYPull :
      (TopCat.of Y).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (q + 1) →ₗ[ℂ]
        (TopCat.of (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (q + 1) :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) pY (q + 1)).hom
  let etaPull :
      (TopCat.of (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (q + 1) →ₗ[ℂ]
        Z.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (q + 1) :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) η (q + 1)).hom
  let toZ := etaPull.comp pYPull
  have hu : Function.Bijective (TauCeti.thomMap ℂ E (ModuleCat.of ℂ ℂ) 2 q (q + 2) rfl
      (borelStageThomClass2 Y s)) := borelStageThomMap2_bijective Y s q
  let gysin := TauCeti.gysinδ (B := ↥B) (F := ℂ) (E := E) (K := ℂ)
    (M := ModuleCat.of ℂ ℂ) (n := 2) (q := q) (l := q + 1) (m := q + 2)
    (show q + 1 + 1 = q + 2 by omega) rfl (borelStageThomClass2 Y s) hu
  exact gysin.comp toZ

/-- The Gysin sequence of the weight-one circle bundle on a finite Borel model: exactness at
`H^p(B)`, at `H^{p+1}(Y)` and at `H^{p+2}(B)`. -/
theorem borelStageGysinExact (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s p : ℕ) (hp : p + 2 ≤ 2 * s) (hq : p + 1 ≤ 2 * s) :
    Function.Exact (borelStageCupWith Y s (borelStageEulerClass Y s) p)
        (borelStageRes Y s (p + 2)) ∧
      Function.Exact (borelStageDel Y s p hq)
        (borelStageCupWith Y s (borelStageEulerClass Y s) p) ∧
      Function.Exact (borelStageRes Y s (p + 1))
        (borelStageDel Y s p hq) := by
  classical
  let B : TopCat := borelApproximation Y s
  let E : ↥B → Type :=
    (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)
  let Z : TopCat := (TauCeti.thomPair ℂ E).snd
  let ExY : TopCat := TopCat.of (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y)
  let homeo := borelStageZeroSectionHomeomorph Y s
  let η : Z ⟶ ExY := TopCat.ofHom homeo.toContinuousMap
  let qTop : ExY ⟶ B :=
    TopCat.ofHom
      { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ x.1 x.2
        continuous_toFun := isOpenQuotientMap_balancedProductMk.continuous }
  let pY : ExY ⟶ TopCat.of Y :=
    TopCat.ofHom (ContinuousMap.snd :
      C(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × Y, Y))
  let e0 : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (s + 1) → ℂ); simp⟩
  let iota : TopCat.of Y ⟶ ExY :=
    TopCat.ofHom ⟨fun y => (e0, y), continuous_const.prodMk continuous_id⟩
  have eta_q : η ≫ qTop = TauCeti.zeroSectionComplProjHom ℂ E := by
    ext x
    exact (borelStageZeroSectionHomeomorph_proj Y s x).trans
      (TauCeti.zeroSectionComplProjHom_apply ℂ E x).symm
  have q_iota : iota ≫ qTop = borelFibreInclusion Y s := by
    ext y
    change TauCeti.BalancedProduct.mk ℂˣ e0 y = borelFibreInclusion Y s y
    exact (borelFibreInclusion_apply (Y := Y) s y).symm
  have iota_pY : iota ≫ pY = 𝟙 (TopCat.of Y) := by
    ext y
    rfl
  -- The identification of `H^d(E_s ×_T Y)` with `H^d(Y)`.
  have pY_pull_bij : ∀ (d : ℕ) (hd : d ≤ 2 * s),
      Function.Bijective
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) pY d).hom) := by
    intro d hd
    exact puncturedProj_cohomology_bijective s d hd
  have eta_pull_bij : ∀ (d : ℕ),
      Function.Bijective
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) η d).hom) := by
    intro d
    haveI : CategoryTheory.IsIso
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) η d) := by
      change CategoryTheory.IsIso
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom homeo.toContinuousMap) d)
      exact homeo.toHomotopyEquiv.isIso_singularCohomologyMap
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d
    exact ConcreteCategory.bijective_of_isIso _
  have hrel : ∀ (d : ℕ) (hd : d ≤ 2 * s)
      (a : (borelApproximation Y s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TauCeti.zeroSectionComplProjHom ℂ E) d).hom a =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) η d).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) pY d).hom (borelStageRes Y s d a)) := by
    intro d hd a
    let pYPull :
        (TopCat.of Y).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d →ₗ[ℂ]
          ExY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) pY d).hom
    let etaPull :
        ExY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d →ₗ[ℂ]
          Z.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) η d).hom
    let res := borelStageRes Y s d
    let iotaPull :
        ExY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d →ₗ[ℂ]
          (TopCat.of Y).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) iota d).hom
    let qPull :
        (borelApproximation Y s).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d →ₗ[ℂ]
          ExY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) qTop d).hom
    have hi_pY : ∀ y : (TopCat.of Y).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d,
        iotaPull (pYPull y) = y := by
      intro y
      have h := TopCat.singularCohomologyMap_comp_apply
        (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) iota pY d y
      rw [iota_pY, TopCat.singularCohomologyMap_id] at h
      exact h.symm
    have hi_pull : ∀ z : ExY.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d,
        pYPull (iotaPull z) = z := by
      intro z
      obtain ⟨y, rfl⟩ := (pY_pull_bij d hd).2 z
      change pYPull (iotaPull (pYPull y)) = pYPull y
      rw [hi_pY y]
    have hq_eq : ∀ x : (borelApproximation Y s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d,
        pYPull (res x) = qPull x := by
      intro x
      have h := TopCat.singularCohomologyMap_comp_apply
        (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) iota qTop d x
      rw [q_iota] at h
      have h2 : iotaPull (qPull x) = res x := h.symm
      -- apply `pYPull` and cancel via `hi_pull`
      have := congrArg pYPull h2
      rw [hi_pull] at this
      exact this.symm
    have hetaq : ∀ x : (borelApproximation Y s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d,
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TauCeti.zeroSectionComplProjHom ℂ E) d).hom x =
          etaPull (qPull x) := by
      intro x
      have h := TopCat.singularCohomologyMap_comp_apply
        (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) η qTop d x
      rw [eta_q] at h
      exact h
    rw [hetaq a, hq_eq a]
  -- Express the Gysin sequence at the fixed degree two.
  have heuler_eq : (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ E 2).hom
      (borelStageThomClass2 Y s) = borelStageEulerClass Y s := by
    rw [borelStageEulerClass_eq, borelStageThomClass2_eq]
  have hcup_surj : Function.Surjective (TauCeti.thomMap ℂ E (ModuleCat.of ℂ ℂ) 2 p (p + 2) rfl
      (borelStageThomClass2 Y s)) :=
    (borelStageThomMap2_bijective Y s p).2
  have hb := borelStageThomMap2_bijective Y s p
  have hexact_cup := TauCeti.exact_singularCup_eulerClass_singularCohomologyMap
    (B := ↥B) (F := ℂ) (E := E) (K := ℂ) (M := ModuleCat.of ℂ ℂ)
    (n := 2) (p := p) (m := p + 2) rfl (borelStageThomClass2 Y s) hcup_surj
  have hexact_del := TauCeti.exact_gysinδ_singularCup_eulerClass
    (B := ↥B) (F := ℂ) (E := E) (K := ℂ) (M := ModuleCat.of ℂ ℂ)
    (n := 2) (q := p) (l := p + 1) (m := p + 2)
    (show p + 1 + 1 = p + 2 by omega) rfl (borelStageThomClass2 Y s) hb
  have hexact_res := TauCeti.exact_singularCohomologyMap_gysinδ
    (B := ↥B) (F := ℂ) (E := E) (K := ℂ) (M := ModuleCat.of ℂ ℂ)
    (n := 2) (q := p) (l := p + 1) (m := p + 2)
    (show p + 1 + 1 = p + 2 by omega) rfl (borelStageThomClass2 Y s) hb
  rw [heuler_eq] at hexact_cup hexact_del
  -- The maps of the three exactness claims.
  have hcup_def : ((((borelApproximation Y s).singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv
      (ρ_ (ModuleCat.of ℂ ℂ)).hom p 2 (p + 2) rfl).flip
        (borelStageEulerClass Y s))) =
      borelStageCupWith Y s (borelStageEulerClass Y s) p := rfl
  have hgysin_apply : ∀ (y : (TopCat.of Y).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + 1)),
      borelStageDel Y s p hq y =
        TauCeti.gysinδ (B := ↥B) (F := ℂ) (E := E) (K := ℂ)
          (M := ModuleCat.of ℂ ℂ) (n := 2) (q := p) (l := p + 1) (m := p + 2)
          (show p + 1 + 1 = p + 2 by omega) rfl (borelStageThomClass2 Y s) hb
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) η (p + 1)).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) pY (p + 1)).hom y)) := by
    intro y
    simp [borelStageDel, η, pY, homeo, E]
    rfl
  -- Exactness at `H^{p+2}(B)`.
  have hmain : Function.Exact (borelStageCupWith Y s (borelStageEulerClass Y s) p)
      (borelStageRes Y s (p + 2)) := by
    intro a
    have hzero : borelStageRes Y s (p + 2) a = 0 ↔
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TauCeti.zeroSectionComplProjHom ℂ E) (p + 2)).hom a = 0 := by
      have h := hrel (p + 2) hp a
      have hη0 : ∀ z, (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) η (p + 2)).hom z = 0 ↔ z = 0 := by
        intro z
        constructor
        · intro hz
          exact (eta_pull_bij (p + 2)).1 (by simpa using hz)
        · intro hz
          rw [hz, map_zero]
      have hP0 : ∀ z, (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) pY (p + 2)).hom z = 0 ↔ z = 0 := by
        intro z
        constructor
        · intro hz
          exact (pY_pull_bij (p + 2) hp).1 (by simpa using hz)
        · intro hz
          rw [hz, map_zero]
      rw [h]
      constructor
      · intro h0
        rw [h0, map_zero, map_zero]
      · intro h0
        rw [hη0] at h0
        exact (hP0 _).1 h0
    rw [hzero, ← hcup_def]
    convert hexact_cup a using 1 <;> simp [B, TopCat.of_carrier, ModuleCat.Hom.hom]
  -- Exactness at `H^p(B)`.
  have hmid : Function.Exact (borelStageDel Y s p hq)
      (borelStageCupWith Y s (borelStageEulerClass Y s) p) := by
    intro a
    have h := hexact_del a
    -- `h : cup a = 0 ↔ ∃ z, gysin z = a`
    have hcup : borelStageCupWith Y s (borelStageEulerClass Y s) p a = 0 ↔
        ((((borelApproximation Y s).singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv
          (ρ_ (ModuleCat.of ℂ ℂ)).hom p 2 (p + 2) rfl).flip
            (borelStageEulerClass Y s))) a = 0 := by
      rw [hcup_def]
    rw [hcup, h]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := (eta_pull_bij (p + 1)).2 z
      obtain ⟨y, rfl⟩ := (pY_pull_bij (p + 1) hq).2 w
      exact ⟨y, by rw [hgysin_apply y]; exact hz⟩
    · rintro ⟨y, hy⟩
      exact ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) η (p + 1)).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) pY (p + 1)).hom y),
        by rw [← hgysin_apply y]; exact hy⟩
  -- Exactness at `H^{p+1}(Y)`.
  have hlast : Function.Exact (borelStageRes Y s (p + 1))
      (borelStageDel Y s p hq) := by
    intro y
    have h := hexact_res ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) η (p + 1)).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) pY (p + 1)).hom y))
    have hy : borelStageDel Y s p hq y = 0 ↔
        TauCeti.gysinδ (B := ↥B) (F := ℂ) (E := E) (K := ℂ)
          (M := ModuleCat.of ℂ ℂ) (n := 2) (q := p) (l := p + 1) (m := p + 2)
          (show p + 1 + 1 = p + 2 by omega) rfl (borelStageThomClass2 Y s) hb
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) η (p + 1)).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) pY (p + 1)).hom y)) = 0 := by
      rw [hgysin_apply y]
    rw [hy, h]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_⟩
      have hrelb := hrel (p + 1) hq b
      -- compare `π b` with `π` at `y`
      have heq : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) η (p + 1)).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) pY (p + 1)).hom (borelStageRes Y s (p + 1) b)) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) η (p + 1)).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) pY (p + 1)).hom y) := by
        rw [← hrelb]
        exact hb
      have h1 := (eta_pull_bij (p + 1)).1 heq
      have h2 := (pY_pull_bij (p + 1) hq).1 h1
      exact h2
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_⟩
      have hrelb := hrel (p + 1) hq b
      have hb' : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TauCeti.zeroSectionComplProjHom ℂ E) (p + 1)).hom b =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) η (p + 1)).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) pY (p + 1)).hom y) := by
        rw [hrelb, hb]
      exact hb'
  exact ⟨hmain, hmid, hlast⟩

end HodgeAtoms

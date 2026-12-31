module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
import all HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
import HodgeAtoms.Nodes.def.iritani.gysin_boundary_cup_two

public section

open CategoryTheory MonoidalCategory Bundle

namespace HodgeAtoms

local notation "C₀" => ModuleCat.of ℂ ℂ
local notation "pull(" f ", " deg ")" =>
  TopCat.singularCohomologyMap (R := C₀) (k := ℂ) (M := C₀) f deg

/-- The boundary of a finite Borel stage commutes with left multiplication
by degree-two classes, using fibre restriction on the ordinary side. -/
theorem borelStageDel_cup_two (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s q : ℕ) (hs : q + 2 + 1 ≤ 2 * s)
    (a : (borelApproximation Y s).singularCohomology C₀ ℂ C₀ 2)
    (x : (TopCat.of Y).singularCohomology C₀ ℂ C₀ (q + 1)) :
    borelStageDel Y s (q + 2) hs
        ((TopCat.of Y).singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ C₀).hom
          2 (q + 1) (q + 2 + 1) (by omega) (borelStageRes Y s 2 a) x) =
      (borelApproximation Y s).singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ C₀).hom
        2 q (q + 2) (by omega) a (borelStageDel Y s q (by omega) x) := by
  let B := borelApproximation Y s
  let E : ↥B → Type :=
    (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)
  let P := (TauCeti.thomPair ℂ E).snd
  let U := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)
  let X := TopCat.of (↥U × Y)
  let η : P ⟶ X := TopCat.ofHom (borelStageZeroSectionHomeomorph Y s).toContinuousMap
  let p : X ⟶ TopCat.of Y := TopCat.ofHom (ContinuousMap.snd : C(↥U × Y, Y))
  let quot : X ⟶ B := TopCat.ofHom
    { toFun := fun z => TauCeti.BalancedProduct.mk ℂˣ z.1 z.2
      continuous_toFun := isOpenQuotientMap_balancedProductMk.continuous }
  let e : ↥U := ⟨Pi.single 0 1, by
    change Pi.single 0 1 ≠ (0 : Fin (s + 1) → ℂ)
    simp⟩
  let i : TopCat.of Y ⟶ X := TopCat.ofHom ⟨fun y => (e, y), continuous_const.prodMk continuous_id⟩
  have hi : i ≫ p = 𝟙 (TopCat.of Y) := by ext y; rfl
  have hquot : i ≫ quot = borelFibreInclusion Y s := by
    ext y
    exact (borelFibreInclusion_apply (Y := Y) s y).symm
  have hη : η ≫ quot = TauCeti.zeroSectionComplProjHom ℂ E := by
    ext z
    exact (borelStageZeroSectionHomeomorph_proj Y s z).trans
      (TauCeti.zeroSectionComplProjHom_apply ℂ E z).symm
  have hp : pull(p, 2) (borelStageRes Y s 2 a) = pull(quot, 2) a := by
    obtain ⟨b, hb⟩ := (puncturedProj_cohomology_bijective (B := Y) s 2 (by omega)).2
      (pull(quot, 2) a)
    change pull(p, 2) b = pull(quot, 2) a at hb
    have h := TopCat.singularCohomologyMap_comp_apply (R := C₀) (k := ℂ) (M := C₀) i quot 2 a
    rw [hquot, ← hb, ← TopCat.singularCohomologyMap_comp_apply, hi,
      TopCat.singularCohomologyMap_id] at h
    have he : borelStageRes Y s 2 a = b := h
    rw [he, hb]
  have h := gysinBoundary_cup_two ℂ E C₀ (n := 2) (q := q) (l := q + 1)
    (m := q + 2) (r := q + 2) (t := q + 2 + 1) (v := q + 2 + 2)
    rfl rfl rfl rfl (by omega) (by omega) (borelStageThomClass2 Y s)
    (borelStageThomMap2_bijective Y s q) (borelStageThomMap2_bijective Y s (q + 2))
    a (pull(η, q + 1) (pull(p, q + 1) x))
  rw [← hη, TopCat.singularCohomologyMap_comp_apply] at h
  erw [← hp,
    TopCat.singularCup_naturality, TopCat.singularCup_naturality] at h
  exact h

end HodgeAtoms

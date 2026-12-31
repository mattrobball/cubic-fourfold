module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion

public section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- Below the real rank of the weight-one line, restriction to the fibre is injective
in the stable range of the finite Borel model. -/
theorem borelStageRes_injective_low (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s k : ℕ) (hk : k < 2) (hs : k ≤ 2 * s) :
    Function.Injective (borelStageRes Y s k) := by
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
  -- The section detects classes on the product since projection pullback is onto.
  let pull := fun {X W : TopCat.{0}} (f : X ⟶ W) =>
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) f k).hom
  have comp : ∀ {X W V : TopCat.{0}} (f : X ⟶ W) (g : W ⟶ V)
      (x : V.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
      pull (f ≫ g) x = pull f (pull g x) :=
    fun f g x => TopCat.singularCohomologyMap_comp_apply f g k x
  have surj : Function.Surjective (pull pY) :=
    (puncturedProj_cohomology_bijective (B := Y) s k hs).2
  have left : Function.LeftInverse (pull iota) (pull pY) := by
    intro a
    rw [← comp, iota_pY]
    dsimp only [pull]
    rw [TopCat.singularCohomologyMap_id]
    rfl
  have inj : Function.Injective (pull iota) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := surj a
    obtain ⟨y, rfl⟩ := surj b
    exact congrArg (pull pY) (((left x).symm.trans hab).trans (left y))
  have proj : Function.Injective (pull (TauCeti.zeroSectionComplProjHom ℂ E)) :=
    TauCeti.injective_singularCohomologyMap_zeroSectionComplProjHom
      (F := ℂ) (E := E) (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)
      (by rw [Complex.finrank_real_complex]; exact hk)
  intro x y h
  apply proj
  rw [← eta_q, comp, comp]
  apply congrArg (pull η)
  apply inj
  rw [← comp, ← comp, q_iota]
  rw [borelStageRes_apply, borelStageRes_apply] at h
  exact h

end HodgeAtoms

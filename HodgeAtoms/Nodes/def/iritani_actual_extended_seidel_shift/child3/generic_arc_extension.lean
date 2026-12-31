module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.limit_rescale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory
namespace HodgeAtoms
open Stack
local notation "R₀" => PowerSeries ℂ

/-- Stable reduction with ramification in the parameter of the original disk. -/
theorem seidelGenericArcExtension (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (K : Type) [Field K] [Algebra R₀ K] [IsFractionRing R₀ K] :
    let sR := Spec.map (CommRingCat.ofHom (algebraMap ℂ R₀))
    let j := Spec.map (CommRingCat.ofHom (algebraMap R₀ K))
    let sK := j ≫ sR
    let i : Over.mk sK ⟶ Over.mk sR := Over.homMk j rfl
    ∀ ξ : MarkedMapObject Y.structureMap sK n, ξ.of.obj.IsStableMap →
    ∃ (t : R₀) (A : K →+* K) (a : Over.mk sK ⟶ Over.mk sK)
      (η : MarkedMapObject Y.structureMap sR n),
      t ≠ 0 ∧ ¬ IsUnit t ∧ A (algebraMap R₀ K PowerSeries.X) = algebraMap R₀ K t ∧
      a.left = Spec.map (CommRingCat.ofHom A) ∧ η.of.obj.IsStableMap ∧
      Nonempty ((markedMapPull Y.structureMap n i).obj η ≅
        (markedMapPull Y.structureMap n a).obj ξ) := by
  intro sR j sK i ξ hs
  let F := stableMapSlicePseudofunctor Y.structureMap n
  obtain ⟨E, ζ, ⟨e⟩⟩ := stableMap_stable_reduction Y n R₀ K ⟨ξ, hs⟩
  obtain ⟨f, hf, hc, ht, hu⟩ := seidelReductionArc E
  let r := Spec.map (CommRingCat.ofHom (algebraMap R₀ E.localRing))
  let j' := Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
  let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
  let a : Over.mk (k ≫ sK) ⟶ Over.mk sK := Over.homMk k rfl
  let b : Over.mk (k ≫ sK) ⟶ Over.mk (r ≫ sR) := Over.homMk j' (by
    dsimp [sK, k, j, j', r]
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq])
  let g := (algebraMap R₀ K).comp f
  have hg : Function.Injective g := (IsFractionRing.injective R₀ K).comp hf
  let l : E.extensionField →+* K := IsFractionRing.lift hg
  let A := l.comp (algebraMap K E.extensionField)
  have hA : A (algebraMap R₀ K PowerSeries.X) =
      algebraMap R₀ K (f (algebraMap R₀ E.localRing PowerSeries.X)) := by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R₀ K E.extensionField,
      IsScalarTower.algebraMap_apply R₀ E.localRing E.extensionField]
    exact IsFractionRing.lift_algebraMap hg _
  let c : Over.mk sR ⟶ Over.mk (r ≫ sR) :=
    Over.homMk (Spec.map (CommRingCat.ofHom f)) (by
      dsimp [r, sR]
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext hc)
  let m := Spec.map (CommRingCat.ofHom l)
  have hm : m ≫ j' = j ≫ c.left := by
    change m ≫ j' = j ≫ Spec.map (CommRingCat.ofHom f)
    dsimp [m, j', j]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext (IsFractionRing.lift_algebraMap hg)
  let d : Over.mk sK ⟶ Over.mk (k ≫ sK) := Over.homMk m (by
    have hb : j' ≫ (r ≫ sR) = k ≫ sK := Over.w b
    have hcf : c.left ≫ (r ≫ sR) = sR := Over.w c
    change m ≫ (k ≫ sK) = j ≫ sR
    rw [← hb, ← Category.assoc, hm, Category.assoc, hcf])
  have sq : i ≫ c = d ≫ b := Over.OverMorphism.ext hm.symm
  let η := (F.map c.op.toLoc).toFunctor.obj ζ
  refine ⟨_, A, d ≫ a, η.obj, ht, hu, hA, ?_, η.property, ?_⟩
  · change m ≫ k = _
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap K E.extensionField))
      (CommRingCat.ofHom l)).symm
  · have e' : (markedMapPull Y.structureMap n b).obj ζ.obj ≅
        (markedMapPull Y.structureMap n a).obj ξ :=
      (ObjectProperty.ι _).mapIso e
    refine ⟨((markedMapPullComp Y.structureMap n c i).app ζ.obj).symm ≪≫
      ?_ ≪≫ (markedMapPullComp Y.structureMap n b d).app ζ.obj ≪≫
      (markedMapPull Y.structureMap n d).mapIso e' ≪≫
      ((markedMapPullComp Y.structureMap n a d).app ξ).symm⟩
    exact eqToIso (by rw [sq])
end HodgeAtoms

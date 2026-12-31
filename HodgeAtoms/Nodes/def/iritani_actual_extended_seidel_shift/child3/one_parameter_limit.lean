module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.connected_orbit
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.orbit_specializes
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.generic_arc_extension
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite PowerSeries AlgebraicTopology.Singular
open scoped MonObj Bicategory
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "G₂" => yonedaGrp.obj T₂
local notation "R₀" => PowerSeries ℂ
local notation "U₀" => Over.mk (𝟙 S)

/-- A coordinate limit with all the stabilizers of the input. -/
theorem seidelOneParameterLimit (Y : SmoothProjectiveComplexVariety)
    (A : TargetPresheafAction Y.structureMap G₂) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ξ : MarkedMapObject Y.structureMap (𝟙 S) n)
    (hs : ξ.of.obj.IsStableMap)
    (hξ : (markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op U₀⟩ ξ)
    (b : ULift Bool) :
    ∃ ζ : MarkedMapObject Y.structureMap (𝟙 S) n, ζ.of.obj.IsStableMap ∧
      (markedMapDegreeObjectProperty Y.structureMap n β).prop ⟨op U₀⟩ ζ ∧
      ∀ x : (G₂).obj (op U₀),
      ((∀ l, l ≠ b → seidelTorusCoordinates (𝟙 S) x l = 1) ∨
        Nonempty ((markedMapPostcompAct A n U₀ x).obj ξ ≅ ξ)) →
      Nonempty ((markedMapPostcompAct A n U₀ x).obj ζ ≅ ζ) := by
  let K := FractionRing R₀
  let sR := Spec.map (CommRingCat.ofHom (algebraMap ℂ R₀))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R₀ K))
  let sK := j ≫ sR
  let B := Over.mk sR
  let D := Over.mk sK
  let i : D ⟶ B := Over.homMk j rfl
  let q : D ⟶ U₀ := Over.homMk sK (Category.comp_id _)
  let s : U₀ ⟶ B := Over.homMk (Spec.map (CommRingCat.ofHom (constantCoeff (R := ℂ)))) (by
    change Spec.map (CommRingCat.ofHom constantCoeff) ≫ sR = 𝟙 S
    unfold sR
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hc : constantCoeff.comp (algebraMap ℂ R₀) = RingHom.id ℂ :=
      RingHom.ext fun x => constantCoeff_C x
    rw [hc]
    exact Spec.map_id _)
  let X' := Units.mk0 (algebraMap R₀ K X)
    ((map_ne_zero_iff _ (IsFractionRing.injective R₀ K)).2 X_ne_zero)
  let w := (seidelTorusCoordinates sK).symm (fun l => if l = b then X' else 1)
  let F := stableMapSlicePseudofunctor Y.structureMap n
  let ξK := (F.map q.op.toLoc).toFunctor.obj ⟨ξ, hs⟩
  let ψ := (markedMapPostcompAct A n D w).obj ξK.obj
  have hψ : ψ.of.obj.IsStableMap :=
    (isStableMap_postcomp_iff ξK.obj.of.obj (A.act D w).hom (A.act_snd D w)).2 ξK.property
  obtain ⟨t, L, a, ζ, ht, hu, hL, ha, hζ, ⟨e⟩⟩ := seidelGenericArcExtension Y n K ψ hψ
  let z := (G₂).map a.op w
  have hz : ∀ l, (seidelTorusCoordinates sK z l : K) =
      if l = b then algebraMap R₀ K t else 1 := by
    intro l
    unfold z w
    rw [seidelTorusCoordinates_map a L ha, MulEquiv.apply_symm_apply]
    by_cases h : l = b
    · simp only [if_pos h]
      exact hL
    · simp [h]
  letI : PreconnectedSpace B.left := inferInstanceAs (PreconnectedSpace (Spec (.of R₀)))
  letI : Nonempty D.left := inferInstanceAs (Nonempty (Spec (.of K)))
  have hd : markedMapDescendedDegreeOpen Y.structureMap n B ζ β = ⊤ :=
    seidelDegreeConnectedPullback Y n β i a ζ ψ (seidelConnectedOrbitDegree Y A n β ξ hξ q w) ⟨e⟩
  let ζ₀ := (F.map s.op.toLoc).toFunctor.obj ⟨ζ, hζ⟩
  refine ⟨ζ₀.obj, ζ₀.property, ?_, ?_⟩
  · exact ((homdeg_base_loci_base_change Y n B ζ U₀ s).1 β).1.trans (by rw [hd]; rfl)
  · letI := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
    apply seidelOrbitSpecializes A n K s rfl (a ≫ q) b t ht hu z hz ξ ζ hζ
    exact ⟨e ≪≫ (eqToIso (markedMapPostcompAct_pullback A n a w)).app ξK.obj ≪≫
      (markedMapPostcompAct A n D z).mapIso
        ((markedMapPullComp Y.structureMap n q a).app ξ).symm⟩
end HodgeAtoms

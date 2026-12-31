module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.rescaled_orbit
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.stable_specialization
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.orbit_reparametrization

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite PowerSeries
open scoped MonObj
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "G₂" => yonedaGrp.obj T₂
local notation "R₀" => PowerSeries ℂ
local notation "U₀" => Over.mk (𝟙 S)

/-- Specializing one coordinate preserves all previous stabilizers. -/
theorem seidelOrbitSpecializes {Y : Scheme.{0}} {sY : Y ⟶ S}
    [AlgebraicGeometry.IsIntegral Y] [Smooth sY] [IsGrothendieckProjective sY]
    (A : TargetPresheafAction sY G₂) (n : ℕ)
    (K : Type) [Field K] [Algebra R₀ K] [IsFractionRing R₀ K] :
    let sR := Spec.map (CommRingCat.ofHom (algebraMap ℂ R₀))
    let j := Spec.map (CommRingCat.ofHom (algebraMap R₀ K))
    let sK := j ≫ sR
    let B := Over.mk sR
    let D := Over.mk sK
    let i : D ⟶ B := Over.homMk j rfl
    ∀ (s : U₀ ⟶ B), s.left = Spec.map (CommRingCat.ofHom (constantCoeff (R := ℂ))) →
    ∀ (q : D ⟶ U₀) (b : ULift Bool) (t : R₀), t ≠ 0 → ¬ IsUnit t →
    ∀ (z : (G₂).obj (op D)), (∀ l, (seidelTorusCoordinates sK z l : K) =
        if l = b then algebraMap R₀ K t else 1) →
    ∀ (ξ : MarkedMapObject sY (𝟙 S) n) (ζ : MarkedMapObject sY sR n),
      ζ.of.obj.IsStableMap →
      Nonempty ((markedMapPull sY n i).obj ζ ≅
        (markedMapPostcompAct A n D z).obj ((markedMapPull sY n q).obj ξ)) →
    ∀ x : (G₂).obj (op U₀),
      ((∀ l, l ≠ b → seidelTorusCoordinates (𝟙 S) x l = 1) ∨
        Nonempty ((markedMapPostcompAct A n U₀ x).obj ξ ≅ ξ)) →
      Nonempty ((markedMapPostcompAct A n U₀ x).obj ((markedMapPull sY n s).obj ζ) ≅
        (markedMapPull sY n s).obj ζ) := by
  intro sR j sK B D i s hs q b t ht hu z hz ξ ζ hζ e x hx
  have unique {V : Over S} (f g : V ⟶ U₀) : f = g := by
    apply Over.OverMorphism.ext
    have w : f.left ≫ 𝟙 S = g.left ≫ 𝟙 S := (Over.w f).trans (Over.w g).symm
    simpa using w
  have step (r : B ⟶ B) (a : D ⟶ D) (g : (G₂).obj (op B)) (h : (G₂).obj (op U₀))
      (hr : s ≫ r = s) (ha : i ≫ r = a ≫ i) (hg : (G₂).map s.op g = x)
      (hh : Nonempty ((markedMapPostcompAct A n U₀ h).obj ξ ≅ ξ))
      (hm : (G₂).map i.op g * z = (G₂).map a.op z * (G₂).map q.op h) :
      Nonempty ((markedMapPostcompAct A n U₀ x).obj ((markedMapPull sY n s).obj ζ) ≅
        (markedMapPull sY n s).obj ζ) := by
    rw [← hg]
    exact seidelStableSpecialization A n R₀ K sR s r a hr ha g ζ hζ
      (seidelOrbitReparametrization A n q a (unique _ _) ξ _ z _ h e hh hm)
  rcases hx with hx | hx
  · obtain ⟨r, a, g, hr, ha, hg, hm⟩ := seidelRescaledOrbit K s hs b t ht hu z x hz hx
    refine step r a g 1 hr ha hg ?_ ?_
    · rw [markedMapPostcompAct_one]
      exact ⟨Iso.refl _⟩
    · rw [map_one, mul_one, hm]
  · let p : B ⟶ U₀ := Over.homMk sR (Category.comp_id _)
    refine step (𝟙 B) (𝟙 D) ((G₂).map p.op x) x (Category.comp_id _)
      (by rw [Category.comp_id, Category.id_comp]) ?_ hx ?_
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        unique (s ≫ p) (𝟙 _), op_id, (G₂).map_id]
      <;> rfl
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        unique (i ≫ p) q, op_id, (G₂).map_id]
      change (G₂).map q.op x * z = z * (G₂).map q.op x
      apply (seidelTorusCoordinates sK).injective
      rw [map_mul, map_mul, mul_comm]
end HodgeAtoms

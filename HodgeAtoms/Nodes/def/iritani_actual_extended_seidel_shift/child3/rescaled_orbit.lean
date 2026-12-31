module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.limit_rescale
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.torus_coordinates

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite PowerSeries
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "G₂" => yonedaGrp.obj T₂
local notation "R₀" => PowerSeries ℂ
local notation "U₀" => Over.mk (𝟙 S)

/-- Lift a coordinate scalar to the disk compatibly with the ramified orbit. -/
theorem seidelRescaledOrbit (K : Type) [Field K] [Algebra R₀ K] [IsFractionRing R₀ K] :
    let sR := Spec.map (CommRingCat.ofHom (algebraMap ℂ R₀))
    let j := Spec.map (CommRingCat.ofHom (algebraMap R₀ K))
    let sK := j ≫ sR
    let B := Over.mk sR
    let D := Over.mk sK
    let i : D ⟶ B := Over.homMk j rfl
    ∀ (s : U₀ ⟶ B), s.left = Spec.map (CommRingCat.ofHom (constantCoeff (R := ℂ))) →
    ∀ (b : ULift Bool) (t : R₀), t ≠ 0 → ¬ IsUnit t →
    ∀ (z : (G₂).obj (op D)) (x : (G₂).obj (op U₀)),
      (∀ l, (seidelTorusCoordinates sK z l : K) =
        if l = b then algebraMap R₀ K t else 1) →
      (∀ l, l ≠ b → seidelTorusCoordinates (𝟙 S) x l = 1) →
      ∃ (r : B ⟶ B) (a : D ⟶ D) (g : (G₂).obj (op B)),
        s ≫ r = s ∧ i ≫ r = a ≫ i ∧ (G₂).map s.op g = x ∧
          (G₂).map i.op g * z = (G₂).map a.op z := by
  intro sR j sK B D i s hs b t ht hu z x hz hx
  let c := seidelTorusCoordinates (𝟙 S) x b
  obtain ⟨f, u, hf, hc, h0, hm, hcu⟩ := seidelLimitRescale t ht hu c
  let r : B ⟶ B := Over.homMk (Spec.map (CommRingCat.ofHom f)) (by
    change Spec.map (CommRingCat.ofHom f) ≫ sR = sR
    unfold sR
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h : ℂ →+* R₀ => Spec.map (CommRingCat.ofHom h)) (RingHom.ext hc))
  let w := (algebraMap R₀ K).comp f
  have hw : Function.Injective w := (IsFractionRing.injective R₀ K).comp hf
  let L : K →+* K := IsFractionRing.lift hw
  let m := Spec.map (CommRingCat.ofHom L)
  have hL : m ≫ j = j ≫ r.left := by
    change m ≫ j = j ≫ Spec.map (CommRingCat.ofHom f)
    dsimp [m, j]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext (IsFractionRing.lift_algebraMap hw)
  let a : D ⟶ D := Over.homMk m (by
    change m ≫ j ≫ sR = j ≫ sR
    rw [← Category.assoc, hL, Category.assoc, show r.left ≫ sR = sR from Over.w r])
  let g := (seidelTorusCoordinates sR).symm (fun l => if l = b then u else 1)
  have hg : seidelTorusCoordinates sR g = fun l => if l = b then u else 1 :=
    (seidelTorusCoordinates sR).apply_symm_apply _
  refine ⟨r, a, g, ?_, Over.OverMorphism.ext hL.symm, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    change s.left ≫ Spec.map (CommRingCat.ofHom f) = s.left
    rw [hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext h0
  · apply (seidelTorusCoordinates (𝟙 S)).injective
    funext l
    apply Units.ext
    rw [seidelTorusCoordinates_map s constantCoeff hs, hg]
    by_cases h : l = b
    · subst l
      simp only [if_true]
      exact hcu
    · simp only [if_neg h, hx l h]
      exact map_one _
  · apply (seidelTorusCoordinates sK).injective
    funext l
    apply Units.ext
    rw [map_mul, Pi.mul_apply, Units.val_mul,
      seidelTorusCoordinates_map i (algebraMap R₀ K) rfl,
      seidelTorusCoordinates_map a L rfl, hg, hz]
    by_cases h : l = b
    · simp only [if_pos h, show L (algebraMap R₀ K t) = algebraMap R₀ K (f t)
        from IsFractionRing.lift_algebraMap hw t, hm, map_mul]
    · simp [h]
end HodgeAtoms

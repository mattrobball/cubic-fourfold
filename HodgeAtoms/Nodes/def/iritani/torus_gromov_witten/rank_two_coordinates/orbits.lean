module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

attribute [local instance high] Pi.mulAction SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul
set_option cleanup.letToHave false

/-- For the rank-two torus associated bundle, the orbit map from `TorusVectors Bool s × X` to
the associated bundle has fibers equal to the `(C*)^2`-orbits and is surjective on complex
points. -/
theorem rankTwoAssociatedBundle_orbits
    (s : ℕ) (U B : Over S) [ModObj (G₂).X U]
    (π : U ⟶ B) [hTorsor : IsFppfGTorsor (G := (G₂).X) π]
    (coordinates : ComplexPoint U ≃ₜ TorusVectors Bool s)
    (hCoordEquiv : ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (u : ComplexPoint U),
      coordinates (lift g u ≫ γ[(G₂).X, U]) =
        (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g
          ⟨finTwoEquiv.symm i⟩) • coordinates u)
    (X : SmoothProjectiveComplexVariety) [ModObj (G₂).X X.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint X.over)]
    (hActX : ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (x : ComplexPoint X.over),
      (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g
        ⟨finTwoEquiv.symm i⟩) • x = lift g x ≫ γ[(G₂).X, X.over])
    (Y : Over B.left) (cover : U ⊗ X.over ⟶ (Over.map B.hom).obj Y)
    (hAss : IsAlgebraicAssociatedBundle (ModObj.smul (M := (G₂).X) (X := U))
      (ModObj.smul (M := (G₂).X) (X := X.over)) π Y cover) :
    let f : TorusVectors Bool s → ComplexPoint X.over →
        ComplexPoint ((Over.map B.hom).obj Y) :=
      fun u x => lift (coordinates.symm u) x ≫ cover
    (∀ (u : TorusVectors Bool s) (x : ComplexPoint X.over)
        (v : TorusVectors Bool s) (y : ComplexPoint X.over),
        f u x = f v y ↔ ∃ t : Bool → ℂˣ, t • v = u ∧ t • y = x) ∧
    ∀ z : ComplexPoint ((Over.map B.hom).obj Y), ∃ u x, f u x = z := by
  dsimp only
  obtain ⟨hpb, hinv⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAss
  have _ : Surjective π.left := hTorsor.isSurjective
  have _ : LocallyOfFinitePresentation π.left := hTorsor.locallyOfFinitePresentation
  have hpi_surj : ∀ b : ComplexPoint B, ∃ u : ComplexPoint U, Point.map π u = b :=
    exists_complexPoint_lift_of_surjective π
  let mkG : (Bool → ℂˣ) → (𝟙_ (Over S) ⟶ (G₂).X) := fun t =>
    (SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2))).symm
      (fun j => t (finTwoEquiv j.down))
  have hmkG_pt : ∀ (t : Bool → ℂˣ) (i : Bool),
      SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) (mkG t)
        ⟨finTwoEquiv.symm i⟩ = t i := by
    intro t i
    simp [mkG]
  have hcoord_mkG : ∀ (t : Bool → ℂˣ),
      (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) (mkG t)
        ⟨finTwoEquiv.symm i⟩) = t := fun t => funext (hmkG_pt t)
  have hcoord_symm_smul : ∀ (t : Bool → ℂˣ) (z : TorusVectors Bool s),
      coordinates.symm (t • z) = lift (mkG t) (coordinates.symm z) ≫ γ[(G₂).X, U] := by
    intro t z
    apply coordinates.injective
    rw [coordinates.apply_symm_apply, hCoordEquiv, coordinates.apply_symm_apply,
      hcoord_mkG t]
  have hf_wd : ∀ (t : Bool → ℂˣ) (v : TorusVectors Bool s) (y : ComplexPoint X.over),
      lift (coordinates.symm (t • v)) (t • y) ≫ cover =
        lift (coordinates.symm v) y ≫ cover := by
    intro t v y
    rw [hcoord_symm_smul]
    have hty : t • y = lift (mkG t) y ≫ γ[(G₂).X, X.over] := by
      have h := hActX (mkG t) y
      rwa [hcoord_mkG t] at h
    rw [hty]
    change lift (lift (mkG t) (coordinates.symm v) ≫ γ[(G₂).X, U])
        (lift (mkG t) y ≫ γ[(G₂).X, X.over]) ≫ cover =
      lift (coordinates.symm v) y ≫ cover
    have hcomp : lift (lift (mkG t) (coordinates.symm v) ≫ γ[(G₂).X, U])
        (lift (mkG t) y ≫ γ[(G₂).X, X.over]) =
        lift (mkG t) (lift (coordinates.symm v) y) ≫
          lift ((G₂).X ◁ fst U X.over ≫ γ[(G₂).X, U])
            ((G₂).X ◁ snd U X.over ≫ γ[(G₂).X, X.over]) := by
      apply hom_ext
      · rw [lift_fst, Category.assoc, lift_fst, ← Category.assoc, lift_whiskerLeft, lift_fst]
      · rw [lift_snd, Category.assoc, lift_snd, ← Category.assoc, lift_whiskerLeft, lift_snd]
    rw [hcomp, Category.assoc, hinv, lift_snd_assoc]
  have hf_inj : ∀ (u : TorusVectors Bool s) (x : ComplexPoint X.over)
      (v : TorusVectors Bool s) (y : ComplexPoint X.over),
      lift (coordinates.symm u) x ≫ cover = lift (coordinates.symm v) y ≫ cover →
        ∃ t : Bool → ℂˣ, t • v = u ∧ t • y = x := by
    intro u x v y hcov
    have hpi : Point.map π (coordinates.symm u) = Point.map π (coordinates.symm v) := by
      change coordinates.symm u ≫ π = coordinates.symm v ≫ π
      have h1 := congrArg
        (· ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)) hcov
      change (lift (coordinates.symm u) x ≫ cover) ≫
          (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) =
        (lift (coordinates.symm v) y ≫ cover) ≫
          (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) at h1
      rw [Category.assoc, Category.assoc, hpb.w, lift_fst_assoc, lift_fst_assoc] at h1
      exact h1
    obtain ⟨g, hg, _⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := (G₂).X) π
      (coordinates.symm v) (coordinates.symm u) hpi.symm
    let t : Bool → ℂˣ := fun i =>
      SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g ⟨finTwoEquiv.symm i⟩
    have ht1 : t • v = u := by
      have h1 := congrArg coordinates hg
      change coordinates (lift g (coordinates.symm v) ≫ γ[(G₂).X, U]) =
        coordinates (coordinates.symm u) at h1
      rw [hCoordEquiv, coordinates.apply_symm_apply, coordinates.apply_symm_apply] at h1
      exact h1
    have hcov2 : lift (coordinates.symm u) (t • y) ≫ cover =
        lift (coordinates.symm u) x ≫ cover := by
      have hwd : lift (coordinates.symm u) (t • y) ≫ cover =
          lift (coordinates.symm v) y ≫ cover := by
        rw [← ht1]
        exact hf_wd t v y
      exact hwd.trans hcov.symm
    have heq_ux : lift (coordinates.symm u) (t • y) = lift (coordinates.symm u) x :=
      hpb.hom_ext hcov2 (by rw [lift_fst, lift_fst])
    have ht2 : t • y = x := by
      have h := congrArg (· ≫ snd U X.over) heq_ux
      rw [lift_snd, lift_snd] at h
      exact h
    exact ⟨t, ht1, ht2⟩
  have hf_surj : ∀ z : ComplexPoint ((Over.map B.hom).obj Y),
      ∃ u x, lift (coordinates.symm u) x ≫ cover = z := by
    intro y
    let b : ComplexPoint B :=
      Point.map (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) y
    obtain ⟨u, hu⟩ := hpi_surj b
    let ux : ComplexPoint (U ⊗ X.over) := hpb.lift y u hu.symm
    have hfst : ux ≫ fst U X.over = u := hpb.lift_snd y u hu.symm
    have hcov : ux ≫ cover = y := hpb.lift_fst y u hu.symm
    let x : ComplexPoint X.over := ux ≫ snd U X.over
    have hux : lift u x = ux := by
      apply hom_ext
      · rw [lift_fst, hfst]
      · rw [lift_snd]
    refine ⟨coordinates u, x, ?_⟩
    rw [coordinates.symm_apply_apply, hux]
    exact hcov
  constructor
  · intro u x v y
    constructor
    · exact hf_inj u x v y
    · rintro ⟨t, htv, hty⟩
      rw [← htv, ← hty]
      exact hf_wd t v y
  · exact hf_surj

end HodgeAtoms

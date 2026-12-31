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

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.orbits
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.quotient
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.compact
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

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

/-- Rank-two coordinates identify the complex points of both the torsor base
and the associated bundle with the corresponding finite Borel spaces. -/
theorem exists_rankTwoAssociatedBundleChart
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
      (ModObj.smul (M := (G₂).X) (X := X.over)) π Y cover) 
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint X.over)]
    [T2Space (ComplexPoint B)] [T2Space (ComplexPoint ((Over.map B.hom).obj Y))] :
    ∃ (eB : ComplexPoint B ≃ₜ torusBorelApproximation Bool PUnit.{1} s)
      (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ
        torusBorelApproximation Bool (ComplexPoint X.over) s),
      ∀ z : ComplexPoint U,
        eB (z ≫ π) = TauCeti.BalancedProduct.mk (Bool → ℂˣ) (coordinates z) PUnit.unit ∧
        ∀ x : ComplexPoint X.over, eY (lift z x ≫ cover) =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (coordinates z) x := by
  have : CompactSpace (torusBorelApproximation Bool PUnit.{1} s) :=
    compactSpace_torusBorelApproximation Bool PUnit.{1} s
  have : CompactSpace (torusBorelApproximation Bool (ComplexPoint X.over) s) :=
    compactSpace_torusBorelApproximation Bool (ComplexPoint X.over) s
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
  have hpi_smul : ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (u : ComplexPoint U),
      Point.map π (lift g u ≫ γ[(G₂).X, U]) = Point.map π u := by
    intro g u
    change (lift g u ≫ γ[(G₂).X, U]) ≫ π = u ≫ π
    rw [Category.assoc, hTorsor.actOver, lift_snd_assoc]
  -- 1. Build `eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s`.
  let fB_raw : TorusVectors Bool s × PUnit.{1} → ComplexPoint B :=
    fun p => Point.map π (coordinates.symm p.1)
  have hfB_cont : Continuous fB_raw :=
    (Point.continuous_map π).comp (coordinates.symm.continuous.comp continuous_fst)
  have hfB_wd : ∀ (t : Bool → ℂˣ) (z : TorusVectors Bool s) (p : PUnit.{1}),
      fB_raw (t • z, t • p) = fB_raw (z, p) := fun t z _ => by
    dsimp [fB_raw]
    rw [hcoord_symm_smul, hpi_smul]
  have hfB_inj : ∀ (z₁ : TorusVectors Bool s) (p₁ : PUnit.{1})
      (z₂ : TorusVectors Bool s) (p₂ : PUnit.{1}),
      fB_raw (z₁, p₁) = fB_raw (z₂, p₂) → ∃ t : Bool → ℂˣ, t • z₂ = z₁ ∧ t • p₂ = p₁ := by
    intro z₁ p₁ z₂ p₂ hp
    obtain ⟨g, hg, _⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := (G₂).X) π
      (coordinates.symm z₂) (coordinates.symm z₁) hp.symm
    refine ⟨fun i => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g ⟨finTwoEquiv.symm i⟩, ?_, Subsingleton.elim _ _⟩
    have h1 := congrArg coordinates hg
    change coordinates (lift g (coordinates.symm z₂) ≫ γ[(G₂).X, U]) =
      coordinates (coordinates.symm z₁) at h1
    rw [hCoordEquiv, coordinates.apply_symm_apply,
      coordinates.apply_symm_apply] at h1
    exact h1
  have hfB_surj : ∀ b : ComplexPoint B, ∃ p, fB_raw p = b := by
    intro b
    obtain ⟨u, hu⟩ := hpi_surj b
    exact ⟨(coordinates u, PUnit.unit), by dsimp [fB_raw]; rw [coordinates.symm_apply_apply, hu]⟩
  obtain ⟨eB,heB⟩ := exists_torusBorelHomeo_of_quotient Bool s fB_raw hfB_cont hfB_wd hfB_inj hfB_surj
  let fY_raw : TorusVectors Bool s × ComplexPoint X.over →
      ComplexPoint ((Over.map B.hom).obj Y) :=
    fun p => Point.map cover (lift (coordinates.symm p.1) p.2)
  have hfY_cont : Continuous fY_raw := by
    have heq : fY_raw = (Point.map cover) ∘ (analyticProductCompatibility U X.over).symm ∘
        (fun p : TorusVectors Bool s × ComplexPoint X.over =>
          (coordinates.symm p.1, p.2)) := by
      funext ⟨z, x⟩
      dsimp [fY_raw]
      congr 1
    rw [heq]
    exact (Point.continuous_map cover).comp
      ((analyticProductCompatibility U X.over).symm.continuous.comp
        ((coordinates.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨horb,hsur⟩ := rankTwoAssociatedBundle_orbits s U B π coordinates hCoordEquiv
    X hActX Y cover hAss
  obtain ⟨eY,heY⟩ := exists_torusBorelHomeo_of_quotient Bool s fY_raw hfY_cont
    (fun t u x => (horb _ _ _ _).mpr ⟨t,rfl,rfl⟩)
    (fun u x v y => (horb u x v y).mp)
    (by intro z; obtain ⟨u,x,h⟩ := hsur z; exact ⟨(u,x),h⟩)
  refine ⟨eB,eY,fun z => ⟨?_,fun x => ?_⟩⟩
  · change eB (Point.map π z) = _
    simpa only [fB_raw, Homeomorph.symm_apply_apply] using heB (coordinates z) PUnit.unit
  · change eY (Point.map cover (lift z x)) = _
    simpa only [fY_raw, Homeomorph.symm_apply_apply] using heY (coordinates z) x

end HodgeAtoms

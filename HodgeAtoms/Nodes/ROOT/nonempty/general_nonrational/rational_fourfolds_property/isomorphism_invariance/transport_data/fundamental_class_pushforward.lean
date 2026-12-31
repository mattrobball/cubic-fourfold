module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_fiber_pushforward
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Pushforward along a compatible isomorphism of smooth connected projective complex varieties
carries the integral complex fundamental class of `Y` to that of `Y'`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.fundamental_class_pushforward"]
theorem fundamentalClass_pushforward_of_iso
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom] [SmoothOfRelativeDimension N Y'.over.hom] :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    Singular.homologyMap ℤ (2 * N) eTop
        (Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y.over))) =
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y'.over)) := by
  intro eTop
  let f : Y.over ⟶ Y'.over := Over.homMk e.hom he
  have heInv : e.inv ≫ Y.structureMap = Y'.structureMap := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  let fInv : Y'.over ⟶ Y.over := Over.homMk e.inv heInv
  have hf_comp : f ≫ fInv = 𝟙 Y.over := Over.OverMorphism.ext e.hom_inv_id
  have hfInv_comp : fInv ≫ f = 𝟙 Y'.over := Over.OverMorphism.ext e.inv_hom_id
  have hmap_left : ∀ x : ComplexPoint Y.over, Point.map fInv (Point.map f x) = x := fun x => by
    have h : (complexAnalytification.map f ≫ complexAnalytification.map fInv) =
        𝟙 (complexAnalytification.obj Y.over) := by
      rw [← complexAnalytification.map_comp, hf_comp, complexAnalytification.map_id]
    exact congrArg (fun g => g.hom x) h
  have hmap_right : ∀ y : ComplexPoint Y'.over, Point.map f (Point.map fInv y) = y := fun y => by
    have h : (complexAnalytification.map fInv ≫ complexAnalytification.map f) =
        𝟙 (complexAnalytification.obj Y'.over) := by
      rw [← complexAnalytification.map_comp, hfInv_comp, complexAnalytification.map_id]
    exact congrArg (fun g => g.hom y) h
  have hMDiff : ∀ {A B : Over (Spec (CommRingCat.of ℂ))} [SmoothOfRelativeDimension N A.hom]
      [SmoothOfRelativeDimension N B.hom] (g : A ⟶ B),
      MDifferentiable 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) (Point.map g) := by
    intro A B _ _ g
    have hCont : ContMDiff 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) ∞ (Point.map g) := by
      intro z
      refine (contMDiffAt_iff (I := 𝓘(ℂ, Fin N → ℂ)) (I' := 𝓘(ℂ, Fin N → ℂ))).2
        ⟨(Point.continuous_map g).continuousAt, ?_⟩
      have hz := ComplexPoint.mem_localChart_source A N z
      have ha := ComplexPoint.analyticAt_localChart_symm_map A B g N N z
        ((ComplexPoint.localChart A N z).map_source hz)
        (by rw [(ComplexPoint.localChart A N z).left_inv hz]; exact ComplexPoint.mem_localChart_source B N _)
      have hSource : chartAt (Fin N → ℂ) z = ComplexPoint.localChart A N z := rfl
      have hTarget : chartAt (Fin N → ℂ) (Point.map g z) =
          ComplexPoint.localChart B N (Point.map g z) := rfl
      convert ha.contDiffAt.contDiffWithinAt
      · rw [extChartAt_coe, extChartAt_coe_symm, hSource, hTarget]
        simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
      · rw [extChartAt_coe, hSource]
        simp [modelWithCornersSelf_coe]
    exact hCont.mdifferentiable (by simp)
  have hConnY' : ConnectedSpace (ComplexPoint Y'.over) :=
    (analytic_manifold_orientation_fundamental_class N Y'.over).1.2.1
  obtain ⟨y₀⟩ := hConnY'.toNonempty
  have : Unique {x : ComplexPoint Y.over // Point.map f x = y₀} :=
    { default := ⟨Point.map fInv y₀, hmap_right y₀⟩
      uniq := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        dsimp only
        rw [← hx, hmap_left] }
  have hcard : Nat.card {x : ComplexPoint Y.over // Point.map f x = y₀} = 1 := Nat.card_unique
  have hreg : ∀ x : ComplexPoint Y.over, Point.map f x = y₀ →
      Function.Bijective (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) (Point.map f) x) := by
    intro x _
    have h1 := mfderiv_comp x (hMDiff fInv (Point.map f x)) (hMDiff f x)
    have h2 := mfderiv_comp (Point.map f x) (hMDiff f (Point.map fInv (Point.map f x)))
      (hMDiff fInv (Point.map f x))
    rw [show (Point.map fInv ∘ Point.map f) = id from funext hmap_left, mfderiv_id] at h1
    rw [hmap_left x, show (Point.map f ∘ Point.map fInv) = id from funext hmap_right, mfderiv_id] at h2
    refine ⟨fun a b hab => ?_, fun b => ⟨mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) (Point.map fInv) (Point.map f x) b, ?_⟩⟩
    · have ha : a = mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) (Point.map fInv) (Point.map f x)
          (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) (Point.map f) x a) :=
        congrArg (fun L : TangentSpace 𝓘(ℂ, Fin N → ℂ) x →L[ℂ] TangentSpace 𝓘(ℂ, Fin N → ℂ) x => L a) h1
      have hb : b = mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) (Point.map fInv) (Point.map f x)
          (mfderiv 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) (Point.map f) x b) :=
        congrArg (fun L : TangentSpace 𝓘(ℂ, Fin N → ℂ) x →L[ℂ] TangentSpace 𝓘(ℂ, Fin N → ℂ) x => L b) h1
      rw [ha, hb, hab]
    · exact (congrArg (fun L : TangentSpace 𝓘(ℂ, Fin N → ℂ) (Point.map f x) →L[ℂ]
          TangentSpace 𝓘(ℂ, Fin N → ℂ) (Point.map f x) => L b) h2).symm
  have hint := holomorphic_regular_fiber_pushforward N Y.over Y'.over f y₀ 1 hcard hreg
  have hY : Classical.choose (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class N Y.over).2.2.2) =
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y.over)) := by
    have hspecI := Classical.choose_spec (ExistsUnique.exists (integral_complex_fundamental_class N Y.over))
    have hspecA := Classical.choose_spec (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class N Y.over).2.2.2)
    exact (integral_complex_fundamental_class N Y.over).unique hspecA hspecI
  have hY' : Classical.choose (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class N Y'.over).2.2.2) =
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y'.over)) := by
    have hspecI := Classical.choose_spec (ExistsUnique.exists (integral_complex_fundamental_class N Y'.over))
    have hspecA := Classical.choose_spec (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class N Y'.over).2.2.2)
    exact (integral_complex_fundamental_class N Y'.over).unique hspecA hspecI
  have hint' : Singular.homologyMap ℤ (2 * N) eTop
      (Classical.choose (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class N Y.over).2.2.2)) =
      Classical.choose (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class N Y'.over).2.2.2) := by
    rw [one_smul] at hint
    exact hint
  rw [← hY, ← hY']
  exact hint'

end HodgeAtoms

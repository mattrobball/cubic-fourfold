module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_pull_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.eigen_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_exact_equivariance
public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- At a fixed family in an invariant fibre, the base character acts on
the first term of the conormal sequence. Every conormal eigenvector in
the fibre of weight separated from this character lifts equivariantly. -/
theorem seidelEndConormalEigen {F W E : Over S} (s : F ⟶ W) (j : W ⟶ E)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left] [IsClosedImmersion (s ≫ j).left]
    (hs : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion s.left)
    {P : Scheme.{0}} (π : E.left ⟶ P) (z : S ⟶ P) [IsClosedImmersion z]
    (sq : IsPullback j.left W.hom π z)
    (aE : E.left ⟶ E.left) (aW : W.left ⟶ W.left) (a : P ⟶ P)
    (hp : aW ≫ W.hom = W.hom) (ha : aE ≫ π = π ≫ a)
    (ca : z ≫ a = 𝟙 _ ≫ z) (cb : z ≫ 𝟙 _ = 𝟙 _ ≫ z)
    (x : Γ(S, ⊤)) (he : conormalSquareMap ca = conormalSquareMap cb ≫
      globalSectionsSmul z.conormal.obj x)
    (caE : (s ≫ j).left ≫ aE = 𝟙 _ ≫ (s ≫ j).left)
    (caW : s.left ≫ aW = 𝟙 _ ≫ s.left)
    (caJ : j.left ≫ aE = aW ≫ j.left) :
    let α := conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.left)
        (Category.comp_id (s.left ≫ j.left))
    let β := (pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
        conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
          (Category.id_comp (s.left ≫ j.left)).symm
    let A := (pullbackId F.left).inv.app (s ≫ j).left.conormal.obj ≫ conormalSquareMap caE
    let B := (pullbackId F.left).inv.app s.left.conormal.obj ≫ conormalSquareMap caW
    let y := F.hom.appTop x
    (α ≫ A = globalSectionsSmul _ y ≫ α) ∧
      ∀ (K : F.left.Modules) (r : Γ(F.left, ⊤)), IsUnit (r - y) →
        ∀ l : K ⟶ s.left.conormal.obj, l ≫ B = globalSectionsSmul K r ≫ l →
        ∃ m : K ⟶ (s ≫ j).left.conormal.obj,
          m ≫ β = l ∧ m ≫ A = globalSectionsSmul K r ≫ m := by
  intro α β A B y
  have cbE : (s ≫ j).left ≫ 𝟙 _ = 𝟙 _ ≫ (s ≫ j).left := by simp
  have cbW : s.left ≫ 𝟙 _ = 𝟙 _ ≫ s.left := by simp
  have cbJ : j.left ≫ 𝟙 _ = 𝟙 _ ≫ j.left := by simp
  obtain ⟨hα, hβ⟩ := seidelEndConormalEquivariance s j aE aW caE caW caJ
  obtain ⟨hα', _⟩ := seidelEndConormalEquivariance s j _ _ cbE cbW cbJ
  have hP := seidelEndPullCharacter s.left j.left W.hom π z sq aE aW a hp ha ca cb x he caW caJ cbJ
  have hy : s.left.appTop (W.hom.appTop x) = y := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, s.w]
  rw [hy] at hP
  have hid : (pullbackId F.left).inv.app (s ≫ j).left.conormal.obj ≫
      conormalSquareMap cbE = 𝟙 _ := by
    have : IsClosedImmersion (𝟙 E.left) :=
      MorphismProperty.of_isIso (@AlgebraicGeometry.IsClosedImmersion) (𝟙 E.left)
    have := bigJFixed_conormal_epi cbE
    apply (cancel_epi (conormalSquareMap cbE)).mp
    erw [Category.comp_id]
    exact conormalSquareMap_comp_fixed cbE (Category.comp_id _) (Category.id_comp _)
  have hn {U V : F.left.Modules} (v : U ⟶ V) :
      v ≫ (pullbackId F.left).inv.app V =
      (pullbackId F.left).inv.app U ≫ (pullback (𝟙 F.left)).map v :=
    (pullbackId F.left).inv.naturality v
  have hz : α ≫ A = globalSectionsSmul _ y ≫ α := by
    have hcomp : (pullback (𝟙 F.left)).map α ≫ conormalSquareMap caE =
        (pullback (𝟙 F.left)).map α ≫ conormalSquareMap cbE ≫ globalSectionsSmul _ y := by
      rw [← Category.assoc]
      exact hα.symm.trans (by
        rw [hP, Category.assoc, globalSectionsSmul_naturality α y, ← Category.assoc, hα']
        rfl)
    change α ≫ (pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
        conormalSquareMap caE = _
    rw [← Category.assoc, hn α, Category.assoc, hcomp, ← Category.assoc,
      ← hn α, Category.assoc, ← Category.assoc _ (conormalSquareMap cbE)]
    have hid' : (pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
        conormalSquareMap cbE = 𝟙 ((s.left ≫ j.left).conormal.obj) := hid
    rw [hid', Category.id_comp, globalSectionsSmul_naturality]
    rfl
  refine ⟨hz, ?_⟩
  have hq : A ≫ β = β ≫ B := by
    change ((pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
      conormalSquareMap caE) ≫ β = _
    rw [Category.assoc, hβ, ← Category.assoc]
    exact (congrArg (fun k => k ≫ conormalSquareMap caW) (hn β).symm).trans
      (Category.assoc _ _ _)
  obtain ⟨w, hSE, _⟩ := conormalSequence_shortExact_locallySplit s.left j.left hs
  have : Epi β := hSE.epi_g
  intro K r hr l hl
  exact seidelCotangentEigenLift α β w hSE.exact A B hq r y hr hz l hl

end HodgeAtoms

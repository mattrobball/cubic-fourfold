module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Data.Complex.Basic
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.MapDifferenceLiftUniqueness
public import StacksFrontier.AlgebraicGeometry.Conormal.SquareFlatIso
public import StacksFrontier.AlgebraicGeometry.Conormal.SequenceExact
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.spine_zero_bound_degree

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry MonoidalCategory
open Stacks.Thickenings Stacks.RingedSpaceModuleAdjunction
open Stacks.AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory.Limits

/-- A section determined by its reduction and two values intertwines automorphisms
that preserve those data. -/
theorem seidelDualConjugate {D P E S : Scheme.{0}} (σ : D ⟶ S) (p : P ⟶ S)
    (π : E ⟶ P) (m : pullback σ p ⟶ E) (hm : m ≫ π = pullback.snd σ p)
    (r : S ⟶ D) (R : P ⟶ pullback σ p) (hr : R ≫ pullback.fst σ p = p ≫ r)
    (hr' : R ≫ pullback.snd σ p = 𝟙 _) (z w : D ⟶ pullback σ p)
    (uniq : ∀ b : pullback σ p ⟶ E, b ≫ π = pullback.snd σ p →
      R ≫ b = R ≫ m → z ≫ b = z ≫ m → w ≫ b = w ≫ m → b = m)
    (A : E ⟶ E) (B : P ⟶ P) [IsIso A] [IsIso B] (hab : A ≫ π = π ≫ B)
    (hp : B ≫ p = p) (hc : (R ≫ m) ≫ A = B ≫ R ≫ m)
    (hz : (z ≫ m) ≫ A = z ≫ m) (hw : (w ≫ m) ≫ A = w ≫ m) :
    ∀ (x y : D ⟶ pullback σ p), x ≫ pullback.fst σ p = y ≫ pullback.fst σ p →
      (x ≫ pullback.snd σ p) ≫ B = y ≫ pullback.snd σ p → (x ≫ m) ≫ A = y ≫ m := by
  let C := pullback.lift (pullback.fst σ p) (pullback.snd σ p ≫ B)
    (by rw [pullback.condition, Category.assoc, hp])
  have hC {T : Scheme.{0}} (x y : T ⟶ pullback σ p)
      (h : x ≫ pullback.fst σ p = y ≫ pullback.fst σ p)
      (h' : (x ≫ pullback.snd σ p) ≫ B = y ≫ pullback.snd σ p) : x ≫ C = y := by
    apply pullback.hom_ext
    · rw [Category.assoc, show C ≫ pullback.fst σ p = _ from pullback.lift_fst _ _ _, h]
    · rw [Category.assoc, show C ≫ pullback.snd σ p = _ from pullback.lift_snd _ _ _,
        ← Category.assoc, h']
  have fixed (v : D ⟶ pullback σ p) (h : (v ≫ m) ≫ A = v ≫ m) :
      v ≫ C ≫ m ≫ inv A = v ≫ m := by
    have he := congrArg (· ≫ π) h
    simp only [Category.assoc, hab] at he
    have hv : v ≫ C = v := hC v v rfl (by
      rw [← hm, Category.assoc, Category.assoc]
      exact he)
    rw [← Category.assoc, hv, ← Category.assoc, IsIso.comp_inv_eq, h]
  have he : C ≫ m ≫ inv A = m := by
    refine uniq _ ?_ ?_ (fixed z hz) (fixed w hw)
    · rw [← cancel_mono B, Category.assoc, Category.assoc, Category.assoc, ← hab,
          IsIso.inv_hom_id_assoc, hm,
          show C ≫ pullback.snd σ p = _ from pullback.lift_snd _ _ _
          ]
    · have hR : R ≫ C = B ≫ R := hC _ _ (by rw [hr, Category.assoc, hr, ← Category.assoc, hp])
        (by rw [hr', Category.assoc, hr', Category.id_comp, Category.comp_id])
      rw [← Category.assoc, hR, Category.assoc, ← Category.assoc R, ← Category.assoc,
        IsIso.comp_inv_eq, hc]
  intro x y h h'
  rw [← Category.assoc, IsIso.comp_inv_eq] at he
  rw [← hC x y h h', Category.assoc x C, he, Category.assoc]
end HodgeAtoms

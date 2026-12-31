module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_line_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_conormal_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_at_point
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
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "D" => Spec (CommRingCat.of (DualNumber ℂ))
local notation "red" => Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

theorem seidelDualDifference {P Q E B : Scheme.{0}} (i : P ⟶ Q) [IsClosedImmersion i]
    (hsq : i.ker ^ 2 = ⊥) (f : E ⟶ B) (c : P ⟶ E) (a b : Q ⟶ E)
    (hf : b ≫ f = a ≫ f) (ha : i ≫ a = c) (hb : i ≫ b = c)
    (h : diagonalConormalSheafMap hf ha hb = 0) : a = b := by
  symm
  apply eq_of_liftDifferenceDerivation_d_eq_zero hsq hf ha hb
  intro V s
  have ht : (modulePullbackPushforwardAdjunction c.toLRSHom.toShHom).homEquiv _ _
      (diagonalConormalSheafMap hf ha hb) = 0 := by
    rw [h]
    exact (modulePullbackPushforwardAdjunction c.toLRSHom.toShHom).homAddEquiv_zero _ _
  unfold liftDifferenceDerivation
  rw [ht]
  rfl

theorem seidelDualRigidity {P Q E B : Scheme.{0}} (i : P ⟶ Q) [IsClosedImmersion i]
    (p : P ⟶ S) (q : Q ⟶ D) [Flat q] (sq : IsPullback i p q red)
    (f : E ⟶ B) (c : P ⟶ E) (a b : Q ⟶ E) (hf : b ≫ f = a ≫ f)
    (ha : i ≫ a = c) (hb : i ≫ b = c)
    (x y : S ⟶ P) (hne : Disjoint (Set.range x) (Set.range y))
    (z w : D ⟶ Q) (hx : x ≫ p = 𝟙 _) (hy : y ≫ p = 𝟙 _)
    (hz : z ≫ q = 𝟙 _) (hw : w ≫ q = 𝟙 _)
    (h₀ : red ≫ z = x ≫ i) (h₁ : red ≫ w = y ≫ i)
    (he₀ : z ≫ a = z ≫ b) (he₁ : w ≫ a = w ≫ b)
    (e : projectiveLine ℂ ≅ P)
    {J : Type} [Fintype J] (L : J → InvertibleSheaf P)
    (hd : ∀ j, -1 ≤ ((InvertibleSheaf.pullback e.hom).obj (L j)).eulerDegree ℂ)
    (d : (Scheme.Modules.pullback c).obj (relativeDifferentials f) ≅
      Limits.biproduct fun j => (L j).obj) : a = b := by
  obtain ⟨hsq, ⟨u⟩⟩ := seidelDualConormalUnit i p q sq
  have hₓ := seidelDualAtPoint i p q sq f c a b hf ha hb x z hx hz h₀ he₀
  have hᵧ := seidelDualAtPoint i p q sq f c a b hf ha hb y w hy hw h₁ he₁
  apply seidelDualDifference i hsq f c a b hf ha hb
  apply (cancel_mono u.hom).mp
  apply (cancel_epi d.inv).mp
  apply Limits.biproduct.hom_ext'
  intro j
  simp only [Limits.comp_zero, Limits.zero_comp]
  apply seidelDualLineZero e (L j) (hd j) x y hne
  · simp only [CategoryTheory.Functor.map_comp, hₓ, Limits.zero_comp, Limits.comp_zero]
  · simp only [CategoryTheory.Functor.map_comp, hᵧ, Limits.zero_comp, Limits.comp_zero]


open CategoryTheory.Limits in
theorem seidelDualSectionRigidity {P E B : Scheme.{0}} (p : P ⟶ S) [Flat p]
    (σ : D ⟶ S) (hr : red ≫ σ = 𝟙 S)
    (f : E ⟶ B) (c : P ⟶ E) (a b : pullback σ p ⟶ E) (hf : b ≫ f = a ≫ f)
    (ha : pullback.lift (p ≫ red) (𝟙 P) (by rw [Category.assoc, hr, Category.comp_id, Category.id_comp] : (p ≫ red) ≫ σ = 𝟙 P ≫ p) ≫ a = c)
    (hb : pullback.lift (p ≫ red) (𝟙 P) (by rw [Category.assoc, hr, Category.comp_id, Category.id_comp] : (p ≫ red) ≫ σ = 𝟙 P ≫ p) ≫ b = c)
    (z w : D ⟶ pullback σ p) (hne : Disjoint (Set.range z) (Set.range w))
    (hz : z ≫ pullback.fst σ p = 𝟙 _) (hw : w ≫ pullback.fst σ p = 𝟙 _)
    (he₀ : z ≫ a = z ≫ b) (he₁ : w ≫ a = w ≫ b)
    (e : projectiveLine ℂ ≅ P)
    {J : Type} [Fintype J] (L : J → InvertibleSheaf P)
    (hd : ∀ j, -1 ≤ ((InvertibleSheaf.pullback e.hom).obj (L j)).eulerDegree ℂ)
    (d : (Scheme.Modules.pullback c).obj (relativeDifferentials f) ≅
      Limits.biproduct fun j => (L j).obj) : a = b := by
  let i := pullback.lift (p ≫ red) (𝟙 P) (by rw [Category.assoc, hr, Category.comp_id, Category.id_comp] : (p ≫ red) ≫ σ = 𝟙 P ≫ p)
  have sq : IsPullback i p (pullback.fst σ p) red := by
    apply IsPullback.of_right _ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback σ p).flip
    rw [show i ≫ pullback.snd σ p = 𝟙 P from pullback.lift_snd _ _ _, hr]
    exact IsPullback.id_horiz p
  have hred : IsClosedImmersion red := by
    apply IsClosedImmersion.spec_of_surjective
    intro x
    exact ⟨⟨x,0⟩,rfl⟩
  have hi : IsClosedImmersion i := MorphismProperty.of_isPullback sq.flip hred
  let x (u : D ⟶ pullback σ p) := red ≫ u ≫ pullback.snd σ p
  have hu (u : D ⟶ pullback σ p) (h : u ≫ pullback.fst σ p = 𝟙 _) :
      x u ≫ p = 𝟙 S ∧ red ≫ u = x u ≫ i := by
    have H : x u ≫ p = 𝟙 S := by
      simp only [x, Category.assoc, ← pullback.condition, ← Category.assoc u, h, Category.id_comp, hr]
    refine ⟨H, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, h, Category.assoc, sq.w, ← Category.assoc, H, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, Category.assoc, show i ≫ pullback.snd σ p = 𝟙 P from pullback.lift_snd _ _ _, Category.comp_id]
  obtain ⟨hx,h₀⟩ := hu z hz
  obtain ⟨hy,h₁⟩ := hu w hw
  have hxy : Disjoint (Set.range (x z)) (Set.range (x w)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s,rfl⟩ ⟨t, ht⟩
    apply Set.disjoint_left.mp hne (show i (x z s) ∈ Set.range z from
      ⟨red s, congrArg (fun a : S ⟶ pullback σ p => a s) h₀⟩)
    rw [← ht]
    exact ⟨red t, congrArg (fun a : S ⟶ pullback σ p => a t) h₁⟩
  exact seidelDualRigidity i p _ sq f c a b hf ha hb _ _ hxy z w hx hy hz hw h₀ h₁ he₀ he₁ e L hd d

end HodgeAtoms

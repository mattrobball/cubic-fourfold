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
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "D" => Spec (CommRingCat.of (DualNumber ℂ))
local notation "red" => Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

open Stacks.Immersion

theorem seidelDualAtPoint {P Q E B : Scheme.{0}} (i : P ⟶ Q) [IsClosedImmersion i]
    (p : P ⟶ S) (q : Q ⟶ D) [Flat q] (sq : IsPullback i p q red)
    (f : E ⟶ B) (c : P ⟶ E) (a b : Q ⟶ E) (hf : b ≫ f = a ≫ f)
    (ha : i ≫ a = c) (hb : i ≫ b = c)
    (x : S ⟶ P) (z : D ⟶ Q) (hx : x ≫ p = 𝟙 _) (hz : z ≫ q = 𝟙 _)
    (h : red ≫ z = x ≫ i) (he : z ≫ a = z ≫ b) :
    (Scheme.Modules.pullback x).map (diagonalConormalSheafMap hf ha hb) = 0 := by
  have hred : IsClosedImmersion red := by
    apply IsClosedImmersion.spec_of_surjective
    intro v
    exact ⟨⟨v,0⟩,rfl⟩
  have hsq : IsPullback red (x ≫ p) (z ≫ q) red := by
    rw [hx, hz]
    exact (IsPullback.id_horiz red).flip
  have hflat : Flat (z ≫ q) := by rw [hz]; infer_instance
  have hbig := isIso_immersionConormalSheafMap_of_flat red red _ _ hsq
  have hi := isIso_immersionConormalSheafMap_of_flat i red p q sq
  have hxiso : IsIso (immersionConormalSheafMap red i x z (toShHom_square h)) := by
    rw [immersionConormalSheafMap_comp red i red x z h p q sq.w] at hbig
    have hi' := IsIso.of_isIso_comp_left
      ((modulePullbackComp x.toLRSHom.toShHom p.toLRSHom.toShHom).hom.app
        (Stacks.Conormal.conormalSheaf red))
      ((modulePullback x.toLRSHom.toShHom).map
        (immersionConormalSheafMap i red p q (toShHom_square sq.w)) ≫
        immersionConormalSheafMap red i x z (toShHom_square h))
    exact IsIso.of_isIso_comp_left
      ((modulePullback x.toLRSHom.toShHom).map
        (immersionConormalSheafMap i red p q (toShHom_square sq.w))) _
  have ht : z ≫ liftPair hf = (z ≫ a) ≫ Limits.pullback.diagonal f := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullback.diagonal_fst,
        liftPair_fst, Category.comp_id, he]
    · rw [Category.assoc, Category.assoc, Limits.pullback.diagonal_snd,
        liftPair_snd, Category.comp_id]
  have hxc : x ≫ c = red ≫ z ≫ a := by rw [← Category.assoc, h, Category.assoc, ha]
  have htot := immersionConormalSheafMap_comp red i (Limits.pullback.diagonal f)
    x z h c (liftPair hf) (liftPair_square hf ha hb)
  have hzero : immersionConormalSheafMap red (Limits.pullback.diagonal f)
      (x ≫ c) (z ≫ liftPair hf)
      (toShHom_square (square_comp h (liftPair_square hf ha hb))) = 0 := by
    have hsq' : 𝟙 D ≫ z ≫ liftPair hf = (z ≫ a) ≫ Limits.pullback.diagonal f := by
      rw [Category.id_comp, ht]
    have hv := immersionConormalSheafMap_comp red (𝟙 D) (Limits.pullback.diagonal f)
      red (𝟙 D) rfl (z ≫ a) (z ≫ liftPair hf) hsq'
    rw [Stacks.AlgebraicGeometry.immersionConormalSheafMap_self_eq_zero, Limits.comp_zero,
      Limits.comp_zero] at hv
    have transfer (u : S ⟶ E) (v : D ⟶ Limits.pullback f f)
        (comm : red ≫ v = u ≫ Limits.pullback.diagonal f)
        (hu : u = x ≫ c) (hv : v = z ≫ liftPair hf)
        (hz : immersionConormalSheafMap red (Limits.pullback.diagonal f)
          u v (toShHom_square comm) = 0) :
        immersionConormalSheafMap red (Limits.pullback.diagonal f)
          (x ≫ c) (z ≫ liftPair hf)
          (toShHom_square (square_comp h (liftPair_square hf ha hb))) = 0 := by
      subst u v
      exact hz
    exact transfer _ _ (square_comp (rfl : red ≫ 𝟙 D = red ≫ 𝟙 D) hsq')
      hxc.symm (Category.id_comp _) hv
  rw [htot] at hzero
  unfold diagonalConormalSheafMap
  rw [Functor.map_comp]
  have hv : (Scheme.Modules.pullback x).map
      (immersionConormalSheafMap i (Limits.pullback.diagonal f) c (liftPair hf)
        (toShHom_square (liftPair_square hf ha hb))) = 0 := by
    apply (cancel_mono (immersionConormalSheafMap red i x z (toShHom_square h))).mp
    apply (cancel_epi ((modulePullbackComp x.toLRSHom.toShHom c.toLRSHom.toShHom).hom.app
      (Stacks.Conormal.conormalSheaf (Limits.pullback.diagonal f)))).mp
    rw [Limits.zero_comp, Limits.comp_zero]
    exact hzero
  rw [hv, Limits.comp_zero]

end HodgeAtoms

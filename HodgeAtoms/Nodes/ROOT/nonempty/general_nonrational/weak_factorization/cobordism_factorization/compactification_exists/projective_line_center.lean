module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.zero_section_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.principal_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.whiskerLeft_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.pullback_twist
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.IdealPowerHomColimit.Restriction
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.Glue.PushForward

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- The square of a fixed morphism `s : X ⟶ Z` with the action map of a group is a pullback. -/
theorem isPullback_whiskerLeft_smul_of_fixed {C : Type*} [Category C]
    [CartesianMonoidalCategory C] {G X Z : C} [GrpObj G] [ModObj G Z] (s : X ⟶ Z)
    (hfix : (G ◁ s) ≫ γ[G, Z] = snd G X ≫ s) :
    IsPullback (G ◁ s) (snd G X) γ[G, Z] s := by
  let : ModObj G X := ModObj.trivialAction G X
  have hX : γ[G, X] = snd G X := rfl
  have : IsModHom G s := ⟨by rw [hX]; exact hfix.symm⟩
  have h := isPullback_smul (isPullback_whiskerLeft_snd G s) (fst G Z) (fst G Z ≫ ι[G])
    (by rw [← Hom.inv_def]; exact inv_mul_cancel _) (by rw [← Hom.inv_def]; exact mul_inv_cancel _)
  have e1 : ∀ W : C, ∀ [ModObj G W], fst G W • snd G W = γ[G, W] := by
    intro W _
    rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
  have e2 : ((G ◁ s) ≫ fst G Z) • snd G X = snd G X := by
    rw [whiskerLeft_fst, e1, hX]
  rw [e1, e2] at h
  exact h

/-- The ideal of a fixed closed subscheme has the same inverse image under the action and under the
projection. -/
theorem comap_ker_smul_eq_of_fixed {S : Scheme.{u}} {G X Z : Over S} [GrpObj G] [ModObj G Z]
    (s : X ⟶ Z) [IsClosedImmersion s.left] (hfix : (G ◁ s) ≫ γ[G, Z] = snd G X ≫ s) :
    s.left.ker.comap γ[G, Z].left = s.left.ker.comap (snd G Z).left := by
  have h1 := (isPullback_whiskerLeft_smul_of_fixed s hfix).map (Over.forget S)
  have h2 := (isPullback_whiskerLeft_snd G s).map (Over.forget S)
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback s.left h1).symm.trans
    (Scheme.IdealSheafData.ker_eq_comap_of_isPullback s.left h2)

/-- The centre `J + (s₀)` on the two-chart model `P` of the projective line over `Y`: it is
`J + (t)` on the first chart, the unit ideal on the second chart, supported on `s₀`, and invariant
under an action for which `s₀` is fixed and `r` is invariant. -/
@[blueprint "projective_line_center"]
theorem projectiveLine_center {S P Y : Scheme.{u}} (y : Y ⟶ S) (r : P ⟶ Y)
    (j0 j1 : AffineSpace PUnit Y ⟶ P) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (hj0 : j0 ≫ r = AffineSpace PUnit Y ↘ Y)
    (s0 : Y ⟶ P) [IsClosedImmersion s0] (hs0r : s0 ≫ r = 𝟙 Y)
    (hs0 : s0 = AffineSpace.homOfVector (𝟙 Y) 0 ≫ j0)
    (hr1 : Set.range j1 = (Set.range s0)ᶜ)
    (G : Over S) [GrpObj G] [ModObj G (Over.mk (r ≫ y))]
    (hinv : (γ[G, Over.mk (r ≫ y)]).left ≫ r = (snd G (Over.mk (r ≫ y))).left ≫ r)
    (hfix : ∀ s : Over.mk y ⟶ Over.mk (r ≫ y), s.left = s0 →
      (G ◁ s) ≫ γ[G, Over.mk (r ≫ y)] = snd G (Over.mk y) ≫ s)
    (J : Y.IdealSheafData) :
    (J.comap r ⊔ s0.ker).comap j0 = J.comap (AffineSpace PUnit Y ↘ Y) ⊔
        (specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y) ∧
      (J.comap r ⊔ s0.ker).comap j1 = ⊤ ∧
      (J.comap r ⊔ s0.ker).comap (γ[G, Over.mk (r ≫ y)]).left =
        (J.comap r ⊔ s0.ker).comap (snd G (Over.mk (r ≫ y))).left ∧
      s0.ker ≤ J.comap r ⊔ s0.ker := by
  refine ⟨?_, ?_, ?_, le_sup_right⟩
  · rw [Scheme.IdealSheafData.comap_sup, ← Scheme.IdealSheafData.comap_comp, hj0]
    congr 1
    subst hs0
    rw [Stacks.Hilbert.comap_ker_comp_of_isOpenImmersion]
    exact (ker_zeroSection_eq_ofIdealTop Y).trans (comap_coordIdeal Y).symm
  · refine top_le_iff.mp (le_trans ?_ (Scheme.IdealSheafData.comap_mono j1 le_sup_right))
    refine (Scheme.IdealSheafData.ext (funext fun U => ?_)).ge
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Stacks.AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_top_of_disjoint_support _ _ ?_,
      Ideal.comap_top]
    · rfl
    · rw [Scheme.Hom.support_ker, s0.isClosedEmbedding.isClosed_range.closure_eq,
        Set.disjoint_left]
      rintro _ ⟨a, -, rfl⟩
      have h : j1 a ∈ Set.range j1 := ⟨a, rfl⟩
      rw [hr1] at h
      exact h
  · have h : s0 ≫ r ≫ y = y := by rw [← Category.assoc, hs0r, Category.id_comp]
    rw [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_sup,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hinv]
    congr 1
    let s : Over.mk y ⟶ Over.mk (r ≫ y) := Over.homMk s0 h
    have : IsClosedImmersion s.left := ‹IsClosedImmersion s0›
    exact comap_ker_smul_eq_of_fixed s (hfix s rfl)

end HodgeAtoms

end

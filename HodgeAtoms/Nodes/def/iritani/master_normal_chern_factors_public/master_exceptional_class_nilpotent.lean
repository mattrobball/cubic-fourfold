module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import Mathlib.CategoryTheory.Monoidal.Ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
import TauCeti.AlgebraicTopology.Cohomology.Manifold

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry BigOperators TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The exceptional divisor class is a central nilpotent element of the cohomology
ring of the blowup. -/
@[blueprint "master_exceptional_class_nilpotent"]
theorem masterExceptionalClass_central_nilpotent
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) :
    let D : OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ :=
      DirectSum.of _ 2 (masterExceptionalDivisorClass X I g)
    (∀ y : OrdinaryCohomologyRing (ComplexPoint Bl[X,I]) ℂ, y * D = D * y) ∧ IsNilpotent D := by
  let F : Type := ComplexPoint Bl[X,I]
  let dClass : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    masterExceptionalDivisorClass X I g
  let D : OrdinaryCohomologyRing F ℂ :=
    DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 dClass
  change (∀ y : OrdinaryCohomologyRing F ℂ, y * D = D * y) ∧ IsNilpotent D
  -- `D` lies in the center of `OrdinaryCohomologyRing F ℂ` by graded commutativity.
  have hmul : ∀ {p q : ℕ}
      (a : ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p : Type))
      (b : ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)),
      DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) p a *
      DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) q b =
      DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (p + q)
        ((TopCat.of F).singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl a b) :=
    fun a b => (TopCat.of F).of_mul_of_singularCohomology (k := ℂ) a b
  have hof_cup : ∀ {p q n₁ n₂ : ℕ} (h₁ : p + q = n₁) (h₂ : p + q = n₂)
      (a : ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p : Type))
      (b : ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)),
      DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) n₁
        ((TopCat.of F).singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom p q n₁ h₁ a b) =
      DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) n₂
        ((TopCat.of F).singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom p q n₂ h₂ a b) := by
    intro p q n₁ n₂ h₁ h₂ a b
    subst h₁ h₂
    rfl
  have hD_center : ∀ y : OrdinaryCohomologyRing F ℂ, y * D = D * y := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of q b =>
      dsimp only [D]
      rw [hmul, hmul]
      have hcomm :
          (TopCat.of F).singularCup ℂ (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom q 2 (q + 2) rfl b dClass =
          (TopCat.of F).singularCup ℂ (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom 2 q (q + 2) (Nat.add_comm 2 q) dClass b := by
        have h := TopCat.singularCup_gradedComm_tensorUnit (TopCat.of F) ℂ
          (μ := (MonoidalCategory.leftUnitor _).hom)
          (by simp [CategoryTheory.MonoidalCategory.unitors_inv_equal])
          (Nat.add_comm 2 q) dClass b
        have heven : Even (2 * q) := ⟨q, by ring⟩
        rw [heven.neg_one_pow, one_zsmul] at h
        exact h
      rw [hcomm]
      exact hof_cup (Nat.add_comm 2 q) rfl dClass b
    | add y₁ y₂ ih₁ ih₂ =>
      rw [add_mul, mul_add, ih₁, ih₂]
  -- `D` is nilpotent by singular cohomology vanishing for the smooth projective blowup.
  have hD_nil : IsNilpotent D := by
    let d : ℕ := TopologicalSpace.dim X.left
    let : SmoothOfRelativeDimension d X.hom := SmoothOfRelativeDimension.of_isIntegral X.hom
    have : SmoothOfRelativeDimension d Bl[X,I].hom :=
      AlgebraicGeometry.smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.hom d I
    have : IsProjective Bl[X,I].hom :=
      (HodgeAtoms.blowup_projectivity (X := X) I).2
    have hfinrank : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
    have hpow : ∀ n : ℕ, ∃ cₙ :
        ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (n + 1)) :
          Type),
        D ^ (n + 1) = DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * (n + 1)) cₙ := by
      intro n
      induction n with
      | zero =>
        exact ⟨dClass, pow_one D⟩
      | succ n ih =>
        obtain ⟨cₙ, hcₙ⟩ := ih
        refine ⟨(TopCat.of F).singularCup ℂ (MonoidalCategory.leftUnitor _).inv
          (MonoidalCategory.leftUnitor _).hom (2 * (n + 1)) 2 (2 * (n + 1 + 1))
          (by omega) cₙ dClass, ?_⟩
        rw [pow_succ, hcₙ]
        dsimp only [D]
        rw [hmul]
        exact hof_cup rfl (by omega) cₙ dClass
    obtain ⟨cN, hcN⟩ := hpow d
    have hzero : CategoryTheory.Limits.IsZero
        ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (d + 1))) :=
      TauCeti.isZero_singularCohomology_of_compactSpace (k := ℂ) (M := F) (E := Fin d → ℂ)
        (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) hfinrank (by omega)
    have : Subsingleton
        ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (d + 1))) :=
      ModuleCat.subsingleton_of_isZero hzero
    refine ⟨d + 1, ?_⟩
    rw [hcN, Subsingleton.elim cN 0, map_zero]
  exact ⟨hD_center, hD_nil⟩

end HodgeAtoms

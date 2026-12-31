module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_cartier_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_isolate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_diagonal_lift
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Chow.UniversalPrincipalDivisor.ZeroIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The local diagonal section on a geometric fibre at a marking collision. -/
theorem expansionSheaf_markedDiagonal {S Y : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n)
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S) [δ.ker.sheaf.IsFinitePresentation]
    {K : Type u} [Field K] (z : Spec (.of K) ⟶ S) (i : Fin n)
    (g : Y ⟶ Spec (.of K)) (u : Y ⟶ P.total) (hb : u ≫ P.toBase = g ≫ z)
    (d : Spec (.of K) ⟶ Y) (hd : d.ker.IsEffectiveCartier)
    (h₁ : IsPullback d z u δ) (h₂ : IsPullback d z u (P.marking i)) :
    let J := ∏ j, (P.marking j).ker
    let E := expansionSheaf P.total δ.ker J
    let p := projectiveBundle.projection P.total E
    let q := cokernel.π (expansionSheafMap P.total δ.ker J) ≫
      eqToHom (expansionSheaf_def P.total δ.ker J).symm
    let w := projectiveBundle.universalQuotient P.total E
    ∃ (V : Y.Opens) (l : (V : Scheme) ⟶ projectiveBundle P.total E),
      d (IsLocalRing.closedPoint K) ∈ V ∧ l ≫ p = V.ι ≫ u ∧
      ∀ {Z : Scheme.{u}} (t : Z ⟶ projectiveBundle P.total E),
        ((Scheme.Modules.pullback t).map ((Scheme.Modules.pullback p).map (biprod.inl ≫ q) ≫ w) = 0 ∨
          (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback p).map (biprod.inr ≫ q) ≫ w) = 0) →
        Disjoint (Set.range t) (Set.range l) := by
  let J := ∏ j, (P.marking j).ker
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  let k : (Spec (.of K) : Scheme) := IsLocalRing.closedPoint K
  have hmark : u (d k) ∈ Set.range (P.marking i) :=
    ⟨z k, congrArg (fun f : Spec (.of K) ⟶ P.total => f k) h₂.w.symm⟩
  obtain ⟨W, hw, he⟩ := exists_open_prod_marking_eq P i hmark
  let V := u ⁻¹ᵁ W
  let D := δ ⁻¹ᵁ P.toBase.smoothLocus
  let b := pullback.fst P.toBase D.ι
  have hD : z k ∈ D := by
    change δ (z k) ∈ P.toBase.smoothLocus
    have eq : δ (z k) = u (d k) :=
      congrArg (fun f : Spec (.of K) ⟶ P.total => f k) h₁.w.symm
    rw [eq]
    exact P.range_marking_subset_smoothLocus i hmark
  have hr : Set.range (V.ι ≫ u) ⊆ Set.range b := by
    dsimp only [b]
    rw [Scheme.Pullback.range_fst, D.range_ι]
    rintro _ ⟨x, rfl⟩
    have hu : P.toBase (u (V.ι x)) = z (g (V.ι x)) :=
      congrArg (fun f : Y ⟶ S => f (V.ι x)) hb
    change P.toBase (u (V.ι x)) ∈ D
    rw [hu, Subsingleton.elim (g (V.ι x)) k]
    exact hD
  let a := IsOpenImmersion.lift b (V.ι ≫ u) hr
  have ha : a ≫ b = V.ι ≫ u := IsOpenImmersion.lift_fac _ _ _
  have hi : δ.ker.comap (a ≫ b) = d.ker.comap V.ι := by
    rw [ha, Scheme.IdealSheafData.comap_comp, Stacks.AlgebraicGeometry.ker_eq_comap_ker_of_isPullback h₁]
  have hj : J.comap (a ≫ b) = d.ker.comap V.ι := by
    have hv : V.ι ≫ u = (u ∣_ W) ≫ W.ι := (isPullback_morphismRestrict u W).w.symm
    rw [ha, Stacks.AlgebraicGeometry.ker_eq_comap_ker_of_isPullback h₂,
      ← Scheme.IdealSheafData.comap_comp, hv, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun M : (W : Scheme).IdealSheafData => M.comap (u ∣_ W)) he
  have hc : J.IsEffectiveCartier := P.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  obtain ⟨l, hl, h⟩ := expansionSheaf_diagonalLift a b δ.ker J
    (section_cartier_near_smooth P.toBase δ hδ) (hc.comap b) _ (hd.comap V.ι) hi hj
  exact ⟨V, l, hw, hl.trans ha, h⟩

end HodgeAtoms.Stack

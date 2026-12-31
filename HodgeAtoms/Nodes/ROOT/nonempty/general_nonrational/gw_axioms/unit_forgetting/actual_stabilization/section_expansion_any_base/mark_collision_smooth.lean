module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_local_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_section_interior
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_interior
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_base_change

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- On a geometric fibre the two distinguished lifts at a collision miss the
attachment of the projective line and hence are smooth. -/
theorem expansionSheaf_markedSmooth {S X Y Z : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n)
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S) [δ.ker.sheaf.IsFinitePresentation]
    {K : Type u} [Field K] [IsAlgClosed K] (z : Spec (.of K) ⟶ S) (i : Fin n)
    (g : Y ⟶ Spec (.of K)) (u : Y ⟶ P.total) (hb : u ≫ P.toBase = g ≫ z)
    (d : Spec (.of K) ⟶ Y) [IsClosedImmersion d] (hd : d.ker.IsEffectiveCartier)
    (hg : d ≫ g = 𝟙 _) (h₁ : IsPullback d z u δ) (h₂ : IsPullback d z u (P.marking i))
    [IsReduced X] (r : X ⟶ Y) [IsSeparated r] [LocallyOfFinitePresentation (r ≫ g)]
    (hp : IsClosed ({d (IsLocalRing.closedPoint K)} : Set Y))
    (hi : IsIso (pullback.snd r
      (Scheme.Opens.ι (⟨{d (IsLocalRing.closedPoint K)}ᶜ, hp.isOpen_compl⟩ : Y.Opens)))) :
    let J := ∏ j, (P.marking j).ker
    let E := expansionSheaf P.total δ.ker J
    let p := projectiveBundle.projection P.total E
    let q := cokernel.π (expansionSheafMap P.total δ.ker J) ≫
      eqToHom (expansionSheaf_def P.total δ.ker J).symm
    let w := projectiveBundle.universalQuotient P.total E
    ∀ (v : X ⟶ projectiveBundle P.total E), IsPullback v r p u →
      ∀ (t : Z ⟶ projectiveBundle P.total E),
        ((Scheme.Modules.pullback t).map ((Scheme.Modules.pullback p).map (biprod.inl ≫ q) ≫ w) = 0 ∨
          (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback p).map (biprod.inr ≫ q) ≫ w) = 0) →
        ∀ x : X, r x = d (IsLocalRing.closedPoint K) → v x ∈ Set.range t →
          x ∈ (r ≫ g).smoothLocus := by
  intro J E p q w v sq t ht x hx hxt
  obtain ⟨V, l, hV, hl, hdis⟩ := expansionSheaf_markedDiagonal P hδ z i g u hb d hd h₁ h₂
  let σ := sq.lift l V.ι hl
  have hσ : σ ≫ r = V.ι := sq.lift_snd _ _ _
  have hn : x ∉ Set.range σ := by
    rintro ⟨y, rfl⟩
    apply Set.disjoint_left.mp (hdis t ht) hxt
    refine ⟨y, ?_⟩
    exact congrArg (fun f : (V : Scheme) ⟶ projectiveBundle P.total E => f y)
      (show σ ≫ v = l from sq.lift_fst _ _ _).symm
  have hmem := mem_interior_fibre_of_section r _ hp hi V.ι (by rw [V.range_ι]; exact hV)
    σ hσ x hx hn
  have hEq : δ (z (IsLocalRing.closedPoint K)) = P.marking i (z (IsLocalRing.closedPoint K)) := by
    exact congrArg (fun f : Spec (.of K) ⟶ P.total => f (IsLocalRing.closedPoint K))
      (h₁.w.symm.trans h₂.w)
  obtain ⟨j, hj⟩ := expansionSheaf_collisionBaseChange P hδ z i hEq r u d h₁.w v sq
  have : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hj.flip inferInstance
  have : Smooth (j ≫ r ≫ g) := by
    rw [← Category.assoc, hj.w, Category.assoc, hg, Category.comp_id]
    infer_instance
  apply smoothLocus_of_interior_closedImmersion (r ≫ g) j
  have hr : Set.range d = {d (IsLocalRing.closedPoint K)} :=
    Set.range_eq_singleton fun y => congrArg d (Subsingleton.elim y _)
  rw [Scheme.Pullback.range_fst_of_isPullback hj, hr]
  exact hmem

end HodgeAtoms.Stack

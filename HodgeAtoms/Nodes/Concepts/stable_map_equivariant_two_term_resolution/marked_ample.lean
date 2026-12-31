module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.smooth_disjoint_section_tuple_locus_public.markedOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.TowerProjective
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.FibrePowerProjective
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpRationalSingularity
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.AmpleRestrict

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.AlgebraicGeometry Stacks.Chow
namespace HodgeAtoms
universe u

/-- The structure map of the scheme of ordered tuples of sections of a projective morphism is projective, including the empty tuple. -/
theorem projectiveSectionTupleScheme {S Z : Scheme.{u}} (π : Z ⟶ S) (hπ : IsProjectiveMorphism π)
    (n : ℕ) : IsProjectiveMorphism (WidePullback.base fun _ : Fin n => π) := by
  cases n with
  | zero =>
    let e : S ≅ TauCeti.AlgebraicGeometry.sectionTupleScheme π (Fin 0) :=
      { hom := WidePullback.lift (𝟙 S) (fun i => i.elim0) (fun i => i.elim0)
        inv := WidePullback.base _
        hom_inv_id := WidePullback.lift_base _ _ _ _
        inv_hom_id := by
          apply WidePullback.hom_ext
          · intro i
            exact i.elim0
          · simp }
    exact IsProjectiveMorphism.of_iso e (Iso.refl S) (by simp [e]) (isProjectiveMorphism_id S)
  | succ m =>
    let f := fun _ : Fin (m+1) => π
    let e : (overProd f).left ≅ TauCeti.AlgebraicGeometry.sectionTupleScheme π (Fin (m+1)) :=
      { hom := WidePullback.lift (overProd f).hom (overProdπ f) (overProdπ_comp f)
        inv := overProdLift f (WidePullback.base f) (WidePullback.π f) (WidePullback.π_arrow f)
        hom_inv_id := by
          apply overProd_hom_ext f
          · simp [f]
          · intro i
            simp [f]
        inv_hom_id := by
          apply WidePullback.hom_ext
          · intro i
            simp [f]
          · simp [f] }
    exact IsProjectiveMorphism.of_iso e (Iso.refl S) (by simp [e])
      (isProjectiveMorphism_overProd_hom m f (fun _ => hπ))

/-- Over a base with an ample invertible module, a quasi-compact open locus of disjoint smooth ordered sections of a locally finitely presented projective family carries an ample invertible module. -/
theorem ampleMarkedIncidence {S Z : Scheme.{u}} (π : Z ⟶ S) [LocallyOfFinitePresentation π]
    (hπ : IsProjectiveMorphism π) (n : ℕ) (D : HilbertGraph.MarkedIncidence π n)
    [CompactSpace D.locus] (L : S.Modules) [Stacks.Ample.IsInvertibleModule S L]
    (hL : Stacks.Ample.IsAmple S L) :
    ∃ (M : D.locus.toScheme.Modules) (hM : Stacks.Ample.IsInvertibleModule D.locus.toScheme M),
      letI := hM; Stacks.Ample.IsAmple D.locus.toScheme M := by
  obtain ⟨M, hM, h⟩ := exists_isAmple_of_isProjectiveMorphism _ L hL
    (projectiveSectionTupleScheme π hπ n)
  let hN := Stacks.AmpleRestrict.isInvertible_pullback D.locus.ι M
  refine ⟨_, hN, (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mpr ?_⟩
  exact Stacks.AmpleRestrict.isAmple_pullback_ι D.locus M
    ((Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mp h)

end HodgeAtoms

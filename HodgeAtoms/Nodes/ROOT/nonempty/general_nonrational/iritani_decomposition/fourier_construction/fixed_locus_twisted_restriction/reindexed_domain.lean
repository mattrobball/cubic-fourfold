module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_domain
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

open TauCeti.AlgebraicGeometry.Spaces

/-- A natural isomorphism taking marking `j` to marking `σ j` lifts to the classifying stacks
after reindexing. The output records the induced map on spaces in the original numbering. -/
theorem bigJFixed_reindexed_domain {X : SchPseudofunctor.{0}} {n : ℕ} (a b : X ⟶ markedCurveStack.{0} n)
    (σ : Equiv.Perm (Fin n))
    (θ : ∀ z : CoGrothendieck X, (familyOf ((CoGrothendieck.map a).obj z).fiber).space.left.obj ≅
      (familyOf ((CoGrothendieck.map b).obj z).fiber).space.left.obj)
    (hb : ∀ z, (θ z).hom ≫ (familyOf ((CoGrothendieck.map b).obj z).fiber).space.hom.hom =
      (familyOf ((CoGrothendieck.map a).obj z).fiber).space.hom.hom)
    (hm : ∀ z j, ((familyOf ((CoGrothendieck.map a).obj z).fiber).marking j).hom ≫ (θ z).hom =
      ((familyOf ((CoGrothendieck.map b).obj z).fiber).marking (σ j)).hom)
    (hn : ∀ {z w : CoGrothendieck X} (f : z ⟶ w),
      markedCurveTotalMap ((CoGrothendieck.map a).map f) ≫ (θ w).hom =
        (θ z).hom ≫ markedCurveTotalMap ((CoGrothendieck.map b).map f)) :
    ∃ e : a ≅ b ≫ markedCurveStackReindex.{0} n σ, ∀ (T : Scheme.{0}) (x : X.obj ⟨op T⟩),
      (familyHom (T := T) ((e.hom.as.app ⟨op T⟩).toNatTrans.app x)).left.hom ≫
        eqToHom (congrArg (fun O => O.left.obj) (familyOf_markedCurveStackReindex_space σ
          ((b.app ⟨op T⟩).toFunctor.obj x))) = (θ ⟨T,x⟩).hom := by
  let R := markedCurveStackReindex.{0} n σ
  let y := fun z => ((CoGrothendieck.map b).obj z).fiber
  let h := fun z => familyOf_markedCurveStackReindex_space σ (T := z.base) (y z)
  let d := fun z => congrArg (fun O => O.left.obj) (h z)
  let ψ := fun z => θ z ≪≫ eqToIso (d z).symm
  suffices goal : ∃ e : a ≅ b ≫ R, ∀ (T : Scheme.{0}) (x : X.obj ⟨op T⟩),
      (familyHom (T := T) ((e.hom.as.app ⟨op T⟩).toNatTrans.app x)).left.hom =
        (ψ ⟨T,x⟩).hom by
    obtain ⟨e, he⟩ := goal
    refine ⟨e, fun T x => ?_⟩
    exact (comp_eqToHom_iff _ _ _).mpr (he T x)
  refine bigJFixed_nocut_domain a (b ≫ R) ψ ?_ ?_ ?_
  · intro z
    have over {T : Scheme.{0}} {P Q : Over (AlgSpace.ofScheme.obj T)} (e : P = Q) :
        eqToHom (congrArg (fun O => O.left.obj) e.symm) ≫ P.hom.hom = Q.hom.hom := by
      subst Q
      exact Category.id_comp _
    exact (Category.assoc _ _ _).trans
      ((congrArg ((θ z).hom ≫ ·) (over (h z))).trans (hb z))
  · intro z j
    have sec {A P Q : AlgSpace.{0}} (e : P = Q) (f : A ⟶ P) (g : A ⟶ Q) (hf : HEq f g) :
        g.hom ≫ eqToHom (congrArg (fun O => O.obj) e.symm) = f.hom := by
      subst Q
      cases eq_of_heq hf
      exact Category.comp_id _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom (d z).symm) (hm z j)).trans
        (sec (congrArg (fun O => O.left) (h z)) _ _
          (familyOf_markedCurveStackReindex_marking σ (y z) j)))
  · intro z w f
    have e : markedCurveTotalMap ((CoGrothendieck.map (b ≫ R)).map f) =
        eqToHom (d z) ≫ markedCurveTotalMap ((CoGrothendieck.map b).map f) ≫
          eqToHom (d w).symm := by
      apply (conj_eqToHom_iff_heq _ _ (d z) (d w)).mpr
      refine HEq.trans (heq_of_eq (congrArg (fun k => markedCurveTotalMap k)
        (coGrothendieck_map_comp_map b R f))) ?_
      refine (heq_of_eq (markedCurveTotalMap_def _)).trans ?_
      refine HEq.trans ?_ (heq_of_eq (markedCurveTotalMap_def _).symm)
      exact markedCurveStackReindex_fiberHom_fst σ (y z) (y w) ((CoGrothendieck.map b).map f)
    have move {A B X Y U V : SchemePresheaf.{0}} (p : U = X) (q : V = Y)
        {s : A ≅ X} {t : B ≅ Y} {r : A ⟶ B} {k : X ⟶ Y} (c : r ≫ t.hom = s.hom ≫ k) :
        r ≫ (t ≪≫ eqToIso q.symm).hom =
        (s ≪≫ eqToIso p.symm).hom ≫ eqToHom p ≫ k ≫ eqToHom q.symm := by
      subst U V
      simpa using c
    rw [e]
    exact move (d z) (d w) (hn f)

end HodgeAtoms.Stack

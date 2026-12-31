module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex

/-!
# Self-maps and point-level projections of a reindexed stage
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- A self-map of the evaluation target of a reindexed stage that identifies the marked
projections and preserves one evaluation map is such a self-map for the original stage. -/
theorem FiniteBorelDescendantStage.exists_self_map_of_reindex {C C' : Type*} {n a b : ℕ}
    {Y B : TopCat.{0}} (D : FiniteBorelDescendantStage C n a b Y B) (f : C' → C) (c' : C')
    (i : Fin n)
    (h : ∃ c : (D.reindex f).P ⟶ (D.reindex f).P,
      complexAnalytification.map c ≫ (D.reindex f).p = (D.reindex f).p ∧
      (∀ j, complexAnalytification.map c ≫ (D.reindex f).pr j = (D.reindex f).pr i) ∧
      ∀ (U : Scheme.{0}) (x : ((D.reindex f).M c').X.toSchPseudofunctor.obj ⟨op U⟩),
        ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
          ((((D.reindex f).ev c').left.app ⟨op U⟩).toFunctor.obj x) =
            (((D.reindex f).ev c').left.app ⟨op U⟩).toFunctor.obj x) :
    ∃ c : D.P ⟶ D.P,
      complexAnalytification.map c ≫ D.p = D.p ∧
      (∀ j, complexAnalytification.map c ≫ D.pr j = D.pr i) ∧
      ∀ (U : Scheme.{0}) (x : (D.M (f c')).X.toSchPseudofunctor.obj ⟨op U⟩),
        ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
          (((D.ev (f c')).left.app ⟨op U⟩).toFunctor.obj x) =
            ((D.ev (f c')).left.app ⟨op U⟩).toFunctor.obj x :=
  h

/-- Pointwise agreement of two insertion projections after postcomposition with `φ : Y ⟶ W`
transfers directly from a reindexed stage `D.reindex f` back to `D`. -/
theorem FiniteBorelDescendantStage.reindex_point_pr_eq
    {C C' : Type*} {n a b : ℕ} {Y B W : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (f : C' → C) (c : C')
    (φ : Y ⟶ W) (i j : Fin n)
    (m : (D.M (f c)).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of ℂ))⟩)
    (hm : (D.M (f c)).str m = 𝟙 (Spec (CommRingCat.of ℂ)))
    (h : ∀ (m' : ((D.reindex f).M c).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of ℂ))⟩)
        (hm' : ((D.reindex f).M c).str m' = 𝟙 (Spec (CommRingCat.of ℂ))),
        let z : Spec (CommRingCat.of ℂ) ⟶ (D.reindex f).P.left :=
          ((((D.reindex f).ev c).left.app ⟨op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj m').down.as
        let x : ComplexPoint (D.reindex f).P :=
          Over.homMk z (by
            change z ≫ (D.reindex f).P.hom = 𝟙 _
            have hstr := StackOver.Hom.str_app ((D.reindex f).ev c) (Spec (CommRingCat.of ℂ)) m'
            exact hstr.trans hm')
        φ ((D.reindex f).pr i x) = φ ((D.reindex f).pr j x)) :
    let z : Spec (CommRingCat.of ℂ) ⟶ D.P.left :=
      (((D.ev (f c)).left.app ⟨op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj m).down.as
    let x : ComplexPoint D.P :=
      Over.homMk z (by
        change z ≫ D.P.hom = 𝟙 _
        have hstr := StackOver.Hom.str_app (D.ev (f c)) (Spec (CommRingCat.of ℂ)) m
        exact hstr.trans hm)
    φ (D.pr i x) = φ (D.pr j x) :=
  h m hm


/-- Containment of a marked evaluation image is unchanged by reindexing its class. -/
theorem FiniteBorelDescendantStage.reindex_point_pr_mem
    {C C' : Type*} {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage C n a b Y B) (f : C' → C) (c : C')
    (i : Fin n) (L : Set Y)
    (h : ∀ (x : ComplexPoint (D.reindex f).P)
        (m : ((D.reindex f).M c).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of ℂ))⟩),
        ((D.reindex f).M c).str m = 𝟙 (Spec (CommRingCat.of ℂ)) →
        ((((D.reindex f).ev c).left.app ⟨op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj m).down.as =
          x.left → (D.reindex f).pr i x ∈ L) :
    ∀ (x : ComplexPoint D.P)
      (m : (D.M (f c)).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of ℂ))⟩),
      (D.M (f c)).str m = 𝟙 (Spec (CommRingCat.of ℂ)) →
      (((D.ev (f c)).left.app ⟨op (Spec (CommRingCat.of ℂ))⟩).toFunctor.obj m).down.as =
        x.left → D.pr i x ∈ L :=
  h

end HodgeAtoms

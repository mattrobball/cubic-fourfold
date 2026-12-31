module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fibre_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_drop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.core_side
import Mathlib.Logic.Equiv.Fin.Basic
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- Transfer the prescribed side of a geometric separation to the first
branch of a chart gluing with the output in its last retained slot. -/
theorem bigJFixed_fibre_side {Y : Scheme.{0}} {f : Y ⟶ S}
    {B D : Over S} {m₀ l k : ℕ}
    (F : MarkedMapObject f B.hom (m₀+1)) (a : D ⟶ B) [LocallyOfFiniteType a.left]
    (r : Over.mk (𝟙 S) ⟶ B)
    (P : MarkedMapObject f D.hom (l+1+1)) (Q : MarkedMapObject f D.hom (k+1))
    {e : OneNodeMarks (Fin.last (l+1)) (Fin.last k) ≃ Fin (m₀+1)}
    (out : e (.inl (finSuccAboveEquiv (Fin.last _) (Fin.last l))) = Fin.last m₀) :
    let fam := fun {j} (M : MarkedMapObject f D.hom j) =>
      (⟨D,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f j))
    let ξ := (markedMapPull f _ r).obj F
    let C := ξ.of.obj.curve
    let π := F.of.obj.curve.toBase
    ∀ (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam P) (fam Q)
        (fam ((markedMapPull f _ a).obj F))),
      d.baseLeft = Iso.refl D → d.baseRight = Iso.refl D →
    ∀ (σ : S ⟶ C.total), σ ≫ C.toBase = 𝟙 _ →
      (σ ≫ pullback.fst π r.left) (IsLocalRing.closedPoint ℂ) ∈
        pullback.fst π a.left '' (Set.range d.left ∩ Set.range d.right) →
    ∀ (core : Set C.total), Set.range σ ⊆ core →
    ∀ (U : Fin 2 → C.total.Opens), (∀ w, (U w : Set C.total).Nonempty) →
      Disjoint (U 0 : Set C.total) (U 1) →
      (U 0 : Set C.total) ∪ U 1 = (Set.range σ)ᶜ →
      Set.range (C.marking (Fin.last m₀)) ⊆ U 0 → core ⊆ (U 0 : Set C.total) ∪ Set.range σ →
    let W := Over.mk (𝟙 S)
    let geo := fun {k} (M : MarkedMapObject f (𝟙 S) k) =>
      (⟨W,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor f k))
    ∃ s : W ⟶ D, s ≫ a = r ∧
    let X := (markedMapPull f _ s).obj P
    let Z := (markedMapPull f _ s).obj Q
    ∃ c : OneNodeGlued (Fin.last _) (Fin.last _) e (geo X) (geo Z) (geo ξ),
      c.baseLeft = Iso.refl W ∧ c.baseRight = Iso.refl W ∧
      Set.range (X.of.obj.curve.marking (Fin.last _) ≫ c.left) ⊆ core ∧
      core ⊆ Set.range c.left ∧
      Nat.card (irreducibleComponents X.of.obj.curve.total) <
        Nat.card (irreducibleComponents C.total) := by
  intro fam ξ C π d bl br σ sec meet core node U ne hd hc last sub W geo
  obtain ⟨s,c,sv,cl,cr,sl,sr⟩ :=
    bigJFixed_fibre_glued P Q F a r d bl br σ sec meet
  refine ⟨s,sv,?_⟩
  as_aux_lemma =>
    let X := (markedMapPull f _ s).obj P
    let Z := (markedMapPull f _ s).obj Q
    let i := X.of.obj.curve.marking (Fin.last _)
    let j := Z.of.obj.curve.marking (Fin.last _)
    have po : IsPushout i j c.left c.right := by
      have h := c.isPushout
      rw [cl,cr] at h
      change IsPushout (𝟙 _ ≫ i) (𝟙 _ ≫ j) _ _ at h
      rwa [Category.id_comp,Category.id_comp] at h
    have hl : c.left ≫ C.toBase = X.of.obj.curve.toBase := by
      have h := c.left_base
      rw [cl] at h
      exact h.trans (Category.comp_id _)
    have old := c.left_mark (finSuccAboveEquiv (Fin.last _) (Fin.last l))
    rw [cl,out] at old
    have inL : Set.range (C.marking (Fin.last m₀)) ⊆ Set.range c.left := by
      rintro _ ⟨y,rfl⟩
      refine ⟨_,congrArg (fun h : S ⟶ C.total => h y) (old.trans (Category.id_comp _))⟩
    let x := C.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ)
    have hx : x ∈ Set.range (C.marking (Fin.last m₀)) := ⟨_,rfl⟩
    have side := (bigJFixed_core_side X.of.obj.curve Z.of.obj.curve C _ _ _ _ po hl U ne hd
      (by rw [sl]; exact hc) x (last hx) (inL hx)).1
    rw [sl] at side
    refine ⟨c,cl,cr,by rw [sl]; exact node,by rw [side]; exact sub,?_⟩
    exact (bigJFixed_glued_drop X.of.obj.curve Z.of.obj.curve C _ _ _ _ po hl).1
end HodgeAtoms

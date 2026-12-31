module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- The frames of the charts upstairs which come from frames downstairs along a chart square. -/
def SquareFrame (e : g ≫ p ≅ p' ≫ i) {N : StackFiniteLocallyFreeModule X}
    (Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop)
    (c' : RelativeConeEmbeddingChart p') (n : ℕ) (w' : letI := c'.isClosedImmersion; Fin n → Γ(c'.i.conormal.obj, ⊤))
    (s' : Fin n → (stackFiniteLocallyFree_pullback g N).carrier.val.obj (op c'.point)) : Prop :=
  ∃ (W : RelativeConeEmbeddingChart p) (sq : RelativeChartSquare (g := g) (i := i) e W c')
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤)) (s : Fin n → N.carrier.val.obj (op W.point)),
    Good W n w s ∧ w' = (fun k => sq.conormalSection (w k)) ∧ s' = (fun k => N.carrier.val.map sq.pointMap.op (s k))

/-- The frames which come from downstairs. -/
theorem squareFrame_iff {N : StackFiniteLocallyFreeModule X}
    {Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop}
    {c' : RelativeConeEmbeddingChart p'} {n : ℕ} {w' : letI := c'.isClosedImmersion; Fin n → Γ(c'.i.conormal.obj, ⊤)}
    {s' : Fin n → (stackFiniteLocallyFree_pullback g N).carrier.val.obj (op c'.point)} :
    SquareFrame e Good c' n w' s' ↔
      ∃ (W : RelativeConeEmbeddingChart p) (sq : RelativeChartSquare (g := g) (i := i) e W c')
        (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤)) (s : Fin n → N.carrier.val.obj (op W.point)),
        Good W n w s ∧ w' = (fun k => sq.conormalSection (w k)) ∧ s' = (fun k => N.carrier.val.map sq.pointMap.op (s k)) :=
  Iff.rfl

/-- The equation of the cone holds locally at a point upstairs exactly when it does at its image. -/
theorem conePointSieve_square_iff
    (charts : ∀ (W : RelativeConeEmbeddingChart p) (x : X'.toSchPseudofunctor.CoGrothendieck)
      (φ : (Pseudofunctor.CoGrothendieck.map g).obj x ⟶ W.point),
      ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
        ∃ (W' : RelativeConeEmbeddingChart p') (sq : RelativeChartSquare (g := g) (i := i) e W W')
          (φ' : restrictPoint x f ⟶ W'.point), (Pseudofunctor.CoGrothendieck.map g).map φ' ≫ sq.pointMap =
            (Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap x f) ≫ φ)
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop)
    (x : X'.toSchPseudofunctor.CoGrothendieck) (m : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x))) :
    conePointSieve (N := stackFiniteLocallyFree_pullback g N) (stackFiniteLocallyFree_pullbackMap g δ)
        (SquareFrame e Good) x m ∈ Scheme.fppfTopology x.base ↔
      conePointSieve δ Good ((Pseudofunctor.CoGrothendieck.map g).obj x) m ∈ Scheme.fppfTopology x.base := by
  constructor
  · intro hR
    refine GrothendieckTopology.superset_covering _ ?_ hR
    intro T f hf
    obtain ⟨c', n, w', s', ⟨W, sq, w, s, hG, rfl, rfl⟩, φ, h⟩ := (conePointSieve_apply f).mp hf
    exact conePointSieve_of_hom ((Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap x f)) hG
      ((conePointEquationAt_square sq w δ s φ _).mp h)
  · intro hR
    refine GrothendieckTopology.transitive _ hR _ ?_
    intro T f hf
    obtain ⟨W, n, w, s, hG, φ, h⟩ := (conePointSieve_apply (δ := δ) (Good := Good)
      (x := (Pseudofunctor.CoGrothendieck.map g).obj x) (m := m) f).mp hf
    obtain ⟨θ, hθ⟩ := exists_restrictPoint_lift (x := (Pseudofunctor.CoGrothendieck.map g).obj x)
      ((Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap x f)) f (𝟙 T) (Category.id_comp f)
    obtain ⟨R, hR', hsq⟩ := charts W (restrictPoint x f) (θ ≫ φ)
    refine GrothendieckTopology.superset_covering _ ?_ hR'
    intro T' f' hf'
    obtain ⟨W', sq, φ', hφ⟩ := hsq f' hf'
    refine conePointSieve_of_hom (restrictPointMap (restrictPoint x f) f' ≫ restrictPointMap x f)
      (c := W') (φ := φ') ⟨W, sq, w, s, hG, rfl, rfl⟩ ?_
    refine (conePointEquationAt_square sq w δ s φ' _).mpr ?_
    have h2 := h.restrict ((Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap (restrictPoint x f) f') ≫ θ)
    rw [← PresheafOfModules.map_comp_apply, ← op_comp, Category.assoc, Category.assoc, hθ, ← hφ, ← Functor.map_comp] at h2
    exact h2

/-- Frames upstairs exist locally if frames downstairs do. -/
theorem exists_squareFrame
    (charts : ∀ (W : RelativeConeEmbeddingChart p) (x : X'.toSchPseudofunctor.CoGrothendieck)
      (φ : (Pseudofunctor.CoGrothendieck.map g).obj x ⟶ W.point),
      ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
        ∃ (W' : RelativeConeEmbeddingChart p') (sq : RelativeChartSquare (g := g) (i := i) e W W')
          (φ' : restrictPoint x f ⟶ W'.point), (Pseudofunctor.CoGrothendieck.map g).map φ' ≫ sq.pointMap =
            (Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap x f) ≫ φ) {N : StackFiniteLocallyFreeModule X}
    (Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop)
    (hGood : ∀ x : X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (x : X'.toSchPseudofunctor.CoGrothendieck) :
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ∃ c n w s, SquareFrame e Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point) := by
  let S : Sieve x.base :=
    { arrows := fun T f => ∃ c n w s, SquareFrame e Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point)
      downward_closed := by
        rintro T T' f ⟨c, n, w, s, hG, ⟨φ⟩⟩ h'
        obtain ⟨σ, -⟩ := exists_restrictPoint_lift (restrictPointMap x (h' ≫ f)) f h' rfl
        exact ⟨c, n, w, s, hG, ⟨σ ≫ φ⟩⟩ }
  refine ⟨S, ?_, fun T f hf => hf⟩
  obtain ⟨R, hR, hR1⟩ := hGood ((Pseudofunctor.CoGrothendieck.map g).obj x)
  refine GrothendieckTopology.transitive _ hR _ ?_
  intro T f hf
  obtain ⟨W, n, w, s, hG, ⟨φ⟩⟩ := hR1 f hf
  obtain ⟨θ, hθ⟩ := exists_restrictPoint_lift (x := (Pseudofunctor.CoGrothendieck.map g).obj x)
    ((Pseudofunctor.CoGrothendieck.map g).map (restrictPointMap x f)) f (𝟙 T) (Category.id_comp f)
  obtain ⟨R', hR', hsq⟩ := charts W (restrictPoint x f) (θ ≫ φ)
  refine GrothendieckTopology.superset_covering _ ?_ hR'
  intro T' f' hf'
  obtain ⟨W', sq, φ', -⟩ := hsq f' hf'
  obtain ⟨σ, -⟩ := exists_restrictPoint_section (restrictPointMap (restrictPoint x f) f' ≫ restrictPointMap x f)
  exact ⟨W', n, _, _, ⟨W, sq, w, s, hG, rfl, rfl⟩, ⟨σ ≫ φ'⟩⟩

end HodgeAtoms.Stack

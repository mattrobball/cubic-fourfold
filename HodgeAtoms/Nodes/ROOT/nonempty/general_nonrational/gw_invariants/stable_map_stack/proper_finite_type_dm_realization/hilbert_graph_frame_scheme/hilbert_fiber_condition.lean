module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Functor
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
@[expose] public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

/-- Flat, locally finitely presented families of closed subschemes whose geometric fibers have the prescribed bihomogeneous Hilbert polynomial for the two indicated line bundles. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_fiber_condition"]
noncomputable def hilbertFiberCondition
    {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (poly : MvPolynomial (Fin 2) ℚ) (T : Over S)
    (I : (pullback T.hom w).IdealSheafData) : Prop :=
  Flat (I.subschemeι ≫ pullback.fst T.hom w) ∧
  LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst T.hom w) ∧
  ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ T.left),
    let σ : Spec (.of K) ⟶ S := s ≫ T.hom
    let WK := pullback w σ
    let z := I.subschemeι ≫ pullback.fst T.hom w
    let Z := pullback z s
    let e : Z ⟶ WK := pullback.lift
      (pullback.fst z s ≫ I.subschemeι ≫ pullback.snd T.hom w)
      (pullback.snd z s)
      (by
        rw [Category.assoc, Category.assoc, ← pullback.condition]
        change pullback.fst z s ≫ z ≫ T.hom = _
        rw [pullback.condition_assoc])
    ∃ (h : IsGrothendieckProjective (pullback.snd w σ)),
      @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ WK
        ⟨pullback.snd w σ⟩ h
        ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit Z.ringCatSheaf))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst w σ)).obj L₁)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst w σ)).obj L₂) poly

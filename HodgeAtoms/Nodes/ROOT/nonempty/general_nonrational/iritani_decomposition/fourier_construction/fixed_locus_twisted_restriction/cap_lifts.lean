module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along.api
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_dense

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_affine
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open HodgeAtoms.Stack

open CategoryTheory.Limits HodgeAtoms.Stack.MarkedCurveSections
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

/-- On a dense system of split affine tests, a natural family of inclusions
which are isomorphisms on infinitesimal lifts identifies the marked lines. -/
theorem bigJFixed_cap_lifts {X : StackInGroupoids.{0}} {n m : ℕ}
    (i : Fin n) (j : Fin m)
    (a : X.toSchPseudofunctor ⟶ markedCurveStack n)
    (b : X.toSchPseudofunctor ⟶ markedCurveStack m)
    {L₁ L₂ : StackFiniteLocallyFreeModule X}
    (h₁ : IsMarkedCotangentRepresentationAlong i a L₁)
    (h₂ : IsMarkedCotangentRepresentationAlong j b L₂) :
  let obj {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
      X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
  letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let F {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :=
    familyOf ((a.app ⟨op (Spec R)⟩).toFunctor.obj x)
  let G {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :=
    familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj x)
  ∀ I : ∀ R : CommRingCat.{0}, X.toSchPseudofunctor.obj ⟨op (Spec R)⟩ → Type 1,
  let p := fun i : Σ R, Σ x, I R x => obj i.2.1
  (inducedFunctor p).IsCoverDense
    ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology) →
  ∀ c : ∀ {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (_ : I R x),
      (F x).space.left.obj ⟶ (G x).space.left.obj,
    (∀ {R A : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
      (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (u : I A x) (v : I R y) (t : obj x ⟶ obj y),
      let r := (familyHom ((Pseudofunctor.CoGrothendieck.map a).map t).fiber).left.hom ≫
        pullback.fst (F y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
      let s := (familyHom ((Pseudofunctor.CoGrothendieck.map b).map t).fiber).left.hom ≫
        pullback.fst (G y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
      c x u ≫ s = r ≫ c y v) →

    (∀ {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (u : I R x)
      (N : ModuleCat.{0} R), ∃ e : markedCurveInfinitesimalLifts (F x) i N ≃
        markedCurveInfinitesimalLifts (G x) j N, ∀ v, (e v).val = (c x u).app _ v.val) →
    Nonempty (L₂.carrier ≅ L₁.carrier) := by
  intro obj F G I p hd c natural lift
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N := Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let e₁ := (markedLift_arrow_iff i a h₁).choose
  let e₂ := (markedLift_arrow_iff j b h₂).choose
  refine bigJFixed_cap_affine L₁ L₂ I hd
    (fun R x u N => ((e₁ R x N).trans (lift x u N).choose).trans (e₂ R x N).symm) ?_
  intro R A f x y u v t ht N P g hl hr ω ω' hw
  apply ((markedLift_arrow_iff j b h₂).choose_spec f x y t ht N P g hl hr _ _).mpr
  dsimp only [e₂, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, (lift x u P).choose_spec, (lift y v N).choose_spec]
  have eq := ((markedLift_arrow_iff i a h₁).choose_spec f x y t ht N P g hl hr ω ω').mp hw
  let W := Spec (CommRingCat.of (TrivSqZeroExt A P))
  exact (congrArg (fun k => k.app (op W) (e₁ A x P ω').val) (natural x y u v t)).trans
    ((congrArg ((c y v).app (op W)) eq).trans
      (congrArg (fun k => k (e₁ R y N ω).val) ((c y v).naturality (Spec.map (CommRingCat.ofHom g)).op)))

end HodgeAtoms

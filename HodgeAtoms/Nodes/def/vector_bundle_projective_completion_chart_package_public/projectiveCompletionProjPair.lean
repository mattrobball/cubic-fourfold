module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionTaut
import Mathlib.Topology.Sheaves.Abelian

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)


/-- The projective completion `q : P = P_X(E ⊕ 𝒪_X) ⟶ X`.
Its projections compute to the native stack and map used to index the tautological line and its
coordinate morphisms. -/
def projectiveCompletionProjPair : (P : StackOver S) × StackOver.Hom P X :=
  stackProjectiveBundle X hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE))


/-- The canonical morphism `a : L ⟶ 𝒪_P` given by composing `L ↪ q^*(E ⊕ 𝒪_X)` with `q^*(E ⊕ 𝒪_X) ⟶ 𝒪_P`. -/
def projectiveCompletionCoordA :
    (projectiveCompletionTaut X hX E hE).line.carrier ⟶
      (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left
        (stackFiniteLocallyFree_unit X.X)).carrier :=
  (projectiveCompletionTaut X hX E hE).inclusion ≫
    stackFiniteLocallyFree_pullbackMap (projectiveCompletionProjPair X hX E hE).2.left
      (stackFiniteLocallyFree_biprod_snd E (stackFiniteLocallyFree_unit X.X))

/-- The canonical morphism `b : L ⟶ q^* E` given by composing `L ↪ q^*(E ⊕ 𝒪_X)` with `q^*(E ⊕ 𝒪_X) ⟶ q^* E`. -/
@[no_expose] def projectiveCompletionCoordB :
    (projectiveCompletionTaut X hX E hE).line.carrier ⟶
      (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E).carrier :=
  (projectiveCompletionTaut X hX E hE).inclusion ≫
    stackFiniteLocallyFree_pullbackMap (projectiveCompletionProjPair X hX E hE).2.left
      (stackFiniteLocallyFree_biprod_fst E (stackFiniteLocallyFree_unit X.X))

/-- At a test-scheme point `y` of `P = P_X(E ⊕ 𝒪_X)`, the scheme-level coordinate morphism
`a_y : L_y ⟶ 𝒪_{y.base}` obtained by composing `tautologicalInclAtPoint` with `biprod.snd`. -/
def projectiveCompletionCoordAAtPoint
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck) :
    ((projectiveCompletionTaut X hX E hE).line.pullback y).obj ⟶
      ((InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base)).obj :=
  tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
      (stackFiniteLocallyFree_biprod_unit_rank E hE) y ≫
    (biprod.snd :
      (projectiveCompletionBundle X E).pullback
        (stackProjTestPoint X hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE)) y) ⟶
      (stackFiniteLocallyFree_unit X.X).pullback _).hom

/-- At a test-scheme point `y` of `P = P_X(E ⊕ 𝒪_X)`, the coordinate morphism
`b_y : L_y ⟶ q^*E_y` obtained by composing `tautologicalInclAtPoint` with `biprod.fst`. -/
@[no_expose] def projectiveCompletionCoordBAtPoint
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck) :
    ((projectiveCompletionTaut X hX E hE).line.pullback y).obj ⟶
      ((stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E).pullback y).obj :=
  tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
      (stackFiniteLocallyFree_biprod_unit_rank E hE) y ≫
    (biprod.fst :
      (projectiveCompletionBundle X E).pullback
        ((Pseudofunctor.CoGrothendieck.map (projectiveCompletionProjPair X hX E hE).2.left).obj y) ⟶
        E.pullback
          ((Pseudofunctor.CoGrothendieck.map (projectiveCompletionProjPair X hX E hE).2.left).obj y)).hom

/-- The coordinate morphism `b_y : L_y ⟶ q^*E_y` at a test-scheme point `y` of
`P = P_X(E ⊕ 𝒪_X)` is the composite of the tautological inclusion with the first projection. -/
theorem projectiveCompletionCoordBAtPoint_eq
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck) :
    projectiveCompletionCoordBAtPoint X hX E hE y =
      tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
          (stackFiniteLocallyFree_biprod_unit_rank E hE) y ≫
        (biprod.fst :
          (projectiveCompletionBundle X E).pullback
            ((Pseudofunctor.CoGrothendieck.map (projectiveCompletionProjPair X hX E hE).2.left).obj y) ⟶
            E.pullback
              ((Pseudofunctor.CoGrothendieck.map (projectiveCompletionProjPair X hX E hE).2.left).obj y)).hom := by
  unfold projectiveCompletionCoordBAtPoint
  rfl

/-- On `P_et`, the sheaf of modules `F = Hom_{𝒪_P}(L, q^* E)` constructed via the closed monoidal
structure `TauCeti.SheafOfModules.monoidalClosed`. -/
def projectiveCompletionHomSheaf :
    SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing
          (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor)) :=
  let P := (projectiveCompletionProjPair X hX E hE).1
  let q := (projectiveCompletionProjPair X hX E hE).2
  let hP : IsDeligneMumford P.X := stackProjectiveBundle_isDeligneMumford hX _ _
  let toComm := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
  let L_et := toComm.obj (stackFiniteLocallyFree_toEtale (projectiveCompletionTaut X hX E hE).line)
  let qE_et := toComm.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left E))
  (ihom L_et).obj qE_et

/-- On `P_et`, the global section `τ : 𝒪_P ⟶ Hom_{𝒪_P}(L, q^* E)` corresponding to `b : L ⟶ q^* E`. -/
@[no_expose] def projectiveCompletionSectionTau :
    𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing
          (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor))) ⟶
      projectiveCompletionHomSheaf X hX E hE :=
  let P := (projectiveCompletionProjPair X hX E hE).1
  let hP : IsDeligneMumford P.X := stackProjectiveBundle_isDeligneMumford hX _ _
  let toComm := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
  let b_et := toComm.map (stackFiniteLocallyFree_toEtaleMap (projectiveCompletionCoordB X hX E hE))
  MonoidalClosed.curry' b_et

/-- The tautological section is the curry of the étale second coordinate. -/
theorem projectiveCompletionSectionTau_eq_curry :
    projectiveCompletionSectionTau X hX E hE =
      MonoidalClosed.curry' ((SheafOfModules.restrictScalars
        (structureSheafComparison (projectiveCompletionProjPair X hX E hE).1.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap (projectiveCompletionCoordB X hX E hE))) := by
  rfl

/-- The test-scheme point of `P = P_X(E ⊕ 𝒪_X)` determined by a test point `x` of `X` and a
section `s` of `stackProjectiveBundleSections` at `x`. -/
def projectiveCompletionPointOfSection
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x)) :
    (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck :=
  ⟨x.base, ⟨x.fiber, ULift.up.{u + 1, u} (Discrete.mk s)⟩⟩

/-- Predicate on sections of `P_X(E ⊕ 𝒪_X)` over `x : T ⟶ X` cutting out the standard affine
chart `U ⊆ P`: the coordinate morphism `a : L ⟶ 𝒪_P` is an isomorphism at `(x, s)`. -/
def projectiveCompletionInAffineChart
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x)) : Prop :=
  IsIso (projectiveCompletionCoordAAtPoint X hX E hE
    (projectiveCompletionPointOfSection X hX E hE x s))









































end ProjectiveCompletionData

end HodgeAtoms.Stack

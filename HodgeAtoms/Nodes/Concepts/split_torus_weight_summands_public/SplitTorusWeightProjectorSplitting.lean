module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.dmSmallHasCoproducts
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor




set_option quotPrecheck false in
local notation "Dsm" X:max => DerivedCategory (DifferentialStackModules X)


/-- Quasi-coherent splittings of a given character-indexed family of endomorphisms of a complex
in the small étale derived category: the family consists of orthogonal idempotents, each is
split by a quasi-coherent summand, the zero and moving summands are quasi-coherent, and the
weight inclusions induce a direct sum isomorphism. -/
structure SplitTorusWeightProjectorSplitting {X : StackInGroupoids.{u}} (r : ℕ)
    (hY : IsDeligneMumford X) (K : Dsm X)
    (projector : TauCeti.SplitTorus.characterGroup (Fin r) → (K ⟶ K)) where
  /-- The coefficient projectors form orthogonal idempotents in the endomorphism
  ring of `K` (multiplication in `End K` is composition in function order). -/
  projectors_orthogonal :
    OrthogonalIdempotents fun χ => End.of (projector χ)
  /-- The weight-`χ` summand `K_χ` in `D_qc(Y)`, the image of the idempotent `projector χ`. -/
  summand : TauCeti.SplitTorus.characterGroup (Fin r) →
    Dsm X
  /-- The weight-`χ` summand as a retract of `K`: its inclusion `i` and retraction
  `r` satisfy `i ≫ r = 𝟙 (summand χ)`. -/
  split : ∀ χ, Retract (summand χ) K
  /-- Splitting identity `r_χ ≫ i_χ = e_χ` for the retract maps. -/
  split_r_i : ∀ χ, (split χ).r ≫ (split χ).i = projector χ
  /-- Each weight summand `K_χ` lies in `D_qc(Y)`. -/
  summand_qcoh : ∀ χ, IsDmSmallQcoh hY (summand χ)
  /-- The weight-zero summand `K_0`. -/
  fixedSummand : Dsm X
  /-- `K_0` is the `χ = 0` summand. -/
  fixedSummand_eq : fixedSummand = summand 1
  /-- The moving summand `K_mov = ⨁_{χ ≠ 1} K_χ`, a coproduct of the nontrivial weight
  summands. -/
  movingCoproduct : ColimitCocone (Discrete.functor
    (fun χ : ULift.{u + 1}
      {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} => summand χ.down.1))
  /-- The inclusion `K_mov ⟶ K`. -/
  movingIncl : movingCoproduct.cocone.pt ⟶ K
  /-- The moving inclusion is induced by the inclusions of the nontrivial weight summands. -/
  movingι_incl : ∀ χ : ULift.{u + 1}
      {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1},
    movingCoproduct.cocone.ι.app ⟨χ⟩ ≫ movingIncl = (split χ.down.1).i
  /-- `K_mov` lies in `D_qc(Y)`. -/
  movingSummand_qcoh : IsDmSmallQcoh hY movingCoproduct.cocone.pt
  /-- The inclusions of the `K_χ` induce a direct sum isomorphism `⨁_{χ ∈ Λ} K_χ ≅ K`. -/
  directSum_isIso :
    letI := dmSmallHasCoproducts X
    IsIso (Limits.Sigma.desc
      (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) => (split χ.down).i))









end HodgeAtoms

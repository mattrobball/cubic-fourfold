module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleGlobalSectionsFork

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Pulling back a Cartesian finite locally free module preserves constant rank. -/
theorem stackFiniteLocallyFree_pullback_rank {Z Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z Y) (M : StackFiniteLocallyFreeModule Y) (r : ℕ)
    (hM : ∀ (y : Y.toSchPseudofunctor.CoGrothendieck) (t : y.base), (M.pullback y).rank t = r)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((stackFiniteLocallyFree_pullback p M).pullback x).rank t = r :=
  hM ((Pseudofunctor.CoGrothendieck.map p).obj x) t

/-- Tensoring a rank-`r` Cartesian module with a rank-`1` Cartesian module gives rank `r`. -/
theorem stackFiniteLocallyFree_tensor_rank_one {Y : StackInGroupoids.{u}}
    (M N : StackFiniteLocallyFreeModule Y) (r : ℕ)
    (hM : ∀ (y : Y.toSchPseudofunctor.CoGrothendieck) (t : y.base), (M.pullback y).rank t = r)
    (hN : ∀ (y : Y.toSchPseudofunctor.CoGrothendieck) (t : y.base), (N.pullback y).rank t = 1)
    (y : Y.toSchPseudofunctor.CoGrothendieck) (t : y.base) :
    ((stackFiniteLocallyFree_tensor M N).pullback y).rank t = r := by
  have h1 : ((stackFiniteLocallyFree_tensor M N).pullback y).rank t =
      (M.pullback y).rank t * (N.pullback y).rank t :=
    FiniteLocallyFreeSheaf.rank_tensor_apply (M.pullback y) (N.pullback y) t
  rw [h1, hM y t, hN y t, mul_one]

/-- A Cartesian module of constant rank on a Deligne–Mumford stack has locally free small étale
restriction. -/
theorem stackFiniteLocallyFree_toEtale_isLocallyFree {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y) (r : ℕ)
    (hM : ∀ (y : Y.toSchPseudofunctor.CoGrothendieck) (t : y.base), (M.pullback y).rank t = r) :
    (stackFiniteLocallyFree_toEtale M).IsLocallyFree := by
  obtain ⟨g, hg, _⟩ := (stackFiniteLocallyFree_toEtale_hasRank hY M r hM).exists_frames
  haveI := hg
  exact g.isLocallyFree

/-- Assemble a compatible family of big-site sections of `FH.carrier` into a global section of
the small étale sheaf `stackFiniteLocallyFree_toEtale FH`. -/
def stackFiniteLocallyFree_toEtale_globalSection {Y : StackInGroupoids.{u}}
    (FH : StackFiniteLocallyFreeModule Y)
    (σ : ∀ y : Y.toSchPseudofunctor.CoGrothendieck, FH.carrier.val.obj (op y))
    (hσ : ∀ {y' y : Y.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      FH.carrier.val.map f.op (σ y) = σ y') :
    (stackFiniteLocallyFree_toEtale FH).sections := by
  let secAt : ∀ W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ,
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor FH.carrier W.unop) := fun W =>
    ⟨fun j => σ (etaleElemToCoGroth W.unop j), fun {j j'} g => by
      exact hσ (etaleElemHomToCoGroth W.unop g)⟩
  refine ⟨fun W => stackFiniteLocallyFree_toEtaleSection FH W (secAt W), ?_⟩
  intro W W' f
  change (stackFiniteLocallyFree_toEtale FH).val.map f
      (stackFiniteLocallyFree_toEtaleSection FH W (secAt W)) =
    stackFiniteLocallyFree_toEtaleSection FH W' (secAt W')
  rw [← stackFiniteLocallyFree_toEtaleSection_naturality FH f (secAt W)]
  congr 1
  apply Subtype.ext
  funext j
  exact hσ (etaleSiteHomToCoGroth f.unop j)

/-- Helper: evaluate a section of `FH.carrier` at a test-scheme point `y` as a global section
of `(FH.pullback y).obj`. -/
def stackFiniteLocallyFree_sectionToTop {Y : StackInGroupoids.{u}}
    (FH : StackFiniteLocallyFreeModule Y)
    (y : Y.toSchPseudofunctor.CoGrothendieck)
    (s : FH.carrier.val.obj (op y)) :
    Γ((FH.pullback y).obj, ⊤) :=
  ((Scheme.Modules.pullbackId y.base).hom.app (FH.pullback y).obj).val.app (op ⊤)
    ((FH.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) s)

/-- Helper: convert a global section of `(FH.pullback y).obj` to a section of `FH.carrier` at `y`. -/
def stackFiniteLocallyFree_topToSection {Y : StackInGroupoids.{u}}
    (FH : StackFiniteLocallyFreeModule Y)
    (y : Y.toSchPseudofunctor.CoGrothendieck)
    (t : Γ((FH.pullback y).obj, ⊤)) :
    FH.carrier.val.obj (op y) :=
  (FH.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
    (((Scheme.Modules.pullbackId y.base).inv.app (FH.pullback y).obj).val.app (op ⊤) t)

end HodgeAtoms.Stack

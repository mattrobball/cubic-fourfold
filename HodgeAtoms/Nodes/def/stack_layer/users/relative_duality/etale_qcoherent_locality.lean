module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

/-!
# Quasi-coherence on the small étale site of a Deligne--Mumford stack is étale local

New-layer restatement (over all schemes of a universe `u`, no base) of the old
`etaleQCLocality` (stated there for Deligne--Mumford stacks over `Spec ℂ` at universe 0; nothing in
it uses the complex numbers).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Quasi-coherence on `X_et` is étale local: an `O_X`-module is quasi-coherent exactly when
its restriction to every object of `X_et` is quasi-coherent. -/
@[blueprint "def.stack_layer.users.relative_duality.etale_qcoherent_locality"]
theorem etaleQCLocality (X : StackInGroupoids.{u}) (_hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) :
    M.IsQuasicoherent ↔
      ∀ U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, (M.over U).IsQuasicoherent := by
  constructor
  · intro hM U
    have : M.IsQuasicoherent := hM
    have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    have : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasBinaryProducts X _hX
    exact SheafOfModules.isQuasicoherent_over (R := structureSheaf X.toSchPseudofunctor) M U
  · intro hU
    let Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor →
      AlgebraicSpaceEtaleObject X.toSchPseudofunctor := id
    have hcov : (etaleTopology X.toSchPseudofunctor).CoversTop Y := by
      intro W
      refine GrothendieckTopology.covering_of_eq_top _ ?_
      ext Z f
      simp only [Sieve.top_apply, iff_true]
      exact ⟨Z, ⟨𝟙 Z⟩⟩
    have : ∀ U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, (M.over U).IsQuasicoherent := hU
    exact SheafOfModules.IsQuasicoherent.of_coversTop
      (R := structureSheaf X.toSchPseudofunctor) M Y hcov

end HodgeAtoms.Stack

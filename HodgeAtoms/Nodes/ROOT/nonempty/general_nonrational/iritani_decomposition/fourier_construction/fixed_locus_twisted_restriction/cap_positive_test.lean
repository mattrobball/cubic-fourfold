module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_moduli_space_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_cap.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)

open CategoryTheory.Pretriangulated

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "real" => complexAlgebraicSpaceRealization
local notation "Laur" => LaurentPolynomial ℂ


/-- The tower test is evaluated after the marked caps on occupied slots.
The parity sign is exactly the sign from reordering the evaluation word. -/
theorem capPositiveTest (Q : AffineEquivariantDMStack ℂ 1)
    {n m : ℕ} (σ : Fin n → Fin m) (free : Finset (Fin m)) (k : Fin n → ℕ)
    (mark : Fin n → EndCap[Q]) (A : Fin n → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (h : ∀ i, σ i ∉ free → mark i = localizedEquivariantChernCap Q (A i) 1)
    (inv : ℕ) (scalar : LocalizedEquivariantChow Q →+ Laur)
    {D : Type} (cycle : LocalizedEquivariantChow Q → D) (lhs rhs : D → Laur)
    (orig : ∀ x, scalar x = lhs (cycle x))
    (sign : ∀ d, rhs d = ((-1 : ℂ)^inv) • lhs d) :
    let marked := (List.ofFn fun a => if σ a ∈ free then (1 : EndCap[Q]) else mark a ^ k a).prod
    let test := ((-1 : ℂ)^inv) • (scalar.comp marked.toAddMonoidHom)
    let other := (List.ofFn fun a => if σ a ∈ free then 1 else
      localizedEquivariantChernCap Q (A a) 1 ^ k a).prod
    ∀ x, test x = rhs (cycle (other x)) := by
  intro marked test other x
  have mk : marked = other := by
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext a
    by_cases ha : σ a ∈ free
    · simp only [ha, ite_true]
    · simp only [ha, ite_false, h a ha]
  change ((-1 : ℂ)^inv) • scalar (marked x) = _
  rw [mk, orig, sign]

end HodgeAtoms.BigJAssembly

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_setup
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
variable {A : Type} [CommRing A] [Algebra ℚ A]

local notation "Hloc(" M ")" =>
  DirectSum ℕ (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))

variable (r : ℕ) (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
variable (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
variable {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
variable (hcoarse : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
variable (coefficients : Localization (equivariantChowDenominators.{0} r) →+* A)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

local notation "Chowloc(" r "," G "," hG ")" =>
  LocalizedEquivariantChow (trivialEquivariantDMStack G hG r)

local notation "Lloc" => Localization (equivariantChowDenominators.{0} r)

local notation "I" => LocalizedTrivialActionBettiIndex r G

local notation "genFun" => (fun p : I =>
  localizedHomogeneousChowClass (trivialEquivariantDMStack G hG r) (p.2.1 : ℤ)
    (trivialEquivariantChowLift r G hG p.1.2 p.2.1 p.2.2))

local notation "val" "(" i ")" =>
  localizedTrivialActionBettiValue (A := A) r G hG hproper π hcoarse i

local notation "Psi" "(" l ")" => Finsupp.sum l (fun i s => coefficients s • val(i))

/-- The ordinary-to-equivariant lifts generate the Chow homology of a trivial
torus action over the torus coefficient ring, by the projective bundle
formula on finite mixed spaces. The normalized Betti map is therefore the
scalar extension of the ordinary rational cycle class. -/
theorem localizedTrivialActionBettiCycleClass_existsUnique :
    ∃! cl : Chowloc(r, G, hG) →+ Hloc(M),
      (∀ (s : Localization (equivariantChowDenominators.{0} r)) (x : Chowloc(r, G, hG)),
        cl (s • x) = coefficients s • cl x) ∧
      ∀ (desc : _) (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
          (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc)
        (d : ℕ) (a : rationalChowGroup (Base(G)).X (d : ℤ)),
        cl (localizedHomogeneousChowClass (trivialEquivariantDMStack G hG r) d
          (trivialEquivariantChowLift r G hG hdesc d a)) =
          DirectSum.of (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))
            (2 * d) ((1 : A) ⊗ₜ[ℚ] properDMStackBettiCycleClass hG hproper π hcoarse d a) := by
  classical
  have hA : Submodule.span Lloc (Set.range genFun) = ⊤ :=
    localizedTrivialActionBettiGeneration r G hG hproper
  have hB : ∀ l l' : I →₀ Lloc,
      Finsupp.linearCombination Lloc genFun l = Finsupp.linearCombination Lloc genFun l' →
      Psi(l) = Psi(l') :=
    fun l l' hl => localizedTrivialActionBettiRelation (r := r) (G := G) (hG := hG)
      (hproper := hproper) (π := π) (hcoarse := hcoarse) (coefficients := coefficients) l l' hl
  have hPsi_add : ∀ l l' : I →₀ Lloc, Psi(l + l') = Psi(l) + Psi(l') := by
    intro l l'
    exact Finsupp.sum_add_index (fun i _ => by rw [map_zero, zero_smul])
      (fun i _ m1 m2 => by rw [map_add, add_smul])
  have hPsi_zero : Psi((0 : I →₀ Lloc)) = 0 :=
    Finsupp.sum_zero_index
  have hPsi_smul : ∀ (s : Lloc) (l : I →₀ Lloc), Psi(s • l) = coefficients s • Psi(l) := by
    intro s l
    have h1 : Psi(s • l) = l.sum (fun i a => coefficients (s * a) • val(i)) :=
      Finsupp.sum_smul_index (fun i => by rw [map_zero, zero_smul])
    have h2 : coefficients s • Psi(l) =
        l.sum (fun i a => coefficients s • (coefficients a • val(i))) :=
      Finsupp.smul_sum
    rw [h1, h2]
    exact Finsupp.sum_congr (fun i _ => by rw [map_mul, mul_smul])
  have hsurj : ∀ z : Chowloc(r, G, hG), ∃ l : I →₀ Lloc,
      Finsupp.linearCombination Lloc genFun l = z := by
    intro z
    have hz : z ∈ LinearMap.range (Finsupp.linearCombination Lloc genFun) := by
      rw [Finsupp.range_linearCombination, hA]
      exact Submodule.mem_top
    exact LinearMap.mem_range.1 hz
  let clFun : Chowloc(r, G, hG) → Hloc(M) := fun z => Psi(Classical.choose (hsurj z))
  have hclFun_eq : ∀ (z : Chowloc(r, G, hG)) (l : I →₀ Lloc),
      Finsupp.linearCombination Lloc genFun l = z → clFun z = Psi(l) := by
    intro z l hl
    have h1 : Finsupp.linearCombination Lloc genFun (Classical.choose (hsurj z)) = z :=
      Classical.choose_spec (hsurj z)
    have h2 : Psi(l) = Psi(Classical.choose (hsurj z)) := hB l (Classical.choose (hsurj z)) (hl.trans h1.symm)
    rw [h2]
  have hcl_zero : clFun 0 = 0 := by
    have h := hclFun_eq 0 0 (by simp)
    rw [h, hPsi_zero]
  have hcl_add : ∀ z z' : Chowloc(r, G, hG), clFun (z + z') = clFun z + clFun z' := by
    intro z z'
    have hrep : Finsupp.linearCombination Lloc genFun
        (Classical.choose (hsurj z) + Classical.choose (hsurj z')) = z + z' := by
      rw [map_add, Classical.choose_spec (hsurj z), Classical.choose_spec (hsurj z')]
    rw [hclFun_eq (z + z') _ hrep, hPsi_add,
      ← hclFun_eq z _ (Classical.choose_spec (hsurj z)),
      ← hclFun_eq z' _ (Classical.choose_spec (hsurj z'))]
  let cl : Chowloc(r, G, hG) →+ Hloc(M) :=
    { toFun := clFun, map_zero' := hcl_zero, map_add' := hcl_add }
  have hP : ∀ (s : Lloc) (x : Chowloc(r, G, hG)), cl (s • x) = coefficients s • cl x := by
    intro s x
    have hrep : Finsupp.linearCombination Lloc genFun
        (s • Classical.choose (hsurj x)) = s • x := by
      rw [map_smul, Classical.choose_spec (hsurj x)]
    show clFun (s • x) = coefficients s • clFun x
    rw [hclFun_eq (s • x) _ hrep, hPsi_smul,
      ← hclFun_eq x _ (Classical.choose_spec (hsurj x))]
  have hQ : ∀ (desc : _) (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
        (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc)
      (d : ℕ) (a : rationalChowGroup (Base(G)).X (d : ℤ)),
      cl (localizedHomogeneousChowClass (trivialEquivariantDMStack G hG r) d
        (trivialEquivariantChowLift r G hG hdesc d a)) =
        DirectSum.of (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))
          (2 * d) ((1 : A) ⊗ₜ[ℚ] properDMStackBettiCycleClass hG hproper π hcoarse d a) := by
    intro desc hdesc d a
    have hsingle : Finsupp.linearCombination Lloc genFun
        (Finsupp.single (⟨⟨desc, hdesc⟩, d, a⟩ : I) (1 : Lloc)) = genFun ⟨⟨desc, hdesc⟩, d, a⟩ := by
      simp only [Finsupp.linearCombination_single, one_smul]
    have h1 := hclFun_eq _ _ hsingle
    have hval : Psi(Finsupp.single (⟨⟨desc, hdesc⟩, d, a⟩ : I) (1 : Lloc)) =
        DirectSum.of (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))
          (2 * d) ((1 : A) ⊗ₜ[ℚ] properDMStackBettiCycleClass hG hproper π hcoarse d a) := by
      have hsingle_val : ∀ c : Lloc, Psi(Finsupp.single (⟨⟨desc, hdesc⟩, d, a⟩ : I) c) =
          coefficients c • val(⟨⟨desc, hdesc⟩, d, a⟩) :=
        fun c => Finsupp.sum_single_index (by rw [map_zero, zero_smul])
      rw [hsingle_val, map_one, one_smul, localizedTrivialActionBettiValue_apply]
    exact h1.trans hval
  refine existsUnique_of_exists_of_unique ⟨cl, hP, hQ⟩ ?_
  intro cl1 cl2 h1 h2
  refine AddMonoidHom.ext fun z => ?_
  have key : ∀ (c : Chowloc(r, G, hG) →+ Hloc(M)),
      (∀ (s : Lloc) (x : Chowloc(r, G, hG)), c (s • x) = coefficients s • c x) →
      (∀ (desc : _) (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
          (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc)
        (d : ℕ) (a : rationalChowGroup (Base(G)).X (d : ℤ)),
        c (localizedHomogeneousChowClass (trivialEquivariantDMStack G hG r) d
          (trivialEquivariantChowLift r G hG hdesc d a)) =
          DirectSum.of (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))
            (2 * d) ((1 : A) ⊗ₜ[ℚ] properDMStackBettiCycleClass hG hproper π hcoarse d a)) →
      c z = Psi(Classical.choose (hsurj z)) := by
    intro c hcP hcQ
    have hl := Classical.choose_spec (hsurj z)
    rw [← hl]
    have hmain : ∀ l : I →₀ Lloc,
        c (Finsupp.linearCombination Lloc genFun l) = Psi(l) := by
      let F1 : (I →₀ Lloc) →+ Hloc(M) :=
        c.comp (Finsupp.linearCombination Lloc genFun).toAddMonoidHom
      let F2 : (I →₀ Lloc) →+ Hloc(M) :=
        { toFun := fun l => l.sum (fun i s => coefficients s • val(i))
          map_zero' := hPsi_zero
          map_add' := hPsi_add }
      have hF : F1 = F2 := Finsupp.addHom_ext fun x y => by
        show c ((Finsupp.linearCombination Lloc genFun) (Finsupp.single x y)) =
          (Finsupp.single x y).sum (fun i s => coefficients s • val(i))
        rw [Finsupp.linearCombination_single,
          Finsupp.sum_single_index (by rw [map_zero, zero_smul]), hcP]
        congr 1
        rw [localizedTrivialActionBettiValue_apply]
        exact hcQ x.1.1 x.1.2 x.2.1 x.2.2
      intro l
      exact congrArg (fun (f : (I →₀ Lloc) →+ Hloc(M)) => f l) hF
    convert hmain (Classical.choose (hsurj z))
  rw [key cl1 h1.1 h1.2, key cl2 h2.1 h2.2]

/-- Realize the localized equivariant Chow class of a proper DM stack with
trivial split-torus action as a rational Borel–Moore class in the Künneth
presentation after the specified character substitution. -/
@[blueprint "localized_trivial_action_betti_cycle_class"]
def localizedTrivialActionBettiCycleClass : Chowloc(r, G, hG) →+ Hloc(M) :=
  (localizedTrivialActionBettiCycleClass_existsUnique r G hG hproper π hcoarse coefficients).exists.choose

/-- The chosen Betti map takes an ordinary cycle lifted to equivariant Chow to
the ordinary Betti cycle class with scalar factor one. -/
theorem localizedTrivialActionBettiCycleClass_lift
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc)
    (d : ℕ) (a : rationalChowGroup (Base(G)).X (d : ℤ)) :
    localizedTrivialActionBettiCycleClass r G hG hproper π hcoarse coefficients
        (localizedHomogeneousChowClass (trivialEquivariantDMStack G hG r) d
          (trivialEquivariantChowLift r G hG hdesc d a)) =
      DirectSum.of (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))
        (2 * d) ((1 : A) ⊗ₜ[ℚ] properDMStackBettiCycleClass hG hproper π hcoarse d a) := by
  exact (localizedTrivialActionBettiCycleClass_existsUnique r G hG hproper π hcoarse
    coefficients).exists.choose_spec.2 desc hdesc d a

end HodgeAtoms.Stack

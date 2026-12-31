module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_test
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)
local notation "Space(" M ")" => complexAlgebraicSpaceRealization.obj M

/-- The signed diagonal formula for coarse evaluations passes from homogeneous
lifts to arbitrary paired operators on the matched stack and its two factors. -/
theorem bigJFixed_match_test {ν I J : Type*} [Fintype ν] (deg : ν → ℕ)
    (coeff : Λ →+* Laur)
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (hproperH : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
    {MH : Over (AlgSpace.ofScheme.obj S)} (πH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace MH))
    (hcH : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 MH.left πH.left)
    (K : FppfSliceStack S) (hK : IsSeparatedDMFiniteType (Base(K)))
    (hproperK : dmFiniteTypeProperStacks.IsProperStack (Base(K)))
    {MK : Over (AlgSpace.ofScheme.obj S)} (πK : StackOver.Hom (Base(K)) (StackOver.ofAlgSpace MK))
    (hcK : coarseModuliSpaceDMStack (Base(K)) hK.1 hK.2.1 hK.2.2 MK.left πK.left)
    (L : FppfSliceStack S) (hL : IsSeparatedDMFiniteType (Base(L)))
    (hproperL : dmFiniteTypeProperStacks.IsProperStack (Base(L)))
    {ML : Over (AlgSpace.ofScheme.obj S)} (πL : StackOver.Hom (Base(L)) (StackOver.ofAlgSpace ML))
    (hcL : coarseModuliSpaceDMStack (Base(L)) hL.1 hL.2.1 hL.2.2 ML.left πL.left)
    (P : Polynomial (OrdinaryCohomologyRing (Space(MH)) ℂ))
    (A : ν → Polynomial (OrdinaryCohomologyRing (Space(MK)) ℂ))
    (B : ν → Polynomial (OrdinaryCohomologyRing (Space(ML)) ℂ)) :
    let Z := trivialEquivariantDMStack H hH 1
    let X := trivialEquivariantDMStack K hK 1
    let Y := trivialEquivariantDMStack L hL 1
    let l := fun ξ => bigJFixed_componentScalar (Space(MH))
      (localizedTrivialActionBettiCycleClass 1 H hH hproperH πH hcH coeff ξ) P
    let r := fun ξ zeta => ∑ e, (-1 : ℤ)^deg e •
      (bigJFixed_componentScalar (Space(MK))
        (localizedTrivialActionBettiCycleClass 1 K hK hproperK πK hcK coeff ξ) (A e) *
       bigJFixed_componentScalar (Space(ML))
        (localizedTrivialActionBettiCycleClass 1 L hL hproperL πL hcL coeff zeta) (B e))
    letI : Module Λ Laur := Module.compHom Laur coeff
    ∀ (m : I → J → LocalizedEquivariantChow Z) (x : I → LocalizedEquivariantChow X)
      (y : J → LocalizedEquivariantChow Y)
      (U : Subalgebra Λ (Cap(Z) × Cap(X))) (V : Subalgebra Λ (Cap(Z) × Cap(Y))),
      (∀ (t : LocalizedEquivariantChow Z →ₗ[Λ] Laur)
        (w : LocalizedEquivariantChow X →ₗ[Λ] LocalizedEquivariantChow Y →ₗ[Λ] Laur),
        (∀ i j, t (m i j) = w (x i) (y j)) →
        ∀ a ∈ U, ∀ b ∈ V, ∀ i j,
          t (a.1 (b.1 (m i j))) = w (a.2 (x i)) (b.2 (y j))) →
      (∀ i j, l (m i j) = r (x i) (y j)) →
      ∀ a ∈ U, ∀ b ∈ V, ∀ i j,
        l (a.1 (b.1 (m i j))) = r (a.2 (x i)) (b.2 (y j)) := by
  intro Z X Y l r
  let : Module Λ Laur := Module.compHom Laur coeff
  intro m x y U V pair base a ha b hb i j
  obtain ⟨t, ht⟩ := bigJFixed_localizedTest H hH hproperH πH hcH coeff P
  choose f hf using fun e => bigJFixed_localizedTest K hK hproperK πK hcK coeff (A e)
  choose g hg using fun e => bigJFixed_localizedTest L hL hproperL πL hcL coeff (B e)
  let mul : Laur →ₗ[Λ] Laur →ₗ[Λ] Laur := LinearMap.mk₂ Λ (· * ·)
    add_mul (fun c x y => mul_assoc (coeff c) x y) mul_add
    (fun c x y => mul_left_comm x (coeff c) y)
  let w : LocalizedEquivariantChow X →ₗ[Λ] LocalizedEquivariantChow Y →ₗ[Λ] Laur :=
    ∑ e, (-1 : ℤ)^deg e • ((mul.comp (f e)).compl₂ (g e))
  have hw (u v) : w u v = r u v := by
    simp only [w, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, hf, hg]
    rfl
  rw [show l _ = _ from (ht (a.1 (b.1 (m i j)))).symm, ← hw]
  exact pair t w (fun k n => (ht _).trans ((base k n).trans (hw _ _).symm)) a ha b hb i j

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- Apply the ordered Chern caps and then a clearing character power. -/
def bigJFixed_capped_source {n : ℕ} (X : AffineEquivariantDMStack ℂ 1)
    (vX : equivariantChowTotalModule X)
    (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (k : Fin n → ℕ) (m : ℕ) : equivariantChowTotalModule X :=
      let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
      let p := (List.ofFn fun i => List.replicate (k i) i).flatten
      let ch := fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
            Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
              (SetLike.mem_coe.mpr (equivariantChowChernClass X (L i) 1).property))⟩ :
                equivariantOperationalChowRing X)
      (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ m)
        (equivariantOpCap X (p.reverse.map ch).prod vX)

/-- Push the polynomial combination of ordinary lifts on one trivial source. -/
def bigJFixed_lifted_sum (X : AffineEquivariantDMStack ℂ 1)
    (G : FppfSliceStack S)
    (hG : IsSeparatedDMFiniteType (StackOver.ofSlice G.val G.property.1 G.property.2))
    (f : (trivialEquivariantDMStack G hG 1).action.action ⟶ X.action.action)
    (hf : IsProperMorphismDMStacks (trivialEquivariantDMStack G hG 1).isDM X.isDM
      (coherentActionUnderlyingMap T (trivialEquivariantDMStack G hG 1).stack
        (trivialEquivariantDMStack G hG 1).action X.stack X.action f))
    (s₀ : Finset (LocalizedTrivialActionBettiIndex 1 G))
    (a : LocalizedTrivialActionBettiIndex 1 G → EquivariantChowCoefficients.{0} 1) :
    equivariantChowTotalModule X :=
  let F := trivialEquivariantDMStack G hG 1
  let z := fun i : LocalizedTrivialActionBettiIndex 1 G =>
    DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup F l) (i.2.1 : ℤ)
      (trivialEquivariantChowLift 1 G hG i.1.2 i.2.1 i.2.2)
  equivariantChowTotalMap F X id (equivariantChowPushforward F X f hf)
    (∑ i ∈ s₀, equivariantOpCap F (equivariantChowCoefficientMap F (a i)) (z i))

/-- Isolate the evaluations of the two sides while the stack is abstract. -/
theorem bigJFixed_class_balance {n : ℕ} (C : Type*) [Fintype C] (X : AffineEquivariantDMStack ℂ 1)
    (G : C → FppfSliceStack S)
    (hG : ∀ c, IsSeparatedDMFiniteType (StackOver.ofSlice (G c).val (G c).property.1 (G c).property.2))
    (f : ∀ c, (trivialEquivariantDMStack (G c) (hG c) 1).action.action ⟶ X.action.action)
    (hf : ∀ c, IsProperMorphismDMStacks (trivialEquivariantDMStack (G c) (hG c) 1).isDM X.isDM
          (coherentActionUnderlyingMap T (trivialEquivariantDMStack (G c) (hG c) 1).stack
            (trivialEquivariantDMStack (G c) (hG c) 1).action X.stack X.action (f c)))
    (vX : equivariantChowTotalModule X)
    (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (k : Fin n → ℕ)
    (m : ℕ) (s₀ : ∀ c, Finset (LocalizedTrivialActionBettiIndex 1 (G c)))
    (a : ∀ c, LocalizedTrivialActionBettiIndex 1 (G c) → EquivariantChowCoefficients.{0} 1) :
    (let F := fun c => trivialEquivariantDMStack (G c) (hG c) 1
      let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
      let z := fun c (i : LocalizedTrivialActionBettiIndex 1 (G c)) =>
            DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup (F c) l) (i.2.1 : ℤ)
              (trivialEquivariantChowLift 1 (G c) (hG c) i.1.2 i.2.1 i.2.2)
      let p := (List.ofFn fun i => List.replicate (k i) i).flatten
      let ch := fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
            Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
              (SetLike.mem_coe.mpr (equivariantChowChernClass X (L i) 1).property))⟩ :
                equivariantOperationalChowRing X)
      let weights := fun c => (∑ i ∈ s₀ c, equivariantOpCap (F c) (equivariantChowCoefficientMap (F c) (a c i)) (z c i))
      (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ m)
            (equivariantOpCap X (p.reverse.map ch).prod
              vX) =
            ∑ c, equivariantChowTotalMap (F c) X id
              (equivariantChowPushforward (F c) X (f c) (hf c))
              (weights c)) →
    bigJFixed_capped_source X vX L k m =
      ∑ c, bigJFixed_lifted_sum X (G c) (hG c) (f c) (hf c) (s₀ c) (a c) := by
  intro h
  exact h

end HodgeAtoms

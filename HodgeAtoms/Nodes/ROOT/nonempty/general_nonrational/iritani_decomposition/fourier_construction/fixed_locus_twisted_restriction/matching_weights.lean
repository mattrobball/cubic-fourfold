module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_whitney
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import TauCeti.Algebra.BigOperators.Group.List
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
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

/-- Multiply the comparisons for all moving characters in the given order.
Missing summands can be represented by zero bundles. No commutativity of the
ambient endomorphism ring is assumed. -/
theorem bigJFixed_matching_weights {B : Scheme.{u}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X) (gp : GeometricPoint Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X)
    {I : Type*} (L : List I) (χ : I → ULift.{u} (Fin r) →₀ ℤ)
    (C₁ C₀ D₁ D₀ N S : I → StackFiniteLocallyFreeModule Y.X) (c₁ c₀ d₁ d₀ n s : I → ℕ)
    (rC₁ : ∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = c₁ i)
    (rC₀ : ∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = c₀ i)
    (rD₁ : ∀ i x, ∀ t : x.base, ((D₁ i).pullback x).rank t = d₁ i)
    (rD₀ : ∀ i x, ∀ t : x.base, ((D₀ i).pullback x).rank t = d₀ i)
    (rN : ∀ i x, ∀ t : x.base, ((N i).pullback x).rank t = n i)
    (rS : ∀ i x, ∀ t : x.base, ((S i).pullback x).rank t = s i)
    (h : ∀ i ∈ L, ∃ (C D : CochainComplex (DifferentialStackModules Y.X) ℤ)
      (P Q : DifferentialStackModules Y.X) (A E : DerivedCategory (DifferentialStackModules Y.X))
      (_ : A ≅ DerivedCategory.Q.obj C) (_ : E ≅ DerivedCategory.Q.obj D),
      C.IsStrictlyGE (-1) ∧ C.IsStrictlyLE 0 ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
      FLF[P] ∧ FLF[Q] ∧ FLF[C.X (-1)] ∧ FLF[C.X 0] ∧ FLF[D.X (-1)] ∧ FLF[D.X 0] ∧
      Nonempty (EtaleOf (C₁ i) ≅ (C.X (-1)).dual) ∧ Nonempty (EtaleOf (C₀ i) ≅ (C.X 0).dual) ∧
      Nonempty (EtaleOf (D₁ i) ≅ (D.X (-1)).dual) ∧ Nonempty (EtaleOf (D₀ i) ≅ (D.X 0).dual) ∧
      Nonempty (EtaleOf (N i) ≅ P.dual) ∧ Nonempty (EtaleOf (S i) ≅ Q.dual) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules Y.X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A) (b : A ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : (DerivedCategory.singleFunctor _ 0).obj Q ⟶ E) (f : E ⟶ M)
      (ε : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj Q)⟦(1 : ℤ)⟧),
      Triangle.mk a b δ ∈ distTriang _ ∧ Triangle.mk c f ε ∈ distTriang _) :
    let w := fun (V : I → StackFiniteLocallyFreeModule Y.X) (ρ : I → ℕ) (i : I) =>
      Eu[X, π, V i, ρ i, χ i]
    let p := fun V ρ => (L.map (w V ρ)).prod
    p C₀ c₀ * p S s * p D₁ d₁ = p D₀ d₀ * p N n * p C₁ c₁ ∧
      Commute (p S s) (p D₀ d₀) ∧ Commute (p C₀ c₀) (p D₀ d₀ * p N n) := by
  intro w p
  have hc {V W : I → StackFiniteLocallyFreeModule Y.X} {v t : I → ℕ}
      (hv : ∀ i x, ∀ a : x.base, ((V i).pullback x).rank a = v i)
      (ht : ∀ i x, ∀ a : x.base, ((W i).pullback x).rank a = t i) (i j : I) :
      Commute (w V v i) (w W t j) :=
    commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
      (stackFiniteLocallyFree_pullback_rank π (V i) (v i) (hv i))
      (stackFiniteLocallyFree_pullback_rank π (W j) (t j) (ht j)) _ _ _ _
  have cp {R : Type (u + 1)} [Monoid R] {v t : I → R} (hvt : ∀ i j, Commute (v i) (t j)) :
      Commute (L.map v).prod (L.map t).prod := by
    refine Commute.list_prod_left _ _ fun a ha => Commute.list_prod_right _ _ fun b hb => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    exact hvt i j
  refine ⟨?_, cp (hc rS rD₀), (cp (hc rC₀ rD₀)).mul_right (cp (hc rC₀ rN))⟩
  have splitProd {R : Type (u + 1)} [Monoid R] (f g : I → R) (hg : ∀ i j, Commute (g i) (f j)) :
      (L.map f).prod * (L.map g).prod = (L.map fun i => f i * g i).prod :=
    (List.prod_map_mul_of_pairwise_commute (List.pairwise_of_forall hg)).symm
  dsimp only [p]
  rw [splitProd _ _ (hc rS rC₀), splitProd _ _ (hc rN rD₀),
    splitProd _ _ (fun i j => (hc rD₁ rC₀ i j).mul_right (hc rD₁ rS i j)),
    splitProd _ _ (fun i j => (hc rC₁ rD₀ i j).mul_right (hc rC₁ rN i j))]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  obtain ⟨C, D, P, Q, A, E, a, e, _, _, _, _, hp, hq, hc₁, hc₀, hd₁, hd₀,
    ⟨ec₁⟩, ⟨ec₀⟩, ⟨ed₁⟩, ⟨ed₀⟩, ⟨en⟩, ⟨es⟩, ht⟩ := h i hi
  exact bigJFixed_matching_whitney X hY gp π a e ht hp hq hc₁ hc₀ hd₁ hd₀
    (C₁ i) (C₀ i) (D₁ i) (D₀ i) _ _ _ _ (rC₁ i) (rC₀ i) (rD₁ i) (rD₀ i)
    ec₁ ec₀ ed₁ ed₀ (N i) (S i) _ _ (rN i) (rS i) en es (χ i)

end HodgeAtoms.Stack

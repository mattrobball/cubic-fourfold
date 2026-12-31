module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_whitney_path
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
theorem bigJFixed_matching_weights_path {B : Scheme.{u}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X) (gp : GeometricPoint Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X)
    {I : Type*} (L : List I) (χ : I → ULift.{u} (Fin r) →₀ ℤ)
    {m : ℕ} (C₁ C₀ D₁ D₀ N : I → StackFiniteLocallyFreeModule Y.X)
    (S : Fin m → I → StackFiniteLocallyFreeModule Y.X)
    (c₁ c₀ d₁ d₀ n : I → ℕ) (s : Fin m → I → ℕ)
    (rC₁ : ∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = c₁ i)
    (rC₀ : ∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = c₀ i)
    (rD₁ : ∀ i x, ∀ t : x.base, ((D₁ i).pullback x).rank t = d₁ i)
    (rD₀ : ∀ i x, ∀ t : x.base, ((D₀ i).pullback x).rank t = d₀ i)
    (rN : ∀ i x, ∀ t : x.base, ((N i).pullback x).rank t = n i)
    (rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (h : ∀ i ∈ L, ∃ (C D : CochainComplex (DifferentialStackModules Y.X) ℤ)
      (P : DifferentialStackModules Y.X) (Q : Fin m → DifferentialStackModules Y.X) (A E : DerivedCategory (DifferentialStackModules Y.X))
      (_ : A ≅ DerivedCategory.Q.obj C) (_ : E ≅ DerivedCategory.Q.obj D),
      C.IsStrictlyGE (-1) ∧ C.IsStrictlyLE 0 ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
      FLF[P] ∧ (∀ j, FLF[Q j]) ∧ FLF[C.X (-1)] ∧ FLF[C.X 0] ∧ FLF[D.X (-1)] ∧ FLF[D.X 0] ∧
      Nonempty (EtaleOf (C₁ i) ≅ (C.X (-1)).dual) ∧ Nonempty (EtaleOf (C₀ i) ≅ (C.X 0).dual) ∧
      Nonempty (EtaleOf (D₁ i) ≅ (D.X (-1)).dual) ∧ Nonempty (EtaleOf (D₀ i) ≅ (D.X 0).dual) ∧
      Nonempty (EtaleOf (N i) ≅ P.dual) ∧ (∀ j, Nonempty (EtaleOf (S j i) ≅ (Q j).dual)) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules Y.X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A) (b : A ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (f : E ⟶ M),
      Triangle.mk a b δ ∈ distTriang _ ∧
      BigJAssembly.TrianglePath (List.ofFn fun j => (DerivedCategory.singleFunctor _ 0).obj (Q j)) f) :
    let w := fun (V : I → StackFiniteLocallyFreeModule Y.X) (ρ : I → ℕ) (i : I) =>
      Eu[X, π, V i, ρ i, χ i]
    let p := fun V ρ => (L.map (w V ρ)).prod
    p C₀ c₀ * (List.ofFn fun j => p (S j) (s j)).prod * p D₁ d₁ = p D₀ d₀ * p N n * p C₁ c₁ ∧
      Commute ((List.ofFn fun j => p (S j) (s j)).prod) (p D₀ d₀) ∧ Commute (p C₀ c₀) (p D₀ d₀ * p N n) := by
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
  have splitProd {R : Type (u + 1)} [Monoid R] (f g : I → R) (hg : ∀ i j, Commute (g i) (f j)) :
      (L.map f).prod * (L.map g).prod = (L.map fun i => f i * g i).prod :=
    (List.prod_map_mul_of_pairwise_commute (List.pairwise_of_forall hg)).symm
  let v := fun i => (List.ofFn fun j => w (S j) (s j) i).prod
  have hcS {V : I → StackFiniteLocallyFreeModule Y.X} {t : I → ℕ}
      (ht : ∀ i x, ∀ a : x.base, ((V i).pullback x).rank a = t i) (i k : I) :
      Commute (v i) (w V t k) := by
    refine Commute.list_prod_left _ _ fun a ha => ?_
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hc (rS j) ht i k
  have splitS (l : List (Fin m)) :
      (l.map fun j => p (S j) (s j)).prod =
        (L.map fun i => (l.map fun j => w (S j) (s j) i).prod).prod := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      refine splitProd _ _ fun i k => Commute.list_prod_left _ _ fun a ha => ?_
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      exact hc (rS b) (rS j) i k
  have hs : (List.ofFn fun j => p (S j) (s j)).prod = (L.map v).prod := by
    simpa only [List.map_ofFn, Function.comp_def, id_eq, v] using
      splitS (List.ofFn (id : Fin m → Fin m))
  rw [hs]
  refine ⟨?_, cp (hcS rD₀), (cp (hc rC₀ rD₀)).mul_right (cp (hc rC₀ rN))⟩
  dsimp only [p]
  rw [splitProd _ _ (hcS rC₀), splitProd _ _ (hc rN rD₀),
    splitProd _ _ (fun i j => (hc rD₁ rC₀ i j).mul_right (hcS rD₁ j i).symm),
    splitProd _ _ (fun i j => (hc rC₁ rD₀ i j).mul_right (hc rC₁ rN i j))]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  obtain ⟨C, D, P, Q, A, E, a, e, _, _, _, _, hp, hq, hc₁, hc₀, hd₁, hd₀,
    ⟨ec₁⟩, ⟨ec₀⟩, ⟨ed₁⟩, ⟨ed₀⟩, ⟨en⟩, es, ht⟩ := h i hi
  exact bigJFixed_matching_whitney_path X hY gp π a e ht hp hq hc₁ hc₀ hd₁ hd₀
    (C₁ i) (C₀ i) (D₁ i) (D₀ i) _ _ _ _ (rC₁ i) (rC₀ i) (rD₁ i) (rD₀ i)
    ec₁ ec₀ ed₁ ed₀ (N i) (fun j => S j i) _ (fun j => s j i) (rN i) (fun j => rS j i) en es (χ i)

end HodgeAtoms.Stack

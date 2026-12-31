module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_factor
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

/-- Whitney identity for one character of the matching diagram. The two cones
are the same obstruction complex with all smoothing parameters retained on
the source side. The term from the target appears opposite the smoothing term. -/
theorem bigJFixed_matching_whitney_path {B : Scheme.{u}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X) (gp : GeometricPoint Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X)
    {C D : CochainComplex (DifferentialStackModules Y.X) ℤ}
    [C.IsStrictlyGE (-1)] [C.IsStrictlyLE 0] [D.IsStrictlyGE (-1)] [D.IsStrictlyLE 0]
    {m : ℕ} {P : DifferentialStackModules Y.X} {Q : Fin m → DifferentialStackModules Y.X} {A E : DerivedCategory (DifferentialStackModules Y.X)}
    (cmp : A ≅ DerivedCategory.Q.obj C) (glued : E ≅ DerivedCategory.Q.obj D)
    (h : ∃ (M : DerivedCategory (DifferentialStackModules Y.X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A) (b : A ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (f : E ⟶ M),
      Triangle.mk a b δ ∈ distTriang _ ∧
      BigJAssembly.TrianglePath (List.ofFn fun j => (DerivedCategory.singleFunctor _ 0).obj (Q j)) f)
    (hP : FLF[P]) (hQ : (∀ j, FLF[Q j]))
    (hC₁ : FLF[C.X (-1)]) (hC₀ : FLF[C.X 0]) (hD₁ : FLF[D.X (-1)]) (hD₀ : FLF[D.X 0])
    (C₁ C₀ D₁ D₀ : StackFiniteLocallyFreeModule Y.X) (c₁ c₀ d₁ d₀ : ℕ)
    (rC₁ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (C₁.pullback x).rank t = c₁)
    (rC₀ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (C₀.pullback x).rank t = c₀)
    (rD₁ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (D₁.pullback x).rank t = d₁)
    (rD₀ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (D₀.pullback x).rank t = d₀)
    (eC₁ : EtaleOf C₁ ≅ (C.X (-1)).dual) (eC₀ : EtaleOf C₀ ≅ (C.X 0).dual)
    (eD₁ : EtaleOf D₁ ≅ (D.X (-1)).dual) (eD₀ : EtaleOf D₀ ≅ (D.X 0).dual)
    (N : StackFiniteLocallyFreeModule Y.X) (S : Fin m → StackFiniteLocallyFreeModule Y.X)
    (n : ℕ) (s : Fin m → ℕ)
    (rN : ∀ x, ∀ t : x.base, (N.pullback x).rank t = n)
    (rS : ∀ j x, ∀ t : x.base, ((S j).pullback x).rank t = s j)
    (eN : EtaleOf N ≅ P.dual) (eS : ∀ j, Nonempty (EtaleOf (S j) ≅ (Q j).dual))
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    Eu[X, π, C₀, c₀, χ] * (List.ofFn fun j => Eu[X, π, S j, s j, χ]).prod * Eu[X, π, D₁, d₁, χ] =
      Eu[X, π, D₀, d₀, χ] * Eu[X, π, N, n, χ] * Eu[X, π, C₁, c₁, χ] := by
  obtain ⟨M, a, b, δ, f, hA, hE⟩ := h
  obtain ⟨T, θ, t, V, ht, ht', ht₁, ht₀, rv, ⟨ev⟩, hv⟩ :=
    weightFactorCap_of_triangle X hY π cmp hA hC₁ hC₀ hP C₁ N c₁ n rC₁ rN eC₁ eN χ
  obtain ⟨U, τ, i, W, _, hu, hu', hu₁, hu₀, rw', ⟨ew⟩, hw⟩ :=
    weightFactorCap_of_path X hY π glued hE hD₁ hD₀ hQ D₁ S d₁ s rD₁ rS eD₁ eS χ
  rw [mul_assoc, mul_assoc (Eu[X, π, D₀, d₀, χ]), ← hw, ← hv]
  exact weightFactorCap_twoTerm_negOne X hY gp π T U (θ ≪≫ τ.symm)
    ht₁ ht₀ hu₁ hu₀ V C₀ W D₀ _ _ _ _ rv rC₀ rw' rD₀
    ev (eC₀ ≪≫ SheafOfModules.dualIso (R := structureSheafCommRing Y.X.toSchPseudofunctor) t) ew (eD₀ ≪≫ SheafOfModules.dualIso (R := structureSheafCommRing Y.X.toSchPseudofunctor) i) χ

end HodgeAtoms.Stack

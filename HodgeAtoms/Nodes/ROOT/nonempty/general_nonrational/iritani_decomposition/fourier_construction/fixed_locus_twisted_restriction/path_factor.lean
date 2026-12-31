module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_path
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

open BigJAssembly
/-- Extend the two-term presentation successively along the path, retaining
the ordered product of character factors for its degree-zero fibres. -/
theorem weightFactorCap_of_path {B : Scheme.{u}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X)
    {C : CochainComplex (DifferentialStackModules Y.X) ℤ}
    [C.IsStrictlyGE (-1)] [C.IsStrictlyLE 0]
    {m : ℕ} {Q : Fin m → DifferentialStackModules Y.X}
    {A M : DerivedCategory (DifferentialStackModules Y.X)}
    (cmp : A ≅ DerivedCategory.Q.obj C) {f : A ⟶ M}
    (path : TrianglePath (List.ofFn fun j => (DerivedCategory.singleFunctor _ 0).obj (Q j)) f)
    (hC₁ : FLF[C.X (-1)]) (hC₀ : FLF[C.X 0]) (hQ : ∀ j, FLF[Q j])
    (C₁ : StackFiniteLocallyFreeModule Y.X) (S : Fin m → StackFiniteLocallyFreeModule Y.X)
    (c₁ : ℕ) (s : Fin m → ℕ)
    (rC₁ : ∀ x, ∀ t : x.base, (C₁.pullback x).rank t = c₁)
    (rS : ∀ j x, ∀ t : x.base, ((S j).pullback x).rank t = s j)
    (eC₁ : EtaleOf C₁ ≅ (C.X (-1)).dual) (eS : ∀ j, Nonempty (EtaleOf (S j) ≅ (Q j).dual))
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    ∃ (T : CochainComplex (DifferentialStackModules Y.X) ℤ)
      (_ : DerivedCategory.Q.obj T ≅ M) (_ : C.X 0 ≅ T.X 0)
      (W : StackFiniteLocallyFreeModule Y.X) (w : ℕ),
      T.IsStrictlyGE (-1) ∧ T.IsStrictlyLE 0 ∧ FLF[T.X (-1)] ∧ FLF[T.X 0] ∧
      (∀ x, ∀ t : x.base, (W.pullback x).rank t = w) ∧
      Nonempty (EtaleOf W ≅ (T.X (-1)).dual) ∧
      Eu[X, π, W, w, χ] =
        (List.ofFn fun j => Eu[X, π, S j, s j, χ]).prod * Eu[X, π, C₁, c₁, χ] := by
  induction m generalizing C A M c₁ C₁ with
  | zero =>
    rw [List.ofFn_zero] at path
    cases path with
    | nil e =>
      refine ⟨C,cmp.symm ≪≫ e,Iso.refl _,C₁,c₁,inferInstance,inferInstance,hC₁,hC₀,
        rC₁,⟨eC₁⟩,?_⟩
      rw [List.ofFn_zero, List.prod_nil, one_mul]
  | succ m ih =>
    rw [List.ofFn_succ] at path
    cases path with
    | cons h tail =>
      obtain ⟨e⟩ := eS 0
      obtain ⟨T,θ,t,V,ht,ht',ht₁,ht₀,rv,⟨ev⟩,hv⟩ :=
        weightFactorCap_of_triangle X hY π cmp h hC₁ hC₀ (hQ 0) C₁ (S 0) c₁ (s 0)
          rC₁ (rS 0) eC₁ e χ
      obtain ⟨U,τ,u,W,w,hu,hu',hu₁,hu₀,rw',ew,hw⟩ := ih (Q := fun j => Q j.succ)
        θ.symm tail ht₁ ht₀ (fun j => hQ j.succ) V (fun j => S j.succ) _ (fun j => s j.succ)
        rv (fun j => rS j.succ) ev (fun j => eS j.succ)
      refine ⟨U,τ,t ≪≫ u,W,w,hu,hu',hu₁,hu₀,rw',ew,?_⟩
      have hc : Commute (Eu[X, π, S 0, s 0, χ])
          (List.ofFn fun j : Fin m => Eu[X, π, S j.succ, s j.succ, χ]).prod := by
        refine Commute.list_prod_right _ _ fun a ha => ?_
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
        exact commute_localizedEquivariantChowCap_characterWeightEulerFactor X _ _
          (stackFiniteLocallyFree_pullback_rank π _ _ (rS 0))
          (stackFiniteLocallyFree_pullback_rank π _ _ (rS j.succ)) _ _ _ _
      rw [hw, hv, List.ofFn_succ, List.prod_cons, ← mul_assoc, hc.eq]
end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_stages
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_product_unit

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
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
local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators r))
  (LocalizedEquivariantChow X)
local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

open CategoryTheory.Pretriangulated

/-- Successive node cuts. Stage `0` is the glued complex and the last stage the fully cut one.
Each occupied slot gives its own pair of weight triangles between two successive stages. The Euler
caps of the first and last stages then differ by the ordered products of all smoothing and node
caps. No splitting across different cuts is used. -/
theorem bigJFixed_moving_iterated (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (gp : GeometricPoint (OnBase F).X) (L : List (Fin r →₀ ℤ)) (hL : 0 ∉ L)
    {m : ℕ} (free : Finset (Fin m))
    (W₁ W₀ : Fin (m + 1) → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (w₁ w₀ : Fin (m + 1) → (Fin r →₀ ℤ) → ℕ)
    (N S : Fin m → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (n s : Fin m → (Fin r →₀ ℤ) → ℕ)
    (rW₁ : ∀ j i x, ∀ t : x.base, ((W₁ j i).pullback x).rank t = w₁ j i)
    (rW₀ : ∀ j i x, ∀ t : x.base, ((W₀ j i).pullback x).rank t = w₀ j i)
    (rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (stay : ∀ j ∈ free, W₁ j.succ = W₁ j.castSucc ∧ W₀ j.succ = W₀ j.castSucc ∧
      w₁ j.succ = w₁ j.castSucc ∧ w₀ j.succ = w₀ j.castSucc)
    (tri : ∀ j ∉ free, ∀ i ∈ L, ∃ (C D : CochainComplex (DifferentialStackModules (OnBase F).X) ℤ)
      (P Q : DifferentialStackModules (OnBase F).X)
      (A E : DerivedCategory (DifferentialStackModules (OnBase F).X))
      (_ : A ≅ DerivedCategory.Q.obj C) (_ : E ≅ DerivedCategory.Q.obj D),
      C.IsStrictlyGE (-1) ∧ C.IsStrictlyLE 0 ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
      FLF[P] ∧ FLF[Q] ∧ FLF[C.X (-1)] ∧ FLF[C.X 0] ∧ FLF[D.X (-1)] ∧ FLF[D.X 0] ∧
      Nonempty (EtaleOf (W₁ j.succ i) ≅ (C.X (-1)).dual) ∧
      Nonempty (EtaleOf (W₀ j.succ i) ≅ (C.X 0).dual) ∧
      Nonempty (EtaleOf (W₁ j.castSucc i) ≅ (D.X (-1)).dual) ∧
      Nonempty (EtaleOf (W₀ j.castSucc i) ≅ (D.X 0).dual) ∧
      Nonempty (EtaleOf (N j i) ≅ P.dual) ∧ Nonempty (EtaleOf (S j i) ≅ Q.dual) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules (OnBase F).X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A) (b : A ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : (DerivedCategory.singleFunctor _ 0).obj Q ⟶ E) (f : E ⟶ M)
      (ε : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj Q)⟦(1 : ℤ)⟧),
      Triangle.mk a b δ ∈ distTriang _ ∧ Triangle.mk c f ε ∈ distTriang _) :
    let X := trivialEquivariantDMStack F hF r
    let q := (trivialActionQuotientProjection Tgrp F desc hd).left
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{0} (Fin r)) (-i)
    let p := fun (V : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (ρ : (Fin r →₀ ℤ) → ℕ) =>
      (L.map fun i => Eu[X, q, V i, ρ i, χ i]).prod
    ∀ (V : Fin (m + 1) → StackFiniteLocallyFreeModule (Quo[X]).X)
      (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) (e : Fin m → ℕ)
      (u : Fin m → (EndCap[X])ˣ),
    (∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((U i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((R i).pullback x).rank t = e i) →
    (∀ i ∉ free, (u i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) →
    (∀ j ∉ free, (L.map (n j)).sum = e j ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (N j i)), χ].carrier ≅
        (R j).carrier)) →
    (∀ j ∉ free, (L.map (s j)).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (S j i)), χ].carrier ≅
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor (V j.castSucc) (U j))).carrier)) →
    let ψ := fun i => localizedEquivariantChernCap X (V i) 1
    let E := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    let δ := fun i => if i ∈ free then (1 : EndCap[X]) else -ψ i.castSucc - (u i : EndCap[X])
    let A := (List.ofFn E).prod
    let D := (List.ofFn δ).prod
    let a₀ := p (W₀ (Fin.last m)) (w₀ (Fin.last m))
    let a₁ := p (W₁ (Fin.last m)) (w₁ (Fin.last m))
    let g₀ := p (W₀ 0) (w₀ 0)
    let g₁ := p (W₁ 0) (w₁ 0)
    a₀ * D * g₁ = g₀ * A * a₁ ∧ Commute D g₀ ∧ Commute a₀ (g₀ * A) := by
  intro X q χ p
  exact bigJFixed_moving_stages X (Y := OnBase F) hF.1 gp q L χ free W₁ W₀ w₁ w₀ N S n s
    rW₁ rW₀ rN rS stay tri fun j =>
      (bigJFixed_weight_product_unit F hF hd L hL (W₀ j.castSucc) (w₀ j.castSucc) (rW₀ _)).1

end HodgeAtoms

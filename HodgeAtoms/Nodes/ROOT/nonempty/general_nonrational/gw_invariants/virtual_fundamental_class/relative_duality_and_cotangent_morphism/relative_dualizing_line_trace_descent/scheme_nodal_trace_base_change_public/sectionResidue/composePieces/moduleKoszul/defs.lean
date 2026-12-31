module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The Koszul complex of a sequence `r` as a cochain complex in degrees `-c, …, 0`. -/
noncomputable def koszulCochain {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    CochainComplex (ModuleCat.{u} A) ℤ :=
  (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extend ComplexShape.embeddingDownNat

/-- The term of the Koszul cochain complex in degree `-k` is the exterior power of degree `k`. -/
noncomputable def koszulCochainXIso {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) {k : ℕ} {n : ℤ}
    (h : -(k : ℤ) = n) :
    (koszulCochain r).X n ≅ (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).X k :=
  (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extendXIso ComplexShape.embeddingDownNat h

/-- The augmentation of the Koszul complex of `r` to `A ⧸ (r)` in degree `0`. -/
noncomputable def koszulCochainAug {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    koszulCochain r ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
      (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) :=
  (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).map
      (koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) r)) ≫
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat _ 0 0 rfl).hom

/-- The value on `e_1 ∧ … ∧ e_c` of a map from the Koszul complex to a module in degree `-c`. -/
noncomputable def koszulTopValue {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    {T : ModuleCat.{u} A}
    (q : koszulCochain r ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj T) : T :=
  ((koszulCochainXIso r (k := c) (n := -(c : ℤ)) rfl).inv ≫ q.f (-(c : ℤ)) ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(c : ℤ)) T).hom)
      (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1))

end HodgeAtoms

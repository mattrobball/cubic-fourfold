module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_corrected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flag_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_cap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack



attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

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

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators r))
  (LocalizedEquivariantChow X)

/-- Compute a pushed, corrected matching class from its weight triangles.
Only the central cotangents at occupied slots need to be nilpotent.
The normal and smoothing contributions are specified by bundle
isomorphisms, with the smoothing tangent dual to the tensor of cotangents. -/
theorem bigJFixed_matching_geometric {B : Scheme.{0}} (X : AffineEquivariantDMStack k r)
    {Y : StackOver B} (hY : IsDeligneMumford Y.X) (gp : GeometricPoint Y.X)
    (π : StackInGroupoids.Hom (Quo[X]).X Y.X)
    {I : Type} (L : List I) (χ : I → ULift.{0} (Fin r) →₀ ℤ)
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
    ∀ {Z H : Type*} [AddCommGroup Z] [AddCommMonoid H]
      (push : LocalizedEquivariantChow X →+ Z) (test : Z →+ H) (x : Z)
      (y z : LocalizedEquivariantChow X),
    (∀ w, x = push w ↔ push (p D₀ d₀ w) = push (p D₁ d₁ y)) →
    Function.Injective ⇑(p C₀ c₀) → p C₀ c₀ z = p C₁ c₁ y →
    ∀ {m : ℕ} (free : Finset (Fin m)) (k₀ : Fin m → ℕ) (j : ℕ)
      (V : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[X]).X)
      (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X)
      (e : Fin m → ℕ) (u' : Fin m → (EndCap[X])ˣ),
    (∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((U i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((R i).pullback x).rank t = e i) →
    let ψ := fun i => localizedEquivariantChernCap X (V i) 1
    let E := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    let F := (List.ofFn fun i => if i ∈ free then ψ i.castSucc ^ k₀ i else 1).prod
    (∀ i ∉ free, IsNilpotent (ψ i.castSucc)) →
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) →
    let flags := (List.finRange m).filter fun i => decide (i ∉ free)
    let smooth := fun i : Fin m =>
      stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor (V i.castSucc) (U i))
    let bundle := fun (W : I → StackFiniteLocallyFreeModule Y.X) =>
      (L.map fun i => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback π (W i))
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm (χ i)))).foldr
            stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    let sum := fun (W : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) =>
      (flags.map W).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    (L.map n).sum = (flags.map e).sum → ((bundle N).carrier ≅ (sum R).carrier) →
    (L.map s).sum = flags.length → ((bundle S).carrier ≅ (sum smooth).carrier) →
    ∀ cap : Z →+ Z, (∀ w, cap (push w) = push ((F * ψ (Fin.last m) ^ j) w)) →
    test (cap x) =
      ∑ᶠ t : Fin m → ℕ, test (push (((List.ofFn fun a =>
        ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k₀ i then (1 : EndCap[X]) else 0)
          else (-1 : EndCap[X]) ^ (t i + 1) * E i *
            (↑(u' i ^ (-(t i : ℤ) - 1)) : EndCap[X])).prod) z)) := by
  intro w p Z H _ _ push test x y z hx hi hz m free k₀ j V U R e u' hv hu hr ψ E F hn he
    flags smooth bundle sum hnr en hsr es cap hcap
  refine bigJFixed_matching_corrected X hY gp π L χ C₁ C₀ D₁ D₀ N S c₁ c₀ d₁ d₀ n s
    rC₁ rC₀ rD₁ rD₀ rN rS h push test x y z hx hi hz free k₀ j V U R e u'
    hv hu hr hn he ?_ ?_ cap hcap
  · exact bigJFixed_flag_weights X L χ (fun i => stackFiniteLocallyFree_pullback π (N i)) n
      (fun i => stackFiniteLocallyFree_pullback_rank π _ _ (rN i)) free R e hr hnr en
  have hs (i) (a : i ∉ free) : ∀ x, ∀ t : x.base, ((smooth i).pullback x).rank t = 1 :=
    stackFiniteLocallyFree_dual_rank _ 1
      (stackFiniteLocallyFree_tensor_rank_one _ _ 1 (hv i.castSucc) (hu i a))
  have hlen : (L.map s).sum = (flags.map fun _ => (1 : ℕ)).sum := by
    rw [hsr]
    suffices ∀ l : List (Fin m), l.length = (l.map fun _ => (1 : ℕ)).sum from this flags
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons, ih, Nat.add_comm]
  refine (bigJFixed_flag_weights X L χ (fun i => stackFiniteLocallyFree_pullback π (S i)) s
    (fun i => stackFiniteLocallyFree_pullback_rank π _ _ (rS i)) free smooth (fun _ => 1)
    hs hlen es).trans ?_
  congr 2
  funext i
  by_cases a : i ∈ free
  · simp [a]
  simp only [ite_eq_right a, he i a]
  exact bigJFixed_smoothing_cap X (V i.castSucc) (U i) (smooth i)
    (hv _) (hu i a) (hs i a) (Iso.refl _)

end HodgeAtoms.Stack

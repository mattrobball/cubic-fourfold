module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_nonzero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_smoothing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_head
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract
public import Mathlib.Data.Fin.Rev
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X

local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

open TauCeti.SheafOfModules
set_option quotPrecheck false in
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

local notation "base" => Spec (CommRingCat.of ℂ)
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M
open scoped ZeroObject

/-- The rank of the total domain weight at any character, on any test stack, is the sum of the
ranks of the attaching lines and of the piece weights. It is computed on a series over a test
stack with zero absolute cotangent complex, such as a geometric point. -/
theorem bigJFixed_series_count {Q : StackOver base} (hQ : IsDeligneMumford Q.X)
    {Q' : StackInGroupoids.{0}} (hQ' : IsDeligneMumford Q')
    {n : ℕ} (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (i : Fin 1 →₀ ℤ) (src : Prop) {H A : D[Q.X]} (hH : IsZero H)
    (B : Fin (n+1) → D[Q.X])
    (D : ∀ k, BigJFixedBasedPiece H (B k)) (F : BigJFixedBasedPiece H A)
    (Cn Bn : Fin n → StackFiniteLocallyFreeModule Q.X)
    (hc : ∀ j x t, ((Cn j).pullback x).rank t = 1)
    (hb : ∀ j x t, ((Bn j).pullback x).rank t = 1)
    (Cn' Bn' : Fin n → StackFiniteLocallyFreeModule Q')
    (hc' : ∀ j x t, ((Cn' j).pullback x).rank t = 1)
    (hb' : ∀ j x t, ((Bn' j).pullback x).rank t = 1)
    (κ : Fin n → Fin 1 →₀ ℤ) :
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) ι) X
    let Lc := fun (j : Fin n) (ι : Fin 1 →₀ ℤ) => ((singleFunctor Mod[_] 0).obj
      (if ι = κ (Fin.revPerm j) then EtaleOf (Cn (Fin.revPerm j)) ⊗ EtaleOf (Bn (Fin.revPerm j))
        else 0))⟦(1 : ℤ)⟧
    let Lc' := fun (j : Fin n) (ι : Fin 1 →₀ ℤ) => ((singleFunctor Mod[_] 0).obj
      (if ι = κ (Fin.revPerm j) then EtaleOf (Cn' (Fin.revPerm j)) ⊗ EtaleOf (Bn' (Fin.revPerm j))
        else 0))⟦(1 : ℤ)⟧
    ∀ (res : ∀ k, A ⟶ B k)
    (_ : bigJFixed_based_series src B (D 0) (fun j => D j.succ) F sI Lc res)
    (_ : ∀ k, Triangle.mk (D k).p (D k).t (D k).m ∈ distTriang D[Q.X])
    (u : F.P ⟶ F.P) (_ : F.t ≫ u = F.l ≫ F.t)
    (vi : ∀ k, (D k).P ⟶ (D k).P) (_ : ∀ k, (D k).t ≫ vi k = (D k).l ≫ (D k).t)
    (_ : PerfectAmplitudeComplex Q.X hQ F.P)
    (_ : ∀ k, PerfectAmplitudeComplex Q.X hQ (D k).P)
    {X : D[Q.X]} (Pt : Retract X F.P)
    (_ : bigJFixed_spectral_retract ((fun v : F.P ⟶ F.P => v ≫ v)^[2] (u - sI i F.P)) Pt)
    {Yi : Fin (n+1) → D[Q.X]} (Ti : ∀ k, Retract (Yi k) (D k).P)
    (_ : ∀ k, bigJFixed_spectral_retract ((fun v : (D k).P ⟶ (D k).P => v ≫ v)^[2]
      (vi k - sI i (D k).P)) (Ti k))
    (y : GeometricPoint Q.X) (y' : GeometricPoint Q') (X' : D[Q']) (Y' : Fin (n+1) → D[Q'])
    (_ : ∀ k, PerfectAmplitudeComplex Q' hQ' (Y' k))
    (_ : Rk(hQ',y',X') = Rk(hQ,y,X)) (_ : ∀ k, Rk(hQ',y',(Y' k)) = Rk(hQ,y,(Yi k))),
    Rk(hQ',y',X') = ((List.ofFn fun j => Lc' j i).reverse.map (bigJFixed_point_rank hQ' y')).sum +
      Rk(hQ',y',(⨁ Y')) := by
  intro sI Lc Lc'
  refine @fun res hser tri u hu vi hvi hPt hP X Pt hp Yi Ti hti y y' X' Y' hY' hx hy => ?_
  have chain := (bigJFixed_based_series_iff ..).mp hser D rfl (fun _ => rfl)
  obtain ⟨-,-,-,hl⟩ := bigJFixed_series_smoothing hQ Cn Bn hc hb κ i
  have (k : Fin (n+1)) : Epi (D k).t := by
    have : IsIso (D k).t := (Triangle.isZero₁_iff_isIso₂ _ (tri k)).mp hH
    infer_instance
  exact bigJFixed_weight_rank src B (fun k => (D k).P) (fun k => (D k).G) (fun k => (D k).t)
    (fun k => (D k).l) (fun k => (D k).ψ) (fun k => (D k).p) (fun k => (D k).m)
    F.p F.t F.l F.ψ sI Lc res chain i (fun f => derivedUnitAction_naturality f) hQ y u hu vi hvi
    hPt (bigJFixed_point_rank_biproduct hQ y _ hP).1 hl Pt Yi Ti hp hti hQ' y' X' Y'
    (fun j => Lc' j i) (fun k => perfectAmplitudeComplex_of_retract (Ti k) (hP k)) hY' hx hy
    (fun j => (bigJFixed_series_head hQ' y' _ _ (hc' _) (hb' _) _ i).trans
      (bigJFixed_series_head hQ y _ _ (hc _) (hb _) _ i).symm)

end HodgeAtoms.Stack

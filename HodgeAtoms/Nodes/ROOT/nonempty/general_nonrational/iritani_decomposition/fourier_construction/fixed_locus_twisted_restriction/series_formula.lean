module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_central
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_bundle
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract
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

/-- **The rank formula of the total domain weight at a nonzero character.** On any test stack,
the rank of the total domain weight is the sum of the ranks of the attaching lines and of the arm
weights; the centre does not contribute. It is read off a series over a test stack with zero
absolute cotangent complex (a point) whose centre has the identity as domain action, once the
total weight and each arm weight have the same rank on the two test stacks. -/
theorem bigJFixed_series_formula {Q₀ : StackOver base} (hQ₀ : IsDeligneMumford Q₀.X)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    {n : ℕ} (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (i : Fin 1 →₀ ℤ) (hi : i ≠ 0) (src : Prop) {H A : D[Q₀.X]} (hH : IsZero H)
    (B : Fin ((n+1)+1) → D[Q₀.X])
    (D : ∀ k, BigJFixedBasedPiece H (B k)) (F : BigJFixedBasedPiece H A)
    (Cn₀ Bn₀ : Fin (n+1) → StackFiniteLocallyFreeModule Q₀.X)
    (hc₀ : ∀ j x t, ((Cn₀ j).pullback x).rank t = 1)
    (hb₀ : ∀ j x t, ((Bn₀ j).pullback x).rank t = 1)
    (Cn Bn : Fin (n+1) → StackFiniteLocallyFreeModule Q)
    (hc : ∀ j x t, ((Cn j).pullback x).rank t = 1)
    (hb : ∀ j x t, ((Bn j).pullback x).rank t = 1)
    (κ : Fin (n+1) → Fin 1 →₀ ℤ) :
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q₀.X]) => derivedUnitAction (Z := Q₀.X)
      (dmMonomialEndo (Q₀.toBase.vcomp (schemeStackMap z.left)) ι) X
    let Lc₀ := fun (j : Fin (n+1)) (ι : Fin 1 →₀ ℤ) => ((singleFunctor Mod[_] 0).obj
      (if ι = κ (Fin.revPerm j) then EtaleOf (Cn₀ (Fin.revPerm j)) ⊗ EtaleOf (Bn₀ (Fin.revPerm j))
        else 0))⟦(1 : ℤ)⟧
    let Lc := fun (j : Fin (n+1)) (ι : Fin 1 →₀ ℤ) => ((singleFunctor Mod[_] 0).obj
      (if ι = κ (Fin.revPerm j) then EtaleOf (Cn (Fin.revPerm j)) ⊗ EtaleOf (Bn (Fin.revPerm j))
        else 0))⟦(1 : ℤ)⟧
    ∀ (res : ∀ k, A ⟶ B k)
    (_ : bigJFixed_based_series src B (D 0) (fun j => D j.succ) F sI Lc₀ res)
    (_ : ∀ k, Triangle.mk (D k).p (D k).t (D k).m ∈ distTriang D[Q₀.X])
    (u : F.P ⟶ F.P) (_ : F.t ≫ u = F.l ≫ F.t)
    (vi : ∀ k, (D k).P ⟶ (D k).P) (_ : ∀ k, (D k).t ≫ vi k = (D k).l ≫ (D k).t)
    (_ : vi 0 = 𝟙 _)
    (_ : PerfectAmplitudeComplex Q₀.X hQ₀ F.P)
    (_ : ∀ k, PerfectAmplitudeComplex Q₀.X hQ₀ (D k).P)
    {X₀ : D[Q₀.X]} (Pt₀ : Retract X₀ F.P)
    (_ : bigJFixed_spectral_retract ((fun v : F.P ⟶ F.P => v ≫ v)^[2] (u - sI i F.P)) Pt₀)
    {Ya₀ : Fin (n+1) → D[Q₀.X]} (Ta₀ : ∀ j, Retract (Ya₀ j) (D j.succ).P)
    (_ : ∀ j, bigJFixed_spectral_retract ((fun v : (D j.succ).P ⟶ (D j.succ).P => v ≫ v)^[2]
      (vi j.succ - sI i (D j.succ).P)) (Ta₀ j))
    (y₀ : GeometricPoint Q₀.X) (y : GeometricPoint Q) (X : D[Q]) (Ya : Fin (n+1) → D[Q])
    (_ : ∀ j, PerfectAmplitudeComplex Q hQ (Ya j))
    (_ : Rk(hQ,y,X) = Rk(hQ₀,y₀,X₀)) (_ : ∀ j, Rk(hQ,y,(Ya j)) = Rk(hQ₀,y₀,(Ya₀ j))),
    Rk(hQ,y,X) = ((List.ofFn fun j => Lc j i).reverse.map (bigJFixed_point_rank hQ y)).sum +
      Rk(hQ,y,(⨁ (Fin.cons (α := fun _ => D[Q]) 0 Ya))) := by
  intro sI Lc₀ Lc
  refine @fun res hser tri u hu vi hvi hv0 hPt hP X₀ Pt₀ hp Ya₀ Ta₀ hTa y₀ y X Ya hY hx hy => ?_
  obtain ⟨T₀,hT₀,-⟩ := bigJFixed_series_central (sI i (D 0).P)
    (bigJFixed_series_nonzero Q₀ z hz (D 0).P i hi) 2
  have z0 : PerfectAmplitudeComplex Q hQ (0 : D[Q]) :=
    perfectAmplitudeComplex_of_retract
      { i := 0, r := 0, retract := (isZero_zero _).eq_of_src _ _ } (hY 0)
  refine bigJFixed_series_count hQ₀ hQ z i src hH B D F Cn₀ Bn₀ hc₀ hb₀ Cn Bn hc hb κ res hser tri
    u hu vi hvi hPt hP Pt₀ hp
    (Fin.cons (α := fun k => Retract (Fin.cons (α := fun _ => D[Q₀.X]) 0 Ya₀ k) (D k).P) T₀ Ta₀)
    ?_ y₀ y X (Fin.cons (α := fun _ => D[Q]) 0 Ya) ?_ hx ?_
  · refine Fin.cases ?_ hTa
    rw [hv0]
    exact hT₀
  · exact Fin.cases z0 hY
  · refine Fin.cases ?_ hy
    exact (bigJFixed_point_rank_zero hQ y (isZero_zero _)).trans
      (bigJFixed_point_rank_zero hQ₀ y₀ (isZero_zero _)).symm

end HodgeAtoms.Stack

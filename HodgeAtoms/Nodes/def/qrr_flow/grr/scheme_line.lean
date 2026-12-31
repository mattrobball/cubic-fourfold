module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.first_chern_scheme
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».scheme_grr.line_classes_cap
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ProjectiveBundleRationalChow
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.IteratedCap
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.TotalChernClass
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistFormula

/-! # The first Chern class on the stack of a scheme -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree)
open scoped TensorProduct

namespace HodgeAtoms

open Stack

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- On the stack of a scheme `Z` the first Chern class of a line bundle `L`, given by a bundle `B`
of rank one, is the first Chern class of the sheaf which `B` gives on `Z`. -/
theorem qrrFlowGRRScheme_line (Z : Over B₀) [IsLocallyNoetherian Z.left] (s : Z.left ⟶ B₀)
    [LocallyOfFiniteType s] (h : Z.hom = s) (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (L : SheafOfModules.{1} (structureSheaf (schemeOverStack Z).X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (schemeOverStack Z).X.toSchPseudofunctor) L)
    (B : StackFiniteLocallyFreeModule (schemeOverStack Z).X)
    (hB : ∀ x t, (B.pullback x).rank t = 1) (eB : Nonempty (stackFiniteLocallyFree_toEtale B ≅ L))
    (N : Z.left.Modules) [IsFiniteLocallyFree.{0, 0, 0} N]
    (e : Nonempty ((B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ N)) (z : CH[schemeOverStack Z]) :
    qrrFlowGRRScheme Z s h (qrrFlowGRRLineTotal hZ L hL z) =
      SchemeGRR.lineCap C₀ s N (qrrFlowGRRScheme Z s h z) := by
  subst h
  haveI : LocallyOfFiniteType (Z.left ↘ B₀) := inferInstanceAs (LocallyOfFiniteType Z.hom)
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (schemeOverStack Z).X.toSchPseudofunctor) L := hL
  obtain ⟨eB'⟩ := eB
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (schemeOverStack Z).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso eB'.symm
  obtain ⟨e'⟩ := e
  have hNinv := Stack.invertible_and_stacksInvertible_of_rank_one
    (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩) (fun t => hB _ t)
  have hNtau : SheafOfModules.isInvertible Z.left N :=
    (SheafOfModules.isInvertible Z.left).prop_of_iso e' hNinv.1
  haveI : SheafOfModules.isInvertible Z.left N := hNtau
  have hNstacks := Chow.stacks_isInvertible_of_isInvertible N hNtau
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible Z.left.sheaf.obj
      Z.left.ringCatSheaf.property N := hNstacks
  -- The scheme-side cap operator on one pure tensor.
  have hRHS : ∀ (n : ℤ) (q : ℚ) (y : Stacks.Chow.chowGroup C₀ Z.hom (n + 1)),
      SchemeGRR.lineCap C₀ Z.hom N
          (DirectSum.lof ℚ ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Z.hom j) (n + 1)
            (q ⊗ₜ[ℤ] y)) =
        DirectSum.lof ℚ ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Z.hom j) n
          (q ⊗ₜ[ℤ] Stacks.Chow.firstChernClassCapChow C₀ n Z.hom N y) := by
    intro n q y
    haveI := Stacks.ModuleDescent.isFiniteLocallyFreeOfRank_one_of_isInvertible Z.left N hNstacks
    have e1 : (Stacks.Chow.TotalChowClass.homComponent 1
          (Stacks.Chow.totalChernClassOfModule C₀ Z.hom N)) 1 =
        Stacks.Chow.totalChern C₀ Z.hom N 1 1 := by
      rw [Stacks.Chow.TotalChowClass.homComponent_apply]
      simp only [↓reduceIte]
      exact congrArg (fun t : Stacks.Chow.TotalChowClass C₀ Z.hom => t 1)
        (Stacks.Chow.totalChernClassOfModule_eq_totalChern C₀ Z.hom N 1)
    have hcap : Stacks.Chow.chowCohomologyCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀) Z.hom
          ((1 : ℕ) : ℤ) (Stacks.Chow.totalChern C₀ Z.hom N 1 1) (n + 1) y ≍
        Stacks.Chow.firstChernClassCapChow C₀ n Z.hom N y := by
      have hxy : (Stacks.Chow.chowGroupCast C₀ Z.hom
            (show (n + 1) = (n + 1 - 1) + 1 by omega)) y ≍ y :=
        Stacks.Chow.chowGroupCast_heq C₀ Z.hom _ _
      refine (Stacks.Chow.chowCohomologyCap_totalChern_one_heq C₀ Z.hom N (n + 1) y).trans ?_
      exact (Stacks.Chow.capOnChow_heq C₀ Z.hom (Stacks.Chow.invCap C₀ Z.hom N)
        (show (n + 1) - 1 = n by omega) hxy).trans
        (heq_of_eq (Stacks.Chow.invCap_capOnChow_eq C₀ Z.hom N n y))
    have hcast : Stacks.Chow.chowGroupCast C₀ Z.hom (show (n + 1) - 1 = n by omega)
          (Stacks.Chow.chowCohomologyCap C₀ (Stacks.Chow.gysinSystemOfInvertible C₀) Z.hom 1
            ((Stacks.Chow.TotalChowClass.homComponent 1
              (Stacks.Chow.totalChernClassOfModule C₀ Z.hom N)) 1) (n + 1) y) =
        Stacks.Chow.firstChernClassCapChow C₀ n Z.hom N y := by
      rw [e1]
      exact eq_of_heq ((Stacks.Chow.chowGroupCast_heq C₀ Z.hom _ _).trans hcap)
    have hlofC : ∀ {a b : ℤ} (h : a = b) (q' : ℚ) (w : Stacks.Chow.chowGroup C₀ Z.hom a),
        DirectSum.lof ℚ ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Z.hom j) b
            (q' ⊗ₜ[ℤ] Stacks.Chow.chowGroupCast C₀ Z.hom h w) =
          DirectSum.lof ℚ ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Z.hom j) a
            (q' ⊗ₜ[ℤ] w) := by
      intro a b h q' w
      subst h
      simp [Stacks.Chow.chowGroupCast_rfl]
    rw [SchemeGRR.lineCap_eq_cap, Stacks.Chow.rationalChowCap_lof,
      Stacks.Chow.rationalChowCapComponent_tmul_tmul]
    simp only [one_mul]
    rw [← hlofC (show (n + 1) - 1 = n by omega) q _, hcast]
  -- Transport in the stack Chow groups does not change the lof inclusion.
  have hlof : ∀ {a b : ℤ} (h : a = b) (w : rationalChowGroup (schemeOverStack Z).X a),
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (schemeOverStack Z).X d) b
          (rationalChowReindex h w) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (schemeOverStack Z).X d) a w := by
    intro a b h w
    subst h
    rw [rationalChowReindex_rfl]
  suffices hmap : (qrrFlowGRRScheme Z Z.hom rfl) ∘ₗ (qrrFlowGRRLineTotal hZ L hL) =
      (SchemeGRR.lineCap C₀ Z.hom N) ∘ₗ (qrrFlowGRRScheme Z Z.hom rfl) from
    LinearMap.congr_fun hmap z
  refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun x => ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, m = n + 1 := ⟨m - 1, by omega⟩
  have hbridge := Stack.schemeRationalChow_firstChernChowOperation hZ n B hB N e' x
  have hleft : qrrFlowGRRScheme Z Z.hom rfl
        (qrrFlowGRRLineTotal hZ L hL
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (schemeOverStack Z).X d) (n + 1) x)) =
      DirectSum.lof ℚ ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Z.hom j) n
        ((Stacks.Chow.firstChernClassCapChow C₀ n Z.hom N).toIntLinearMap.baseChange ℚ
          ((schemeRationalChow Z (n + 1)).symm x)) := by
    rw [qrrFlowGRRLineTotal_lof, ← hlof (show (n + 1) - 1 = n by omega) _,
      qrrFlowGRRScheme_lof, ← schemeRationalChow_symm_apply,
      Stack.firstChernChowOperation_iso (schemeOverStack Z) hZ L
        (stackFiniteLocallyFree_toEtale B) eB'.symm (n + 1), hbridge,
      LinearEquiv.symm_apply_apply]
  have hright : SchemeGRR.lineCap C₀ Z.hom N
        (qrrFlowGRRScheme Z Z.hom rfl
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (schemeOverStack Z).X d) (n + 1) x)) =
      SchemeGRR.lineCap C₀ Z.hom N
        (DirectSum.lof ℚ ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ Z.hom j) (n + 1)
          ((schemeRationalChow Z (n + 1)).symm x)) := by
    rw [qrrFlowGRRScheme_lof, ← schemeRationalChow_symm_apply]
  simp only [LinearMap.comp_apply]
  rw [hleft, hright]
  induction ((schemeRationalChow Z (n + 1)).symm x) using TensorProduct.inductionOn with
  | tmul q y =>
    rw [LinearMap.baseChange_tmul, hRHS n q y]
    simp
  | add u v hu hv => simp [map_add, hu, hv]

end HodgeAtoms

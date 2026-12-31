module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_scheme
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.stacks_cap
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.InvertibleCap

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ

/-- On the stack of a scheme, the first Chern operation of the realization of a Cartesian
rank-one module is the base-changed first Chern cap of the corresponding invertible scheme
module, read through `schemeRationalChow`. -/
theorem schemeRationalChow_firstChernChowOperation {Z : Over S₀} [LocallyOfFiniteType Z.hom]
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z)) (n : ℤ)
    (B : StackFiniteLocallyFreeModule (schemeOverStack Z).X)
    (hB : ∀ (x : (schemeOverStack Z).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = 1)
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (schemeOverStack Z).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (Nsch : Z.left.Modules) [SheafOfModules.isInvertible Z.left Nsch]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible Z.left.sheaf.obj
      Z.left.ringCatSheaf.property Nsch]
    (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ Nsch)
    (x : rationalChowGroup (schemeOverStack Z).X (n + 1)) :
    rationalChowReindex (by omega : n + 1 - 1 = n)
      (firstChernChowOperation (schemeOverStack Z) hZ (stackFiniteLocallyFree_toEtale B) (n + 1) x)
    = schemeRationalChow Z n
      ((Stacks.Chow.firstChernClassCapChow C₀ n Z.hom Nsch).toIntLinearMap.baseChange ℚ
        ((schemeRationalChow Z (n + 1)).symm x)) := by
  let : Z.left.Over S₀ := ⟨Z.hom⟩
  have : LocallyOfFiniteType (Z.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType Z.hom)
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have hSRC : ∀ (m : ℤ) (v : Stacks.Chow.chowGroup C₀ Z.hom m),
      schemeRationalChow Z m ((1 : ℚ) ⊗ₜ[ℤ] v) =
        (1 : ℚ) ⊗ₜ[ℤ] ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left m).choose.symm
          ((HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv Z.hom m).symm v)) := by
    intro m v
    rw [schemeRationalChow_eq, ← LinearEquiv.baseChange_symm]
    exact LinearEquiv.baseChange_tmul (R := ℤ) (A := ℚ) _ _ (1 : ℚ) v
  have key : ∀ w, rationalChowReindex (by omega : n + 1 - 1 = n)
        (firstChernChowOperation (schemeOverStack Z) hZ (stackFiniteLocallyFree_toEtale B) (n + 1)
          (schemeRationalChow Z (n + 1) w))
      = schemeRationalChow Z n
        ((Stacks.Chow.firstChernClassCapChow C₀ n Z.hom Nsch).toIntLinearMap.baseChange ℚ w) := by
    intro w
    have hpure : ∀ y : Stacks.Chow.chowGroup C₀ Z.hom (n + 1),
        rationalChowReindex (by omega : n + 1 - 1 = n)
          (firstChernChowOperation (schemeOverStack Z) hZ (stackFiniteLocallyFree_toEtale B) (n + 1)
            (schemeRationalChow Z (n + 1) ((1 : ℚ) ⊗ₜ[ℤ] y)))
        = schemeRationalChow Z n
          ((Stacks.Chow.firstChernClassCapChow C₀ n Z.hom Nsch).toIntLinearMap.baseChange ℚ
            ((1 : ℚ) ⊗ₜ[ℤ] y)) := by
      intro y
      obtain ⟨β, hβ⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective
        ((HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv Z.hom (n + 1)).symm y)
      have hy : y = (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv Z.hom (n + 1))
          (TauCeti.AlgebraicGeometry.Chow.cycleClass β) := by
        rw [hβ]
        exact ((HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv Z.hom (n + 1)).apply_symm_apply y).symm
      have hx : LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (n + 1)).choose.toAddMonoidHom.toIntLinearMap
            (schemeRationalChow Z (n + 1) ((1 : ℚ) ⊗ₜ[ℤ] y)) =
          (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass β := by
        rw [hSRC, LinearMap.lTensor_tmul, ← hβ]
        simp
      have hmain := firstChernChowOperation_schemeStack Z hZ B hB Nsch e n β _ hx
      have hcap : (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv Z.hom n).symm
          ((Stacks.Chow.firstChernClassCapChow C₀ n Z.hom Nsch) y) =
          HodgeAtoms.Chow.cyclesChernCap ℂ Nsch β := by
        have h2 := HodgeAtoms.Chow.tauCeti_chowEquiv_cyclesChernCap_ofInvertible ℂ Nsch β
        rw [hy, HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv_mk,
          Stacks.Chow.firstChernClassCapChow_mk]
        have h3 : (Stacks.Chow.firstChernClassCapOfInvertible C₀ Z.hom n Nsch)
            ((AddEquiv.addSubgroupCongr
              (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_cycles_eq Z.hom (n + 1))) β) =
            (HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv Z.hom n)
              (HodgeAtoms.Chow.cyclesChernCap ℂ Nsch β) := h2.symm
        rw [h3]
        simp
      rw [LinearMap.baseChange_tmul]
      apply ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left n).choose.toIntLinearEquiv.lTensor ℚ).injective
      change (LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ Z.left n).choose.toAddMonoidHom.toIntLinearMap)
          (rationalChowReindex (by omega : n + 1 - 1 = n)
            (firstChernChowOperation (schemeOverStack Z) hZ (stackFiniteLocallyFree_toEtale B) (n + 1)
              (schemeRationalChow Z (n + 1) ((1 : ℚ) ⊗ₜ[ℤ] y)))) =
        (LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ Z.left n).choose.toAddMonoidHom.toIntLinearMap)
          (schemeRationalChow Z n ((1 : ℚ) ⊗ₜ[ℤ]
            ((Stacks.Chow.firstChernClassCapChow C₀ n Z.hom Nsch).toIntLinearMap y)))
      rw [hmain, hSRC, LinearMap.lTensor_tmul]
      simp [hcap]
    induction w using TensorProduct.inductionOn with
    | tmul q y =>
      have hq : q ⊗ₜ[ℤ] y = q • ((1 : ℚ) ⊗ₜ[ℤ] y) := by
        rw [TensorProduct.smul_tmul']
        simp
      rw [hq]
      simp only [map_smul]
      exact congrArg (q • ·) (hpure y)
    | add x y hx hy => simp [map_add, hx, hy]
  simpa using key ((schemeRationalChow Z (n + 1)).symm x)


/-- A finite locally free sheaf of rank one everywhere is invertible in both senses. -/
theorem invertible_and_stacksInvertible_of_rank_one {A : Scheme.{0}}
    (L : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf A) (hL : ∀ t, L.rank t = 1) :
    SheafOfModules.isInvertible A L.obj ∧
      Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible A.sheaf.obj
        A.ringCatSheaf.property L.obj := by
  have h1 : SheafOfModules.isInvertible A L.obj :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one L).2 hL
  exact ⟨h1, HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible L.obj h1⟩


end HodgeAtoms.Stack

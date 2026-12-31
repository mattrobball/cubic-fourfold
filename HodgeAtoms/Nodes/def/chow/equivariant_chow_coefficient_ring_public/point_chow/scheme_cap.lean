module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.Transport
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.BivariantChernCap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.«def».first_chern_cap_operator

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- On an isomorphic scheme model the stack first Chern operation on an
integral class is computed by the Stacks Chow cap operator. -/
theorem firstChernChowOperation_schemeStack_invCap {K : Type u} [Field K]
    (Z Y : Over (Spec (.of K))) [IsLocallyNoetherian Z.left]
    [hZft : LocallyOfFiniteType Z.hom] [LocallyOfFiniteType Y.hom]
    (f : Z.left ⟶ Y.left) [IsIso f] (hf : f ≫ Y.hom = Z.hom)
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB : ∀ (x : (StackOver.ofAlgSpace
        (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale B)]
    (N : Z.left.Modules) [SheafOfModules.isInvertible Z.left N]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible Z.left.sheaf.obj Z.left.ringCatSheaf.property N]
    (M : Y.left.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible Y.left.sheaf.obj Y.left.ringCatSheaf.property M]
    (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ N)
    (eN : N ≅ (Scheme.Modules.pullback f).obj M) (d : ℤ) :
    let : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
    have : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
    let C := Stacks.Chow.fieldChowSituation K
    let E := fun i => (exists_addEquiv_chowGroup_schemeStack K Z.left i).choose.trans
      ((tauCeti_chowEquiv Z.hom i).trans (Stacks.Chow.chowGroupEquivOfIso C Z.hom Y.hom f hf i))
    ∀ x : Stacks.Chow.chowGroup C Y.hom (d + 1),
      rationalChowReindex (by omega : d + 1 - 1 = d)
        (firstChernChowOperation (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ
          (stackFiniteLocallyFree_toEtale B) (d + 1) ((1 : ℚ) ⊗ₜ[ℤ] (E (d + 1)).symm x)) =
        (1 : ℚ) ⊗ₜ[ℤ] (E d).symm ((Stacks.Chow.invCap C Y.hom M).capOnChow C Y.hom d x) := by
  let : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  have : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
  dsimp only
  intro x
  let C := Stacks.Chow.fieldChowSituation K
  let S := fun i => (exists_addEquiv_chowGroup_schemeStack K Z.left i).choose
  let T := fun i => (tauCeti_chowEquiv Z.hom i).trans
    (Stacks.Chow.chowGroupEquivOfIso C Z.hom Y.hom f hf i)
  obtain ⟨a, rfl⟩ := (T (d + 1)).surjective x
  obtain ⟨β, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective a
  let y := TauCeti.AlgebraicGeometry.Chow.cycleClass β
  have hc : (Stacks.Chow.invCap C Y.hom M).capOnChow C Y.hom d (T (d + 1) y) =
      T d (HodgeAtoms.Chow.cyclesChernCap K N β) := by
    rw [← HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
    dsimp only [T, AddEquiv.trans_apply]
    have hy : tauCeti_chowEquiv Z.hom d (HodgeAtoms.Chow.ChowGroup.chernCap K N y) =
        (Stacks.Chow.invCap C Z.hom N).capOnChow C Z.hom d (tauCeti_chowEquiv Z.hom (d+1) y) :=
      HodgeAtoms.tauCeti_chowEquiv_chernCap_eq_capOnChow (k := K) N d y
    exact (Stacks.Chow.GenuineChern.chowPushforwardOfIso_invCap (C := C)
      Z.hom Y.hom f hf M N eN d (tauCeti_chowEquiv Z.hom (d+1) y)).symm.trans
      (congrArg (Stacks.Chow.chowGroupEquivOfIso C Z.hom Y.hom f hf d) hy.symm)
  have cancel (i : ℤ) (v : TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left i) :
      ((S i).trans (T i)).symm (T i v) = (S i).symm v := by
    change (S i).symm ((T i).symm (T i v)) = _
    rw [AddEquiv.symm_apply_apply]
  rw [hc, cancel, cancel]
  have ht (i : ℤ) (v : TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left i) :
      LinearMap.lTensor ℚ (S i).toAddMonoidHom.toIntLinearMap
        ((1 : ℚ) ⊗ₜ[ℤ] (S i).symm v) = (1 : ℚ) ⊗ₜ[ℤ] v := by
    rw [LinearMap.lTensor_tmul]
    exact congrArg (fun w => (1 : ℚ) ⊗ₜ[ℤ] w) ((S i).apply_symm_apply v)
  apply ((S d).toIntLinearEquiv.lTensor ℚ).injective
  exact (firstChernChowOperation_schemeStack Z hZ B hB N e d β _ (ht (d + 1) y)).trans
    (ht d _).symm

end HodgeAtoms.Stack

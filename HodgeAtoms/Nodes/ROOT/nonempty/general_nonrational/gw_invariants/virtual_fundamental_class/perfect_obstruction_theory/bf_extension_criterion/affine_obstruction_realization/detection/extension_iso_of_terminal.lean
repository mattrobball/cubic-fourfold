module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_iso
public import StacksFrontier.Deformation.AlgebraExtension.InducedKernelMap
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
open Stacks.Deformation (AlgebraExtension)

set_option backward.isDefEq.respectTransparency false in
theorem affineObstruction_extension_iso_of_terminal
    {U : Scheme.{u}} [IsAffine U]
    {A : Sheaf (etaleTopology (schemeStack U).toSchPseudofunctor) CommRingCat.{u+1}}
    {a : A ⟶ structureSheafCommRing (schemeStack U).toSchPseudofunctor}
    {M N : SheafOfModules.{u+1} (O(U))}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (P : AlgebraExtension.{u+1,u+1,u+1} a M) (Q : AlgebraExtension.{u+1,u+1,u+1} a N)
    (t : P.extension ⟶ Q.extension) (ht : t ≫ Q.reduction = P.reduction)
    (ha : P.algebraMap ≫ t = Q.algebraMap)
    (hb : Function.Bijective (t.hom.app (op (I(U)))).hom) :
    IsIso t := by
  let T := op (I(U))
  let f := AlgebraExtension.inducedKernelMap.{u+1,u+1,u+1} P Q t ht
  let g := AlgebraExtension.mapAlongInducedKernelMap.{u+1,u+1,u+1} P Q t ht ha
  have h : Function.Bijective (f.val.app T) := by
    constructor
    · intro x y hxy
      apply P.incl_injective (U := T)
      apply hb.1
      exact (g.kernel_comm T x).trans
        ((congrArg (fun z => Q.incl (U := T) z) hxy).trans (g.kernel_comm T y).symm)
    · intro y
      obtain ⟨b, hb⟩ := hb.2 (Q.incl (U := T) y)
      have hr : P.reduction.hom.app T b = 0 := by
        rw [← g.reduction_apply (U := T) b]
        exact (congrArg (fun z => Q.reduction.hom.app T z) hb).trans (Q.reduction_incl y)
      obtain ⟨x, rfl⟩ := P.exists_incl (U := T) b hr
      exact ⟨x, Q.incl_injective ((g.kernel_comm T x).symm.trans hb)⟩
  let F := SheafOfModules.restrictScalars.{u+1} (structureSheafComparison (schemeStack U)).inv ⋙
    SheafOfModules.evaluation (structureSheaf (schemeStack U).toSchPseudofunctor) T
  let e : F.obj M ≅ F.obj N := (LinearEquiv.ofBijective (F.map f).hom h).toModuleIso
  obtain ⟨i, hi, -⟩ := (affineObstruction_terminal_iso hM hN).2 e
  have he : i.hom = f := (affineObstruction_terminal_iso hM hN).1 N hi
  have hbij (Z) : Function.Bijective (f.val.app Z) := by
    rw [← he]
    exact ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation (O(U)) Z).map i.hom)
  exact (Sheaf.isLocallyBijective_iff_isIso t).1
    ⟨(Sheaf.isLocallyInjective_iff_injective t).2 (g.injective_app fun Z => (hbij Z).1),
      g.isLocallySurjective fun Z => (hbij Z).2⟩

end HodgeAtoms.Stack

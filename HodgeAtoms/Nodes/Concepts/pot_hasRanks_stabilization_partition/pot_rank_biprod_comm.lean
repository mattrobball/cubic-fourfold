module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Local frames of constant ranks `r` and `s` on modules `A` and `M` give frames of constant
rank `r + s` on the biproduct `A ⊞ M`. -/
theorem pot_rank_biprod_comm
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u + 1}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify J AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasPullbacks C]
    {R : Sheaf J RingCat.{u + 1}} {A M : SheafOfModules.{u + 1} R} {r s : ℕ}
    (qA : A.LocalGeneratorsData.{u + 1}) (hqA : qA.IsLocallyFreeData)
    (hrA : ∀ i, Nonempty ((qA.generators i).I ≃ Fin r))
    (qM : M.LocalGeneratorsData.{u + 1}) (hqM : qM.IsLocallyFreeData)
    (hrM : ∀ i, Nonempty ((qM.generators i).I ≃ Fin s)) :
    ∃ q : (A ⊞ M).LocalGeneratorsData.{u + 1}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin (r + s)) := by
  haveI : qA.IsLocallyFreeData := hqA
  haveI : qM.IsLocallyFreeData := hqM
  let rcom := qA.coversTop.commonRefinement qM.coversTop
  refine ⟨qA.biprod qM, inferInstance, ?_⟩
  intro i
  let i' : rcom.I := i
  have hleft : ((qA.generators (rcom.leftIndex i')).restrict (rcom.left i')).I
      = (qA.generators (rcom.leftIndex i')).I :=
    SheafOfModules.GeneratingSections.restrict_I
      (R := R) (M := A) (X := qA.X (rcom.leftIndex i')) (Y := rcom.X i')
      (G := qA.generators (rcom.leftIndex i')) (f := rcom.left i')
  have hright : ((qM.generators (rcom.rightIndex i')).restrict (rcom.right i')).I
      = (qM.generators (rcom.rightIndex i')).I :=
    SheafOfModules.GeneratingSections.restrict_I
      (R := R) (M := M) (X := qM.X (rcom.rightIndex i')) (Y := rcom.X i')
      (G := qM.generators (rcom.rightIndex i')) (f := rcom.right i')
  have hgen : ((qA.biprod qM).generators i').I =
      ((qA.generators (rcom.leftIndex i')).I ⊕ (qM.generators (rcom.rightIndex i')).I) := by
    change (SheafOfModules.GeneratingSections.equivOfIso
      (SheafOfModules.overBiprodIso A M (rcom.X i')).symm
      (((qA.generators (rcom.leftIndex i')).restrict (rcom.left i')).biprod
        ((qM.generators (rcom.rightIndex i')).restrict (rcom.right i')))).I = _
    rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I]
    rw [SheafOfModules.GeneratingSections.biprod_I]
    rw [hleft, hright]
  have hcast : ((qA.biprod qM).generators i).I = ((qA.biprod qM).generators i').I := rfl
  refine ⟨(Equiv.cast (hcast.trans hgen)).trans ?_⟩
  exact (Equiv.sumCongr (hrA (rcom.leftIndex i')).some (hrM (rcom.rightIndex i')).some).trans
    finSumFinEquiv

end HodgeAtoms.Stack

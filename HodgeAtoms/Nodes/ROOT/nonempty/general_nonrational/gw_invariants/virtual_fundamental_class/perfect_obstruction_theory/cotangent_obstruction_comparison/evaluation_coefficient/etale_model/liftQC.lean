module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentCartesian
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.QuasiIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_qc_of_cartesian_affine_opens
/-!
# Zariski models of étale realizations
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans ChangeOfRings

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- The sheafification unit of a native lifted presheaf is invertible. -/
theorem nativeZariskiLift_unit_isIso (P : Scheme.{u}) (N : P.Modules) :
    let R := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
    let P₀ := (nativeZariskiPresheafLift P).obj N
    IsIso ((PresheafOfModules.sheafificationAdjunction.{u + 1}
        (𝟙 (ringCatSheaf R).obj)).unit.app P₀) := by
  intro R P₀
  have h2 : IsIso ((PresheafOfModules.toPresheaf _).map (
      (PresheafOfModules.sheafificationAdjunction.{u + 1}
        (𝟙 (ringCatSheaf R).obj)).unit.app P₀)) := by
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact CategoryTheory.isIso_toSheafify _ (nativeZariskiPresheafLift_isSheaf P N)
  have := h2
  have := Stacks.PresheafOfModules.reflectsIsomorphisms_toPresheaf
    (R := (ringCatSheaf R).obj)
  exact Stacks.PresheafOfModules.reflectsIsomorphisms_toPresheaf.reflects _

/-- Native Zariski lifting preserves quasi-coherence on a scheme. -/
theorem nativeZariskiLift_qc_of_qc (P : Scheme.{u}) (N : P.Modules) (hN : N.IsQuasicoherent) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)
      ((nativeZariskiModuleLift P).obj N) := by
  classical
  set R := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1 with hR
  set M' := (nativeZariskiModuleLift P).obj N with hM'
  apply zariskiLiftedQcOfCartesianAffineOpens P M'
  set P₀ := (nativeZariskiPresheafLift P).obj N with hP₀
  intro V V' hV hV' hle
  have : N.IsQuasicoherent := hN
  set f := (AsSmall.equiv.functor.map (homOfLE hle)).op with hf
  set g := (homOfLE hle).op with hg
  have heg : AsSmall.equiv.inverse.op.map f = g := rfl
  -- The scheme-level base-change comparison is an isomorphism (qc of `N`).
  have hres : IsIso (Stacks.PresheafOfModules.restrictionBaseChange
      (R := P.presheaf) N.val g) :=
    Stacks.AlgebraicGeometry.CartesianQuasicoherent.isIso_restrictionBaseChange_of_isQuasicoherent
      (F := N) hV' hV hle
  have hunitP := nativeZariskiLift_unit_isIso P N
  have ηtot : P₀ ≅ M'.val := by
    have := hunitP
    exact (asIso ((PresheafOfModules.sheafificationAdjunction.{u + 1}
        (𝟙 (ringCatSheaf R).obj)).unit.app P₀)).trans
      ((Stacks.PresheafOfModules.restrictScalarsId (R := (ringCatSheaf R).obj)).app M'.val)
  let _ := Stacks.AlgebraicGeometry.QuasicoherentBaseChange.algebraOfLE P hle
  let _ := Stacks.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE N hle
  have := Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isScalarTowerOfLE N hle
  -- The cartesian comparison of the presheaf lift is an isomorphism.
  have hcore : IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
      (R := R.obj) P₀ f) := by
    set Esys := (TensorProduct.AlgebraTensorModule.uliftEquiv.{u, u, u, u, u + 1, u + 1, u + 1, u + 1}
        (R := ↥(P.presheaf.obj (op V)))
        (A := ↥(P.presheaf.obj (op V')))
        (M := ↥(P.presheaf.obj (op V')))
        (N := ↥(N.val.obj (op V)))).symm with hEsys
    have hdown : ∀ z w, (Esys (z + w)).down = (Esys z).down + (Esys w).down := by
      intro z w
      rw [hEsys, map_add]
      rfl
    have hfg : ⇑(Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0} (R := R.obj) P₀ f) =
        (fun z => ULift.up (⇑(Stacks.PresheafOfModules.restrictionBaseChange (R := P.presheaf)
          N.val g) (Esys z).down)) := by
      funext z
      induction z using TensorProduct.inductionOn with
      | tmul a x =>
          obtain ⟨y⟩ := x
          rfl
      | add z w hz hw =>
          rw [map_add, hz, hw, hdown z w, map_add]
          rfl
    have h1 : Function.Bijective (fun z => (Esys z).down) := by
      show Function.Bijective (ULift.down ∘ Esys)
      exact ULift.down_bijective.comp (LinearEquiv.bijective Esys)
    have h2 : Function.Bijective (fun w => ULift.up
        (⇑(Stacks.PresheafOfModules.restrictionBaseChange N.val g) w)) :=
      ULift.up_bijective.comp ((ConcreteCategory.isIso_iff_bijective _).1 hres)
    have hbijG : Function.Bijective
        (fun z => ULift.up (⇑(Stacks.PresheafOfModules.restrictionBaseChange N.val g) (Esys z).down)) :=
      h2.comp h1
    have hbij : Function.Bijective ⇑(Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
      (R := R.obj) P₀ f) := by
      rw [hfg]; exact hbijG
    exact (ConcreteCategory.isIso_iff_bijective _).2 hbij
  have heX : ∀ Z, IsIso (ηtot.hom.app Z) := fun Z =>
    ((PresheafOfModules.evaluation (ringCatSheaf R).obj Z).mapIso ηtot).isIso_hom
  have hsq := Stacks.PresheafOfModules.restrictionBaseChange_naturality.{u + 1, u + 1, u + 1, 0} (R := R.obj) ηtot.hom f
  have hA : IsIso ((ModuleCat.extendScalars ((R.obj).map f).hom).map
      (ηtot.hom.app (op (AsSmall.equiv.functor.obj V)))) :=
    inferInstance
  have hc : IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
      (R := R.obj) P₀ f ≫ ηtot.hom.app (op (AsSmall.equiv.functor.obj V'))) := by
    have := heX (op (AsSmall.equiv.functor.obj V'))
    exact inferInstance
  have hcomp : IsIso ((ModuleCat.extendScalars ((R.obj).map f).hom).map
      (ηtot.hom.app (op (AsSmall.equiv.functor.obj V))) ≫
      Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
        (R := R.obj) M'.val f) := by
    rw [hsq]
    exact hc
  have := hA
  have := hcomp
  exact IsIso.of_isIso_comp_left
    ((ModuleCat.extendScalars ((R.obj).map f).hom).map
      (ηtot.hom.app (op (AsSmall.equiv.functor.obj V))))
    (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
      (R := R.obj) M'.val f)

end HodgeAtoms.Stack

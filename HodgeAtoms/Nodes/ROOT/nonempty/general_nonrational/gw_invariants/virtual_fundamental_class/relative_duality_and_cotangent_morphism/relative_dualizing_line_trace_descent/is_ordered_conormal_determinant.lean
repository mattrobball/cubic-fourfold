module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Dual
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The conormal determinant frame on an affine quotient is dual to the
ordered ideal generators, viewed in the original conormal sheaf. -/
@[blueprint "is_ordered_conormal_determinant"]
noncomputable def IsOrderedConormalDeterminant
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of (A ⧸ I))
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let E : Scheme.Modules _ := i.conormal.obj
    ∀ (k : Y ⟶ C) (_ : IsPullback k q i a)
      (_ : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A I))
      (_ : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj E) ≅
        𝟙_ Y.Modules), Prop := by
  intro I X Y q E k sq eI eC
  let v : (pullback q).obj ((pullback a).obj i.ker.sheaf) ≅ (pullback k).obj E :=
    (pullbackComp q a).app _ ≪≫ (pullbackCongr sq.w.symm).app _ ≪≫
      ((pullbackComp k i).app _).symm ≪≫
      (pullback k).mapIso i.conormalObjIsoPullbackKer.symm
  let F := tilde.functor (CommRingCat.of A)
  let unitX := SheafOfModules.unit X.ringCatSheaf
  let u : tilde (ModuleCat.of A A) ≅ unitX := tildeSelf
  let mk (j : Fin c) : unitX ⟶ (pullback a).obj i.ker.sheaf :=
    let rI : I := ⟨r j, by
      change r j ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
      rw [koszulSequenceIdeal_eq_functionalRange]
      exact Ideal.subset_span (by simp [List.mem_ofFn])⟩
    u.inv ≫ F.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A I rI)) ≫ eI.inv
  let s (j : Fin c) : ((pullback k).obj E).val.obj (op ⊤) :=
    let m := (pullbackObjUnitIso q).inv ≫ (pullback q).map (mk j) ≫ v.hom
    m.val.app (op ⊤) (1 : Γ(Y, ⊤))
  let N := (pullback k).obj E
  let unit := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
    ((PresheafOfModulesOfCommRing.exteriorPower c).obj N.val)
  let V := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) N.val (op ⊤)
  let w := (SheafOfModules.exteriorPowerIso c N).inv.val.app (op ⊤)
    (unit.app (op ⊤) (ModuleCat.exteriorPower.mk (M := V) (n := c) s))
  let cmp := (pullbackExteriorPowerComparison k c).app E
  exact eI.hom ≫ F.map (ModuleCat.ofHom (Submodule.subtype I)) ≫ u.hom =
      (pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom ∧
    (eC.inv ≫ cmp).val.app (op ⊤) (1 : Γ(Y, ⊤)) = w

end HodgeAtoms

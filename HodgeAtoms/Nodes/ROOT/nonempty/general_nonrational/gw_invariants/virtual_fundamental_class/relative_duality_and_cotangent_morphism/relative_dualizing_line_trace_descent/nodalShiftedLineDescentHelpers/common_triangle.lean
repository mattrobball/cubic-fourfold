module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.transitionPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.transitionPullback.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "DM[" T "]" => schemeStack_isDeligneMumford T
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

private def nodalSectionComparison {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U : NodalSchemeChart f)
    {T C : Scheme.{u}} (p : C ⟶ T) (σ : T ⟶ C) (k : T ⟶ U.curve) (a : C ⟶ U.curve)
    (sq : IsPullback a p U.family (k ≫ U.family)) (h : σ ≫ a = k) :
    letI := U.prestable
    letI := PrestableFamily.of_isPullback sq
    (etalePullback DM[U.curve] DM[T] (schemeStackMap k)).obj U.etaleLine ≅
      (etalePullback DM[C] DM[T] (schemeStackMap σ)).obj (schemeNodalEtaleLine p) :=
  let c : Cell(schemeStack T, schemeStack U.curve;
      schemeStackMap k, (schemeStackMap σ).vcomp (schemeStackMap a)) :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack T).toSchPseudofunctor)
      (G := (schemeStack U.curve).toSchPseudofunctor))
      _ _ ((schemeStackMap_comp_eq σ a).symm.trans (congrArg schemeStackMap h)).symm
  (etalePullbackCell DM[U.curve] DM[C] DM[T] (schemeStackMap a)
    (schemeStackMap σ) c).app U.etaleLine ≪≫
    (etalePullback DM[C] DM[T] (schemeStackMap σ)).mapIso
      (schemeNodalEtaleLineBaseChangeIso U.prestable sq)

private theorem transitionOfCommonPullback_factor {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V : NodalSchemeChart f}
    {T : Scheme.{u}} {k : T ⟶ U.curve} {l : T ⟶ V.curve}
    (D : NodalCommonPullbackData U V T k l) :
    (transitionOfCommonPullback D).hom ≫
      (nodalSectionComparison V D.proj D.sect l D.toV D.sqV D.sect_toV).hom =
      (nodalSectionComparison U D.proj D.sect k D.toU D.sqU D.sect_toU).hom := by
  rw [transitionOfCommonPullback_def]
  dsimp only [nodalSectionComparison, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_hom, Iso.app_inv, Iso.app_hom]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id, Category.comp_id] <;> rfl

/-- Cancellation on a common curve with a single section. -/
theorem transitionOfCommonPullback_triangle {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {U V W : NodalSchemeChart f}
    {T : Scheme.{u}} {k : T ⟶ U.curve} {l : T ⟶ V.curve} {r : T ⟶ W.curve}
    (D : NodalCommonPullbackData U V T k l)
    (w : D.curve ⟶ W.curve) (sq : IsPullback w D.proj W.family (r ≫ W.family))
    (sw : D.sect ≫ w = r) :
    let B : NodalCommonPullbackData V W T l r :=
      ⟨D.curve, D.proj, D.toV, w, D.sqV, sq, D.sect, D.sect_toV, sw, D.sect_proj⟩
    let C : NodalCommonPullbackData U W T k r :=
      ⟨D.curve, D.proj, D.toU, w, D.sqU, sq, D.sect, D.sect_toU, sw, D.sect_proj⟩
    (transitionOfCommonPullback D).hom ≫ (transitionOfCommonPullback B).hom =
      (transitionOfCommonPullback C).hom := by
  intro B C
  apply (cancel_mono (nodalSectionComparison W D.proj D.sect r w sq sw).hom).mp
  rw [Category.assoc]
  have hb := transitionOfCommonPullback_factor B
  have hc := transitionOfCommonPullback_factor C
  dsimp only [B, C] at hb hc
  rw [hb, hc]
  exact transitionOfCommonPullback_factor D
end HodgeAtoms

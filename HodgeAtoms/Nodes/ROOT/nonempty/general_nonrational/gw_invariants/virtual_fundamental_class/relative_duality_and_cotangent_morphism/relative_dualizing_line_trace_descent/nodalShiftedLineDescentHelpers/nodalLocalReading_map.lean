module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTestRestrictCell

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineAtTest_compat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTestRestrictCell.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


theorem nodalLocalReading_map {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {τ : NodalLineTransitions f} (A : NodalLineAtlas hX τ)
    (U : NodalSchemeChart f) {T : Scheme.{u}} (k : T ⟶ U.curve)
    (V : NodalSchemeChart f) (ha : IsAffine V.base)
    (he : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
    (l : T ⟶ V.curve) (e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
      (schemeStackMap l).vcomp V.toCurve))
    (ψ : (P(E[schemeStackMap k, DM[U.curve], DM[T]])).obj
        ((P(E[U.toCurve,hX,DM[U.curve]])).obj A.line) ≅
      (P(E[schemeStackMap k, DM[U.curve], DM[T]])).obj U.etaleLine)
    (hψ : (etaleModuleCompIso U.toCurve (schemeStackMap k) hX DM[U.curve] DM[T]).hom.app A.line ≫
        ψ.hom ≫ (τ.trans U V T k l e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app A.line ≫ nodalLineAtTest hX A.line V (A.iso V ha he) l)
    (Z : Scheme.{u}) (q : Z ⟶ T) :
    let C := etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq q k)) DM[U.curve] DM[Z] ≪≫
      etaleModuleCompIso (schemeStackMap k) (schemeStackMap q) DM[U.curve] DM[T] DM[Z]
    let γ := C.app ((P(E[U.toCurve,hX,DM[U.curve]])).obj A.line) ≪≫
      (P(E[schemeStackMap q,DM[T],DM[Z]])).mapIso ψ ≪≫ (C.app U.etaleLine).symm
    (etaleModuleCompIso U.toCurve (schemeStackMap (q ≫ k)) hX DM[U.curve] DM[Z]).hom.app A.line ≫
        γ.hom ≫ (τ.trans U V Z (q ≫ k) (q ≫ l) (nodalTestRestrictCell U V q k l e)).hom =
      (etaleModuleTwoIso (nodalTestRestrictCell U V q k l e) hX DM[Z]).hom.app A.line ≫ nodalLineAtTest hX A.line V (A.iso V ha he) (q ≫ l) := by
  intro C γ
  let μ := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
    (F := (schemeStack Z).toSchPseudofunctor) (G := (schemeStack V.curve).toSchPseudofunctor))
    _ _ (schemeStackMap_comp_eq q l)
  let D := etaleModuleTwoIso μ DM[V.curve] DM[Z] ≪≫
    etaleModuleCompIso (schemeStackMap l) (schemeStackMap q) DM[V.curve] DM[T] DM[Z]
  have hr := nodalLineAtTest_twoIso_comp_square hX A.line U V (A.iso V ha he) T k l e q
  have hp := nodalLineAtTest_comp_square hX A.line U q k
  dsimp only at hr hp
  apply (cancel_mono (D.app V.etaleLine).hom).mp
  erw [hr, ← hψ]
  have hn : (τ.trans U V Z (q ≫ k) (q ≫ l) (nodalTestRestrictCell U V q k l e)).hom =
      C.hom.app U.etaleLine ≫
      (P(E[schemeStackMap q,DM[T],DM[Z]])).map (τ.trans U V T k l e).hom ≫
      D.inv.app V.etaleLine := by
    rw [nodalTestRestrictCell_def, τ.naturality]
  rw [hn]
  simp only [γ, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app]
  erw [Category.comp_id, ← Category.assoc, hp]
  simp only [NatTrans.comp_app, Category.assoc]

end HodgeAtoms

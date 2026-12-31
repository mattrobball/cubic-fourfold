module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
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


variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

theorem nodalLineAtTest_def (hX : IsDeligneMumford X) (L : Mod[X]) (U : NodalSchemeChart f)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj L ≅ U.etaleLine)
    {T : Scheme.{u}} (k : T ⟶ U.curve) :
    nodalLineAtTest hX L U b k =
  (etaleModuleCompIso U.toCurve (schemeStackMap k) hX DM[U.curve] DM[T]).hom.app L ≫
    (P(E[schemeStackMap k,DM[U.curve],DM[T]])).map b.hom := by rfl

/-- The defining testwise comparison equation for agreement with the atlas. -/
alias nodalChartAgrees_def := nodalChartAgrees.eq_def


set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

private theorem nodalTestTwoIso_comp {Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {a b c : StackInGroupoids.Hom Y X}
    (e : Cell(Y, X; a,b)) (d : Cell(Y, X; b,c)) :
    etaleModuleTwoIso (e ≪≫ d) hX hY =
      etaleModuleTwoIso e hX hY ≪≫ etaleModuleTwoIso d hX hY := by
  have H := etalePullbackTwoIso_trans hX hY e d
  rw [etalePullbackTwoIso_eq, etalePullbackTwoIso_eq, etalePullbackTwoIso_eq] at H
  rw [etaleModuleTwoIso_eq, etaleModuleTwoIso_eq, etaleModuleTwoIso_eq]
  exact H

theorem nodalChartTest_local {hX : IsDeligneMumford X} {τ : NodalLineTransitions f}
    (A : NodalLineAtlas hX τ) (U V : NodalSchemeChart f)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj A.line ≅ U.etaleLine)
    (b' : (P(E[V.toCurve,hX,DM[V.curve]])).obj A.line ≅ V.etaleLine)
    (hb : nodalChartAgrees A U b) (hb' : nodalChartAgrees A V b')
    {T : Scheme.{u}} (k : T ⟶ U.curve) (l : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve, (schemeStackMap l).vcomp V.toCurve))
    (W : NodalSchemeChart f) (ha : IsAffine W.base) (he : IsRepresentableWith (HoldsViaSome @Etale) W.toBase)
    (m : T ⟶ W.curve) (d : Cell(schemeStack T, X; (schemeStackMap l).vcomp V.toCurve,
      (schemeStackMap m).vcomp W.toCurve)) :
    nodalLineAtTest hX A.line U b k ≫ (τ.trans U V T k l e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app A.line ≫ nodalLineAtTest hX A.line V b' l := by
  have hcomp := nodalTestTwoIso_comp (Y := schemeStack T) hX DM[T] e d
  have hu := hb W ha he T k m (e ≪≫ d)
  have hv := hb' W ha he T l m d
  apply (cancel_mono (τ.trans V W T l m d).hom).mp
  rw [Category.assoc, τ.comp, hu, Category.assoc, hv, hcomp, Iso.trans_hom,
    NatTrans.comp_app, Category.assoc]

theorem nodalLocalReading_iff {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {τ : NodalLineTransitions f} (A : NodalLineAtlas hX τ)
    (U : NodalSchemeChart f) {T : Scheme.{u}} (k : T ⟶ U.curve)
    (V : NodalSchemeChart f) (ha : IsAffine V.base)
    (he : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
    (l : T ⟶ V.curve) (e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
      (schemeStackMap l).vcomp V.toCurve))
    (W : NodalSchemeChart f) (ha₂ : IsAffine W.base)
    (he₂ : IsRepresentableWith (HoldsViaSome @Etale) W.toBase)
    (m : T ⟶ W.curve) (d : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
      (schemeStackMap m).vcomp W.toCurve))
    (ψ : (P(E[schemeStackMap k, DM[U.curve], DM[T]])).obj
        ((P(E[U.toCurve,hX,DM[U.curve]])).obj A.line) ≅
      (P(E[schemeStackMap k, DM[U.curve], DM[T]])).obj U.etaleLine)
    (hψ : (etaleModuleCompIso U.toCurve (schemeStackMap k) hX DM[U.curve] DM[T]).hom.app A.line ≫
        ψ.hom ≫ (τ.trans U V T k l e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app A.line ≫ nodalLineAtTest hX A.line V (A.iso V ha he) l)
    (a : (P(E[schemeStackMap k, DM[U.curve], DM[T]])).obj
        ((P(E[U.toCurve,hX,DM[U.curve]])).obj A.line) ⟶
      (P(E[schemeStackMap k, DM[U.curve], DM[T]])).obj U.etaleLine) :
    a = ψ.hom ↔
      (etaleModuleCompIso U.toCurve (schemeStackMap k) hX DM[U.curve] DM[T]).hom.app A.line ≫
        a ≫ (τ.trans U W T k m d).hom =
      (etaleModuleTwoIso d hX DM[T]).hom.app A.line ≫ nodalLineAtTest hX A.line W (A.iso W ha₂ he₂) m := by
  let z := e.symm ≪≫ d
  have hz : e ≪≫ z = d := by
    apply Iso.ext
    simp only [z, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have hc := τ.comp U V W T k l m e z
  have ht := nodalTestTwoIso_comp (Y := schemeStack T) hX DM[T] e z
  rw [hz] at hc ht
  have hv := A.compat V W ha he ha₂ he₂ T l m z
  have h₀ := congrArg (· ≫ (τ.trans V W T l m z).hom) hψ
  simp only [Category.assoc, hc, hv] at h₀
  rw [ht, Iso.trans_hom, NatTrans.comp_app, Category.assoc, ← h₀]
  simp only [cancel_epi, cancel_mono]

theorem nodalChartAgrees_intro {hX : IsDeligneMumford X} {τ : NodalLineTransitions f}
    (A : NodalLineAtlas hX τ) (U : NodalSchemeChart f)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj A.line ≅ U.etaleLine)
    (h :
  ∀ (V : NodalSchemeChart f) (hv : IsAffine V.base)
    (ev : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) (d : IsDeligneMumford (schemeStack T)),
    nodalLineAtTest hX A.line U b k_U ≫ (τ.trans U V T k_U k_V e).hom =
      (etaleModuleTwoIso e hX d).hom.app A.line ≫ nodalLineAtTest hX A.line V (A.iso V hv ev) k_V) : nodalChartAgrees A U b := by
  intro V hv ev T k l e
  apply h V hv ev T k l e

end HodgeAtoms

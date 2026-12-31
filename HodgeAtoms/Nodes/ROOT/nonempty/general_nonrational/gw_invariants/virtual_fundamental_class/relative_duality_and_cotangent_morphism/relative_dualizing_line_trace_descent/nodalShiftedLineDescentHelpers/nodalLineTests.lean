module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalChartRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleLine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso.api
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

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

/-- Transition isomorphisms on scheme tests of two charts, with pullback,
cocycle and refinement compatibility. -/
structure NodalLineTransitions (f : StackInGroupoids.Hom X S) where
  trans (U V : NodalSchemeChart f)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    (P(E[schemeStackMap k_U, DM[U.curve], DM[T]])).obj U.etaleLine ≅
      (P(E[schemeStackMap k_V, DM[V.curve], DM[T]])).obj V.etaleLine
  identity (U : NodalSchemeChart f)
    (T : Scheme.{u}) (k : T ⟶ U.curve) :
    (trans U U T k k (Iso.refl _)).hom = 𝟙 _
  comp (U V W : NodalSchemeChart f)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve) (k_W : T ⟶ W.curve)
    (e_UV : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    (e_VW : Cell(schemeStack T, X; (schemeStackMap k_V).vcomp V.toCurve,
      (schemeStackMap k_W).vcomp W.toCurve)) :
    (trans U V T k_U k_V e_UV).hom ≫
        (trans V W T k_V k_W e_VW).hom =
      (trans U W T k_U k_W (e_UV ≪≫ e_VW)).hom
  naturality (U V : NodalSchemeChart f)
    {T T' : Scheme.{u}} (h : T' ⟶ T) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    let hcellU : Cell(schemeStack T', schemeStack U.curve;
        schemeStackMap (h ≫ k_U), (schemeStackMap h).vcomp (schemeStackMap k_U)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack U.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_U)
    let hcellV : Cell(schemeStack T', schemeStack V.curve;
        schemeStackMap (h ≫ k_V), (schemeStackMap h).vcomp (schemeStackMap k_V)) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T').toSchPseudofunctor)
        (G := (schemeStack V.curve).toSchPseudofunctor))
        _ _ (schemeStackMap_comp_eq h k_V)
    (trans U V T' (h ≫ k_U) (h ≫ k_V)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcellU U.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_U) U.toCurve ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) e ≪≫
          (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_V) V.toCurve).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcellV.symm V.toCurve)).hom =
      (etaleModuleTwoIso hcellU DM[U.curve] DM[T'] ≪≫
          etaleModuleCompIso (schemeStackMap k_U) (schemeStackMap h) DM[U.curve] DM[T] DM[T']).hom.app U.etaleLine ≫
        (P(E[schemeStackMap h, DM[T], DM[T']])).map
          (trans U V T k_U k_V e).hom ≫
        ((etaleModuleTwoIso hcellV DM[V.curve] DM[T'] ≪≫
          etaleModuleCompIso (schemeStackMap k_V) (schemeStackMap h) DM[V.curve] DM[T] DM[T']).inv.app V.etaleLine)
  refinement {U V : NodalSchemeChart f}
    (r : NodalChartRefinement U V) :
    let e_r : Cell(schemeStack V.curve, X;
        (schemeStackMap r.curveMap).vcomp U.toCurve,
        (schemeStackMap (𝟙 V.curve)).vcomp V.toCurve) :=
      r.curveCell ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) V.toCurve).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack V.curve).toSchPseudofunctor)
            (G := (schemeStack V.curve).toSchPseudofunctor))
            _ _ (schemeStackMap_id_eq V.curve).symm) V.toCurve
    (trans U V V.curve r.curveMap (𝟙 V.curve) e_r).hom ≫
        (etaleModuleTwoIso
          (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack V.curve).toSchPseudofunctor)
            (G := (schemeStack V.curve).toSchPseudofunctor))
            _ _ (schemeStackMap_id_eq V.curve)) DM[V.curve] DM[V.curve]).hom.app V.etaleLine ≫
        (etaleModuleIdIso (schemeStack V.curve) DM[V.curve]).hom.app V.etaleLine =
      (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom

/-- Read a chart comparison after pullback to a scheme test. -/
def nodalLineAtTest (hX : IsDeligneMumford X) (L : Mod[X]) (U : NodalSchemeChart f)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj L ≅ U.etaleLine)
    {T : Scheme.{u}} (k : T ⟶ U.curve) :=
  (etaleModuleCompIso U.toCurve (schemeStackMap k) hX DM[U.curve] DM[T]).hom.app L ≫
    (P(E[schemeStackMap k,DM[U.curve],DM[T]])).map b.hom

/-- A module identified with the nodal line on the affine étale charts.
Compatibility is tested after arbitrary scheme pullback. -/
structure NodalLineAtlas (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) where
  line : Mod[X]
  iso (U : NodalSchemeChart f) (ha : IsAffine U.base)
    (he : IsRepresentableWith (HoldsViaSome @Etale) U.toBase) :
    (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine
  compat (U V : NodalSchemeChart f) (hu : IsAffine U.base)
    (eu : IsRepresentableWith (HoldsViaSome @Etale) U.toBase) (hv : IsAffine V.base)
    (ev : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    nodalLineAtTest hX line U (iso U hu eu) k_U ≫ (τ.trans U V T k_U k_V e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app line ≫ nodalLineAtTest hX line V (iso V hv ev) k_V

/-- A comparison on an arbitrary chart agrees on tests with the atlas comparisons. -/
def nodalChartAgrees {hX : IsDeligneMumford X} {τ : NodalLineTransitions f}
    (A : NodalLineAtlas hX τ) (U : NodalSchemeChart f)
    (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj A.line ≅ U.etaleLine) : Prop :=
  ∀ (V : NodalSchemeChart f) (hv : IsAffine V.base)
    (ev : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)),
    nodalLineAtTest hX A.line U b k_U ≫ (τ.trans U V T k_U k_V e).hom =
      (etaleModuleTwoIso e hX DM[T]).hom.app A.line ≫ nodalLineAtTest hX A.line V (A.iso V hv ev) k_V

end HodgeAtoms

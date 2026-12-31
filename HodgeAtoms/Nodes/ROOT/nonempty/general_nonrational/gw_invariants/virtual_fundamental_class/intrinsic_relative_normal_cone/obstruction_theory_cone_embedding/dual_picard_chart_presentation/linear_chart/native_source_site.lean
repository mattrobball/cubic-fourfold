module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.noetherian_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_restricted_dual_arrow_linear

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.realized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison.api
public import TauCeti.CategoryTheory.Sites.Descent.Over

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.big_flat_quotient_total_equivalence_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.atlas_iso

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_model

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_mark

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.yoneda_action

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_shared

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_source_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_source_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_source_mark
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

open CategoryTheory.Limits

namespace HodgeAtoms

open HodgeAtoms.Cones
set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)


set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

open Pseudofunctor.CoGrothendieck (map)

set_option cleanup.letToHave false in
/-- Lift a flat-site comparison for marked functors to the native site. -/
theorem chartNativeSiteTransfer
    {Base W C : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π pX}
    {proj : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor}
    {pW : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (src : PointedContractingA1Action (schemeStack W) (schemeStack C) proj pW)
    {F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{1,2}}
    {D : Type 1} [Category.{1} D] {K : GrothendieckTopology D}
    {J : GrothendieckTopology F.CoGrothendieck}
    (eSite : F.CoGrothendieck ≌ D)
    (hSite : eSite.functor.inducedTopology K = J)
    (O : Sheaf K CommRingCat.{1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2})
    (linearFlat : StructureSheafLinearPicardStack K O P)
    (j : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (u : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (U : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ D)
    (u₂ : map u ⋙ j ≅ U)
    (q : (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (qOver : q ≫ π ≅ proj ≫ u) :
    let Rbase := (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf Base)).obj
    let T := (Pseudofunctor.CoGrothendieck.forget F).op ⋙ Rbase
    ∀ (hR : Presheaf.IsSheaf J T) (rSite : T ≅ eSite.functor.op ⋙ O.obj),
    let Pic := eSite.functor.op.toPseudofunctor.comp P
    let linearPicard := (linearPicard_siteEquivalence eSite hSite ⟨_, hR⟩ O rSite P linearFlat).choose
    ∀ (nativeModel : Z.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck)
      (ca : IntrinsicConeActionComparisonMaps A linearPicard (j ⋙ eSite.inverse) nativeModel),
    let v : (schemeStack C).toSchPseudofunctor.CoGrothendieck := ⟨C, ⟨⟨𝟙 C⟩⟩⟩
    ∀ (w₀ : (schemeStack W).toSchPseudofunctor.obj ⟨op C⟩)
      (_hw₀ : ((map proj).obj v).fiber = w₀) (r₀ : Z.toSchPseudofunctor.obj ⟨op C⟩)
      (ξ : (π.app ⟨op C⟩).toFunctor.obj r₀ ≅ (u.app ⟨op C⟩).toFunctor.obj w₀)
      (_hq : (⟨r₀, w₀, ξ⟩ : (TauCeti.Stack.twoFiberProduct.{1,0} π u).obj ⟨op C⟩) ≅
        ((TauCeti.Stack.twoFiberProduct.lift.{1,0} π u q proj qOver).app ⟨op C⟩).toFunctor.obj v.fiber)
      (y : P.CoGrothendieck) (I : Type*) (g : I → (y.base ⟶ U.obj ⟨C,w₀⟩)),
    let a := nativeModel.functor ⋙ totalStackComparison Pic ⋙ coGrothendieckPrecomp eSite.functor P
    let i := chartNativeProjectionComparison eSite P (map π) j nativeModel.functor ca.projection
    (∀ l, ∃ k : y ≅ a.obj ⟨C,r₀⟩, k.hom.base ≫ i.inv.app ⟨C,r₀⟩ ≫
      j.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor C).map ξ.hom) ≫
      u₂.hom.app ⟨C,w₀⟩ = g l) →
    (∀ (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D) (β : map u ⋙ E ≅ U)
      (R : D ⥤ P.CoGrothendieck), CotangentLocal.IsPicardUnitSection linearFlat R →
      ∀ (V : (schemeStack C).toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
        (b : ∀ w, (V.obj w).base ≅ E.obj ((map u).obj ((map proj).obj w)))
        (c : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
          Γ(w.base, ⊤) → O.obj.obj (op (V.obj w).base)),
      (∀ {w v} (f : w ⟶ v), (V.map f).base ≫ (b v).hom =
        (b w).hom ≫ E.map ((map u).map ((map proj).map f))) →
      (∀ {w v : (schemeStack C).toSchPseudofunctor.CoGrothendieck} (f : w ⟶ v) (s : Γ(v.base, ⊤)),
        c w (f.base.appTop s) = O.obj.map (V.map f).base.op (c v s)) →
      (∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck, ∃ e : Γ(w.base, ⊤) ≃+* O.obj.obj (op (V.obj w).base),
        ∀ s, e s = c w s) →
      (∀ l, ∃ k : y ≅ V.obj v, ∃ i : (map proj).obj v ≅ (⟨C,w₀⟩ : (schemeStack W).toSchPseudofunctor.CoGrothendieck),
        i.hom.base = 𝟙 C ∧
        k.hom.base ≫ (b v).hom ≫ β.hom.app ((map proj).obj v) ≫ U.map i.hom = g l) →
      CotangentLocal.ChartForwardScalarSource (X := X) (Y := schemeStack W) (W := schemeStack C)
        src linearFlat E u R V b c) →
      let n := nativeModel.functor ⋙ totalStackComparison Pic
      let E := j ⋙ eSite.inverse
      let R := Pseudofunctor.CoGrothendieck.map (scalarZeroSection linearPicard) ⋙ totalStackComparison Pic
      let V := Pseudofunctor.CoGrothendieck.map q ⋙ n
      let baseIso := fun w => ca.projection.symm.app ((Pseudofunctor.CoGrothendieck.map q).obj w) ≪≫
        E.mapIso (totalModificationComponent qOver w)
      let coeff := fun (w : (schemeStack C).toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)) =>
        let v := (Pseudofunctor.CoGrothendieck.map q).obj w
        let a := intrinsicConeActionCompareAt ca v.base r v.fiber
        Rbase.map ((totalStackComparison Pic).map a.projection.hom).base.base.op a.point.fiber.fst.1.as
      CotangentLocal.ChartForwardScalarSource (X := X) (Y := schemeStack W) (W := schemeStack C) src linearPicard E u R V baseIso coeff := by
  intro Rbase T hR rSite Pic linearPicard nativeModel ca v w₀ hw₀
  subst w₀
  intro r₀ ξ hq y I g a i hk hflat n E R V baseIso coeff
  refine CotangentLocal.chartForwardUnitSite (X := X)
    (Y := schemeStack W) (W := schemeStack C) src Rbase eSite hSite hR O rSite P linearFlat
    E u V baseIso coeff ?_
  intro R' hR'
  let β : map u ⋙ E ⋙ eSite.functor ≅ U :=
    Functor.isoWhiskerLeft (map u ⋙ j) eSite.counitIso ≪≫ u₂
  refine hflat (E ⋙ eSite.functor) β R' hR' (V ⋙ coGrothendieckPrecomp eSite.functor P)
    (fun w => eSite.functor.mapIso (baseIso w))
    (fun w t => rSite.hom.app (op (V.obj w).base) (coeff w t))
    (chartNativeBaseIso eSite P j nativeModel.functor ca.projection qOver)
    (chartNativeScalarTransport ca (W := schemeStack C) q eSite.functor O.obj rSite).1
    (chartNativeScalarTransport ca (W := schemeStack C) q eSite.functor O.obj rSite).2 ?_
  · intro l
    obtain ⟨k, hk'⟩ := hk l
    obtain ⟨k', he⟩ := chartNativeMarkTransfer eSite P j nativeModel.functor ca.projection qOver
      v.fiber r₀ ξ hq k
    refine ⟨k', Iso.refl _, rfl, ?_⟩
    have hid := U.map_id ((map proj).obj v)
    have cancel {a b c d : D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (r : d ⟶ d)
        (hr : r = 𝟙 d) : f ≫ g ≫ h ≫ r = f ≫ g ≫ h := by rw [hr, Category.comp_id]
    refine (cancel k'.hom.base (eSite.functor.mapIso (baseIso v)).hom
      (β.hom.app ((map proj).obj v)) _ hid).trans ?_
    have paste {a b c d e : D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
        {b' c' : D} (i : a ⟶ b') (j : b' ⟶ c') (k : c' ⟶ d)
        (p : d ⟶ e) (l : a ⟶ e)
        (h₁ : f ≫ g ≫ h = i ≫ j ≫ k) (h₂ : i ≫ j ≫ k ≫ p = l) :
        f ≫ g ≫ h ≫ p = l := by
      rw [← Category.assoc g, ← Category.assoc f, h₁, Category.assoc, Category.assoc, h₂]
    exact paste _ _ _ _ _ _ (u₂.hom.app ((map proj).obj v)) (g l) he hk'

end HodgeAtoms

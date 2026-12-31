module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_bundle_translation_quotient_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.shrink_quotient_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.sections_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.theta_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.nu
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.h_j
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.site_instances
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

/-- Moving a commuting square of presheaf comparisons along an isomorphism of arrows of
sheaves. -/
theorem exists_iso_square_of_arrow_iso {C K : Type*} [Category C] [Category K]
    {J : GrothendieckTopology K} (Θ : C ⥤ K) {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{1}} (u : P ⟶ Q)
    (f f' : Arrow (Sheaf J AddCommGrpCat.{1})) (i : f ≅ f')
    (a : P ≅ Θ.op ⋙ f.left.obj) (b : Q ≅ Θ.op ⋙ f.right.obj)
    (h : u ≫ b.hom = a.hom ≫ Functor.whiskerLeft Θ.op f.hom.hom) :
    ∃ (a' : P ≅ Θ.op ⋙ f'.left.obj) (b' : Q ≅ Θ.op ⋙ f'.right.obj),
      u ≫ b'.hom = a'.hom ≫ Functor.whiskerLeft Θ.op f'.hom.hom := by
  refine ⟨a ≪≫ Functor.isoWhiskerLeft Θ.op ((sheafToPresheaf J _).mapIso (Arrow.leftFunc.mapIso i)),
    b ≪≫ Functor.isoWhiskerLeft Θ.op ((sheafToPresheaf J _).mapIso (Arrow.rightFunc.mapIso i)), ?_⟩
  have hw : i.hom.left.hom ≫ f'.hom.hom = f.hom.hom ≫ i.hom.right.hom :=
    congrArg (fun k => k.hom) i.hom.w
  change u ≫ b.hom ≫ Functor.whiskerLeft Θ.op i.hom.right.hom =
    (a.hom ≫ Functor.whiskerLeft Θ.op i.hom.left.hom) ≫ Functor.whiskerLeft Θ.op f'.hom.hom
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.whiskerLeft_comp,
    ← Functor.whiskerLeft_comp, hw]

/-- Over a scheme chart, a pseudofunctor whose universe lift is the pullback of an abelian
quotient stack, with the arrow realized from finite locally free sheaves, is compared with the
quotient stack of the total spaces by translation, by an equivalence over each scheme. -/
theorem chartSliceAbelianQuotient_exists_quotientSlice
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    {W : Scheme.{0}} (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθbase : ((θ ⋙ Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F) = Over.map cW)
    (hθfiber : ∀ t : Over W, ∃ e : (AsSmall.down.obj (θ.obj t).left).base =
        Over.mk (t.hom ≫ cW),
      Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
        (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (arrU : Arrow (Sheaf (FlatTopology(F, site).over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
      AddCommGrpCat.{1}))
    (G₀ G₁ : QuasicoherentSheaf W)
    (hG₀ : Scheme.Modules.isFiniteLocallyFree W G₀.obj)
    (hG₁ : Scheme.Modules.isFiniteLocallyFree W G₁.obj)
    (d : G₀ ⟶ G₁)
    (iso : arrU ≅ Arrow.mk ((SheafOfModules.toSheaf
        (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}.over
          (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))))).map
      ((flatSlice_vectorModuleRealizationBundle F site
        (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).functor.map d)))
    (QW : Pseudofunctor (LocallyDiscrete (Over W)ᵒᵖ) Cat.{0, 1})
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW))
    (hcoh : ∃ η : (QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶
        θ.op.toPseudofunctor.comp (abelianQuotientStack
          (FlatTopology(F, site).over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
          arrU.left arrU.right arrU.hom),
      ∀ t : Over W, (η.app ⟨op t⟩).toFunctor.IsEquivalence) :
    let δ : (⟨G₀.obj, hG₀⟩ : FiniteLocallyFreeSheaf W) ⟶ ⟨G₁.obj, hG₁⟩ :=
      ObjectProperty.homMk d.hom
    letI : GrpObj (vectorBundleTranslationAction δ).1.X := (vectorBundleTranslationAction δ).1.grp
    letI : ModObj (vectorBundleTranslationAction δ).1.X (vectorBundleTranslationAction δ).2.X :=
      (vectorBundleTranslationAction δ).2.mod
    ∃ η : QW ⟶ quotientSlice (vectorBundleTranslationAction δ).1.X
        (vectorBundleTranslationAction δ).2.X,
      ∀ t : Over W, (η.app ⟨op t⟩).toFunctor.IsEquivalence := by
  intro δ
  letI : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  haveI : θ.IsEquivalence :=
    skel_theta F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)) θ
      (skelP_facts F site (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).1
      (skel_nu cW yW θ hθbase hθfiber hθmu)
  have hJ := skel_hJ F cW yW site θ hθbase hθfiber hθmu
  obtain ⟨a, b, h⟩ := csa_sections_bridge F site cW yW θ hθbase hθfiber hθmu G₀ G₁ d
  obtain ⟨a', b', h'⟩ := exists_iso_square_of_arrow_iso θ _ _ _ iso.symm a b h
  haveI : ∀ U : LocallyDiscrete (Over W)ᵒᵖ, LocallySmall.{0}
      ((abelianQuotientStack (Scheme.fppfTopology.over W) (csaSec W G₀) (csaSec W G₁)
        (csaSecMap W d)).obj U) :=
    fun U => abelianQuotientStack_locallySmall _ _ _ _ U.as
  exact csa_assembly (csaSecMap W d) θ hJ arrU.hom a' b' h' QW _ hcoh
    (csa_shrink_quotientSlice W G₀ G₁ hG₀ hG₁ d)

end HodgeAtoms

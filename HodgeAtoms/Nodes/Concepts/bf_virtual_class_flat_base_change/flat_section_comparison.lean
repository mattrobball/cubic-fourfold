module

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childB_realizedCone
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Sections of the flat pullbacks of finite locally free modules
-/

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A map of presheaves on a category `B`, given on the values of a presheaf `P` on `C` along a functor `H`,
is compatible with the maps of `C`. -/
theorem presheaf_value_comp_map {C B : Type*} [Category* C] [Category* B] (H : C ⥤ B) (P : Cᵒᵖ ⥤ AddCommGrpCat.{0})
    {E D : Bᵒᵖ ⥤ AddCommGrpCat.{1}} (c : P ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ H.op ⋙ E) (β : E ⟶ D) {x x' : C}
    (ψ : x' ⟶ x) {W : B} (κ : W ⟶ H.obj x') (m : P.obj (op x)) :
    D.map (κ ≫ H.map ψ).op (β.app (op (H.obj x)) (c.hom.app (op x) (ULift.up m))) =
      D.map κ.op (β.app (op (H.obj x')) (c.hom.app (op x') (ULift.up (P.map ψ.op m)))) := by
  have h₁ : c.hom.app (op x') (ULift.up (P.map ψ.op m)) = E.map (H.map ψ).op (c.hom.app (op x) (ULift.up m)) :=
    ConcreteCategory.congr_hom (c.hom.naturality ψ.op) (ULift.up m)
  have h₂ : ∀ e, β.app (op (H.obj x')) (E.map (H.map ψ).op e) = D.map (H.map ψ).op (β.app (op (H.obj x)) e) :=
    fun e => ConcreteCategory.congr_hom (β.naturality (H.map ψ).op) e
  rw [h₁, h₂, op_comp, D.map_comp]
  rfl

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

/-- The sections of the flat pullbacks of the etale modules of finite locally free modules are given by `c`. -/
def IsFlatSectionComparison (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj) : Prop :=
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let d := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
  (∀ {N N' : StackFiniteLocallyFreeModule Xₛ} (δ : N.carrier ⟶ N'.carrier),
    Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map δ.val) AddCommGrpCat.uliftFunctor.{1} ≫ (c N').hom =
      (c N).hom ≫ Functor.whiskerLeft (bC).op ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).map
        ((Sheaf.modulePullback Rₑ R𝒻 v).map ((SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ)))).hom) ∧
  (∀ (N : StackFiniteLocallyFreeModule Xₛ) (x : (Xₛ).toSchPseudofunctor.CoGrothendieck)
    (h : (R𝒻).obj.obj (op ((bC).obj x)) = CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))))
    (a : Scheme.Γ.obj (op x.base)) (m : N.carrier.val.obj (op x)),
    (c N).hom.app (op x) (ULift.up ((show (ringCatSheaf (StackBigFlatSite.structureSheaf
        (Xₛ).toSchPseudofunctor (Xₛ).isGroupoid)).obj.obj (op x) from a) • m)) =
      (show (ringCatSheaf R𝒻).obj.obj (op ((bC).obj x)) from
        (eqToHom h.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op x.base))) ⟶ _) (ULift.up a)) •
        (show ((Sheaf.modulePullback Rₑ R𝒻 v).obj et(N)).val.obj (op ((bC).obj x)) from
          (c N).hom.app (op x) (ULift.up m))) ∧
  ∀ (N : StackFiniteLocallyFreeModule Xₛ) (A : SchemeChartEtaleObjectData (sliceExtension F))
    (P : (v.geometric.L.obj ((presheafToSheaf (etaleTopology (sliceExtension F)) (Type 1)).obj
      (yoneda.obj A.object))).obj.obj (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)))
    (_ : (geometricChartComparison (inducedFunctor
        (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object))
        (schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} _))
        v.geometric d A).hom.app (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) P =
      ((sheafificationAdjunction _ (Type 1)).unit.app (yoneda.obj
        ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A))).app
          (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) (𝟙 _))
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier A.object)),
    (c N).hom.app (op (etaleElemToCoGroth (Y := Xₛ) A.object
        chartPt(A)))
          (ULift.up (s.1 chartPt(A))) =
      modulePullbackPointValue v et(N) P (stackFiniteLocallyFree_toEtaleSection N (op A.object) s)

/-- The section of the flat pullback of the dual of the term in degree minus one given by a section of `N`. -/
noncomputable def flatDualSection (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    {N : StackFiniteLocallyFreeModule Xₛ} {D : SheafOfModules.{1} (ringCatSheaf Rₑ)} (b : et(N) ≅ D)
    {x : (Xₛ).toSchPseudofunctor.CoGrothendieck} (m : N.carrier.val.obj (op x))
    {W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)} (κ : W ⟶ (bC).obj x) :
    ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj D).val.obj (op W) :=
  ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj D).val.map κ.op
    (((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).map b.hom).val.app (op ((bC).obj x))
      ((c N).hom.app (op x) (ULift.up m)))

/-- The section given by a section `m` and a map which factors through a map of points is given by the restriction
of `m` along the map of points. -/
theorem flatDualSection_comp_map (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    {N : StackFiniteLocallyFreeModule Xₛ} {D : SheafOfModules.{1} (ringCatSheaf Rₑ)} (b : et(N) ≅ D)
    {x x' : (Xₛ).toSchPseudofunctor.CoGrothendieck} (ψ : x' ⟶ x) (m : N.carrier.val.obj (op x))
    {W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)} (κ : W ⟶ (bC).obj x') :
    flatDualSection F hF hStk site hX c b m (κ ≫ (bC).map ψ) =
      flatDualSection F hF hStk site hX c b (show N.carrier.val.obj (op x') from N.carrier.val.map ψ.op m) κ :=
  presheaf_value_comp_map (bC) N.carrier.val.presheaf (c N) ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).map
    ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).map b.hom)).hom ψ κ m

/-- The restriction of the section given by a section `m` and a map is given by `m` and the composite map. -/
theorem flatDualSection_comp (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    {N : StackFiniteLocallyFreeModule Xₛ} {D : SheafOfModules.{1} (ringCatSheaf Rₑ)} (b : et(N) ≅ D)
    {x : (Xₛ).toSchPseudofunctor.CoGrothendieck} (m : N.carrier.val.obj (op x))
    {W W' : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)} (g : W' ⟶ W) (κ : W ⟶ (bC).obj x) :
    ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj D).val.map g.op
        (flatDualSection F hF hStk site hX c b m κ) = flatDualSection F hF hStk site hX c b m (g ≫ κ) := by
  rw [flatDualSection, flatDualSection, op_comp, PresheafOfModules.map_comp_apply]

end HodgeAtoms.Stack

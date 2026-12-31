module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarOne.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTotalSections
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

open HodgeAtoms.Cones
open TauCeti.Stack.twoFiberProduct (fst snd)
namespace HodgeAtoms.Stack
namespace CotangentLocal

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartScalarOneBase {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) {U : Scheme.{0}} (ground : U ⟶ Base)
    (q : AsSmall.{1} F.CoGrothendieck) (sameScheme : (AsSmall.down.obj q).base.left = U)
    {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    (hg : Scheme.Modules.isFiniteLocallyFree U H.obj) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    ∀ dual : Arrow Flq,
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dual
    let K := abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    let Z := conormalTranslationQuotient d
    let W := Z.X.toSchPseudofunctor.CoGrothendieck
    ∀ (G : Z.X.toSchPseudofunctor.CoGrothendieck ≌ K.CoGrothendieck)
      (g : conormalQuotientPointModel d ad (normalSheafChartTests F q sameScheme) G.functor),
    let M := (moduleQuotient_linearPicard Oq dual.hom).choose
    ∀ (A : PointedContractingA1Action (schemeStack U) Z.X Z.toBase (schemeStackMap ground))
      (sm : conormalQuotientScalarModel d A),
    let tests := normalSheafChartTests F q sameScheme
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
    ∀ (z : W) (b : K.obj ⟨op (G.functor.obj z).base⟩)
      (c : G.functor.obj ⟨z.base, (A.m z.base 1).obj z.fiber⟩ ≅ ⟨(G.functor.obj z).base, b⟩),
      tests.map c.hom.base ≫ g.base.inv.app z =
        g.base.inv.app ⟨z.base, (A.m z.base 1).obj z.fiber⟩ ≫ eqToHom (sm.overTest z 1) →
      c.inv.base = (G.functor.map ((Pseudofunctor.CoGrothendieck.ι Z.X.toSchPseudofunctor z.base).map
        ((A.unitIso z.base).hom.app z.fiber))).base := by
  intro O J Oq Flq dual ad K Z W G g M A sm tests z b c hc
  let IN := Pseudofunctor.CoGrothendieck.ι Z.X.toSchPseudofunctor z.base
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  have hAff : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  haveI : tests.IsEquivalence := (normalSheafChartTests_site F site q sameScheme).1
  apply tests.map_injective
  have hAinv : tests.map c.inv.base ≫ tests.map c.hom.base = 𝟙 _ := by
    rw [← tests.map_comp]
    change tests.map (c.inv ≫ c.hom).base = 𝟙 _
    rw [Iso.inv_hom_id]
    change tests.map (𝟙 _) = 𝟙 _
    exact tests.map_id _
  have hnat : tests.map (G.functor.map (IN.map ((A.unitIso z.base).hom.app z.fiber))).base
      ≫ g.base.inv.app ⟨z.base, (A.m z.base 1).obj z.fiber⟩
      = g.base.inv.app z
        ≫ ((conormalQuotientTotal d).map (IN.map ((A.unitIso z.base).hom.app z.fiber))).base :=
    g.base.inv.naturality (IN.map ((A.unitIso z.base).hom.app z.fiber))
  have ha1 : tests.map c.hom.base ≫ g.base.inv.app z
      = g.base.inv.app ⟨z.base, (A.m z.base 1).obj z.fiber⟩ ≫ eqToHom (sm.overTest z 1) :=
    hc
  have heC : eqToHom (sm.overTest z 1)
      ≫ ((conormalQuotientTotal d).map (IN.map ((A.unitIso z.base).hom.app z.fiber))).base
      = 𝟙 _ := by
    let w : W := ⟨z.base, (A.m z.base 1).obj z.fiber⟩
    let u : z ⟶ w := IN.map ((A.unitIso z.base).hom.app z.fiber)
    have e : eqToHom z.fiber.2.symm ≫ ((conormalQuotientTotal d).map u).base.left ≫
        eqToHom w.fiber.2 = 𝟙 z.base :=
      HodgeAtoms.sliceExtensionTotalComparison_map_base_left
        (quotientSlice ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
          ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X) u
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.eqToHom_left, Over.id_left]
    apply (cancel_mono (eqToHom w.fiber.2)).mp
    rw [Category.assoc, Category.id_comp]
    have ee := congrArg (fun k => eqToHom w.fiber.2 ≫ k) e
    dsimp only at ee
    rw [← Category.assoc, eqToHom_trans, Category.comp_id] at ee
    exact ee
  have hAU : tests.map c.hom.base
      ≫ tests.map (G.functor.map (IN.map ((A.unitIso z.base).hom.app z.fiber))).base
      = 𝟙 _ := by
    apply (cancel_mono (g.base.inv.app ⟨z.base, (A.m z.base 1).obj z.fiber⟩)).mp
    rw [Category.assoc, hnat, ← Category.assoc, ha1, Category.assoc, heC]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  rw [← Category.comp_id (tests.map c.inv.base), ← hAU, ← Category.assoc, hAinv,
    Category.id_comp]

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartScalarOneVertical {U : Scheme.{0}} {A C : Over U} [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type 1} [Category.{1} D] {J : GrothendieckTopology D}
    [∀ V : D, HasWeakSheafify (J.over V) (Type 1)]
    [∀ V : D, (J.over V).WEqualsLocallyBijective (Type 1)]
    {W : Type*} [Category* W] {tests : D ⥤ Over U}
    {geom : W ⥤ (quotientSlice A C).CoGrothendieck}
    (Oq : Sheaf J CommRingCat.{1}) (dual : Arrow (SheafOfModules.{1} (ringCatSheaf Oq))) :
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dual
    let K := abelianQuotientStack J ad.left ad.right ad.hom
    ∀ (G : W ⥤ K.CoGrothendieck)
      (g : NormalQuotientPointModel δ ad.hom tests geom G)
      (M : StructureSheafLinearPicardStack J Oq K)
      (l : QuotientScalarWitness Oq dual.hom M),
    QuotientScalarLaws Oq dual.hom M l →
    ∀ z : W,
    let y := G.obj z
    let IP := Pseudofunctor.CoGrothendieck.ι K y.base
    let scaled (t : Oq.obj.obj (op y.base)) : K.CoGrothendieck :=
      ⟨y.base, (M.scalar y.base t).obj y.fiber⟩
    ∀ (w : W) (u : z ⟶ w) [hu : IsIso u]
      (v : (geom.obj z).fiber.E ⟶ (geom.obj w).fiber.E),
      v = normalQuotientCarrierMap (geom.map u) →
    ∀ (t : Oq.obj.obj (op y.base)) (ht : t = 1)
        (c : G.obj w ≅ scaled t) (hb : c.inv.base = (G.map u).base)
        (hc : normalQuotientUnitOnSections g z w v c.inv (fun W t' =>
          ((l.chi y.base t).inv.app y.fiber).toIso.hom.hom.hom.app (op W)
            ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map
              (_root_.SheafOfModules.sliceSMul dual.left y.base t))).hom.app (op W) t'))),
        chartUnitTriangle M G z w u t ht c := by
  intro ad K G g M l hl z y IP scaled w u hu v hv t ht c hb hc
  have finish {C : Type 2} [Category.{1} C] {x y b d : C} (u : x ⟶ y) [IsIso u] (a : y ≅ b)
      (e : b ⟶ d) (k : d ⟶ x) (h : a.inv = e ≫ k ≫ u) :
      u ≫ a.hom ≫ e ≫ k = 𝟙 x := by
    apply (cancel_mono u).mp
    simp only [Category.assoc, ← h, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  refine (chartUnitTriangle_iff M G z w u t ht c).2 ?_
  refine finish (G.map u) c (eqToHom (congrArg scaled ht))
    (IP.map ((M.scalarOne y.base).hom.app y.fiber)) ?_
  refine normalPointSection_vertical g z w v
    (fun s : Oq.obj.obj (op y.base) => (M.scalar y.base s).obj y.fiber) t 1 ht c.inv
    (fun s W t' =>
      ((l.chi y.base s).inv.app y.fiber).toIso.hom.hom.hom.app (op W)
        ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map
          (_root_.SheafOfModules.sliceSMul dual.left y.base s))).hom.app (op W) t')) u
    ((M.scalarOne y.base).hom.app y.fiber)
    hb hv hc ?_
  exact quotientScalarCompat_one_gen Oq (ringCatSheaf Oq).property dual.hom y.base
    (l.comm y.base) (M.scalar y.base) (l.chi y.base) (M.scalarOne y.base)
    (hl.operations y.base).1 y.fiber

end CotangentLocal
end HodgeAtoms.Stack

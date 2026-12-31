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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroNatural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointBaseLaw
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

set_option backward.isDefEq.respectTransparency false in
theorem normalScalarZeroEquation_of_units {Base U : Scheme.{0}} {N : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {b : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (A : PointedContractingA1Action (schemeStack U) N π b)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}} {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (M : StructureSheafLinearPicardStack J O K)
    (L : N.toSchPseudofunctor.CoGrothendieck ⥤ K.CoGrothendieck)
    (D : (schemeStack U).toSchPseudofunctor.CoGrothendieck ⥤ C)
    (β : ∀ x, (L.obj x).base ≅ D.obj ((map π).obj x))
    (r : ∀ x : N.toSchPseudofunctor.CoGrothendieck, Γ(x.base, ⊤) → O.obj.obj (op (L.obj x).base))
    (a : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (t : Γ(z.base, ⊤)),
      let y := L.obj z
      L.obj ⟨z.base, (A.m z.base t).obj z.fiber⟩ ≅
        ⟨y.base, (M.scalar y.base (r z t)).obj y.fiber⟩)
    (h0 : ∀ z, r z 0 = 0) :
    let W := N.toSchPseudofunctor.CoGrothendieck
    let u : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := 𝟙 _
    (∀ w : W, (a w 0).hom.base ≫ (β w).hom =
        (β ⟨w.base, (A.m w.base 0).obj w.fiber⟩).hom ≫
          D.map ((Pseudofunctor.CoGrothendieck.ι (schemeStack U).toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (scalarOverAt π b A.action A.action_over w.base 0 w.fiber)))) →
    (∀ {x y : W} (f : x ⟶ y), (L.map f).base ≫ (β y).hom =
        (β x).hom ≫ D.map ((map π).map f)) →
      ∃ (d₀ : ∀ w : W,
        let y := L.obj w
        letI : MonoidalCategory (K.obj ⟨op y.base⟩) := M.monoidal y.base
        L.obj ((map A.zeroSection).obj ((map π).obj w)) ≅ ⟨y.base, 𝟙_ (K.obj ⟨op y.base⟩)⟩),
      (∀ w, (d₀ w).hom.base ≫ (β w).hom =
        (β ((map A.zeroSection).obj ((map π).obj w))).hom ≫
          D.map ((Pseudofunctor.CoGrothendieck.ι (schemeStack U).toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (onTest(A.zeroSection_over,w.base) ((map π).obj w).fiber)))) ∧
      normalScalarZeroEquation A M L r a d₀ := by
  intro W u h1 h2
  refine ⟨fun w =>
    (L.mapIso ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor w.base).mapIso
      ((A.zeroIso w.base).app w.fiber))).symm ≪≫ a w 0 ≪≫
      eqToIso (congrArg (fun s => (⟨(L.obj w).base,
        (M.scalar (L.obj w).base s).obj (L.obj w).fiber⟩ :
        K.CoGrothendieck)) (h0 w)) ≪≫
      (Pseudofunctor.CoGrothendieck.ι K (L.obj w).base).mapIso
        ((M.scalarZero (L.obj w).base).app (L.obj w).fiber), ?_, ?_⟩
  · have eqbase : ∀ w : W, (eqToHom (congrArg (fun s => (⟨(L.obj w).base,
        (M.scalar (L.obj w).base s).obj (L.obj w).fiber⟩ :
        K.CoGrothendieck)) (h0 w))).base = 𝟙 (L.obj w).base := by
      intro w
      rw [coGrothendieck_eqToHom_base]
      exact eqToHom_refl _ _
    intro w
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.app_hom, Iso.app_inv, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.ι_map_base, eqbase, Category.comp_id]
    rw [Category.assoc]
    rw [h1 w, ← Category.assoc]
    refine (congrArg (fun f => f ≫ _) (h2
      ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor w.base).map
        ((A.zeroIso w.base).inv.app w.fiber)))).trans ?_
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
    congr 2
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp (𝟙 w.base)) ?_
    exact HodgeAtoms.Stack.schemeStack_hom_subsingleton (T := U) ⟨op w.base⟩ _ _ _ _
  · rw [normalScalarZeroEquation_def]
    refine fun z => ⟨h0 z, ?_⟩
    dsimp only
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.app_hom, Iso.app_inv, ← Category.assoc]
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp]

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardZeroPoint {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) {U : Scheme.{0}} (ground : U ⟶ Base)
    (q : AsSmall.{1} F.CoGrothendieck) (sameScheme : (AsSmall.down.obj q).base.left = U)
    {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    (hg : Scheme.Modules.isFiniteLocallyFree U H.obj) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    let toFlat : QuasicoherentSheaf U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    ∀ dual : Arrow Flq,
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dual
    let K := abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    let Z := conormalTranslationQuotient d
    let real := flatSlice_vectorModuleRealization F site q
    let W := Z.X.toSchPseudofunctor.CoGrothendieck
    ∀ (G : Z.X.toSchPseudofunctor.CoGrothendieck ≌ K.CoGrothendieck)
      (g : conormalQuotientPointModel d ad (normalSheafChartTests F q sameScheme) G.functor),
    let M := (moduleQuotient_linearPicard Oq dual.hom).choose
    let A := quotientScalarAction ground d hg
    let sm := quotientScalarModel ground d hg
    let u : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := 𝟙 _
    let tests := normalSheafChartTests F q sameScheme
    ∀ (l : QuotientScalarWitness Oq dual.hom M),
    QuotientScalarLaws Oq dual.hom M l →
    quotientScalarUnitLaws ground d sm →
    ∀ (D : (schemeStack U).toSchPseudofunctor.CoGrothendieck ⥤ Over q)
      (κ : D ⋙ Over.forget q ⋙ B ≅ Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor)
      (β : ∀ x : W, (G.functor.obj x).base ≅ D.obj ((map Z.toBase).obj x))
      (r : ∀ x : W, Γ(x.base, ⊤) → O.obj.obj (op (G.functor.obj x).base.left))
      (R : Over q ⥤ K.CoGrothendieck),
      IsPicardUnitSection M R →
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
        ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
      (∀ x : W, B.map (β x).hom.left ≫ κ.hom.app ((map Z.toBase).obj x) =
        (g.base.inv.app x).left ≫ eqToHom x.fiber.2) →
      ∀ (v : ∀ x : W, (G.functor.obj x).base.left ⟶ q)
        (r₀ : ∀ x : W, B.obj (G.functor.obj x).base.left ⟶ x.base),
        (∀ x, v x = (G.functor.obj x).base.hom) →
        (∀ x, r₀ x = (g.base.inv.app x).left ≫ eqToHom x.fiber.2) →
        (∀ (x : W) (s : Γ(x.base, ⊤)),
          (real.choose.hom.app (op (Over.mk (v x))) (r x s)).down = (r₀ x).appTop s) →
    ∀ (a : ∀ (z : W) (t : Γ(z.base, ⊤)),
      let y := G.functor.obj z
      G.functor.obj ⟨z.base, (A.m z.base t).obj z.fiber⟩ ≅
        ⟨y.base, (M.scalar y.base (r z t)).obj y.fiber⟩),
      (∀ (z : W) (t : Γ(z.base, ⊤)),
      let w : W := ⟨z.base, (A.m z.base t).obj z.fiber⟩
      let y := G.functor.obj z
      tests.map (a z t).hom.base ≫ g.base.inv.app z = g.base.inv.app w ≫ eqToHom (sm.overTest z t) ∧
        normalQuotientUnitOnSections g z w (sm.unit z t) (a z t).inv (fun W t' =>
          ((l.chi y.base (r z t)).inv.app y.fiber).toIso.hom.hom.hom.app (op W)
            ((y.fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map
              (_root_.SheafOfModules.sliceSMul dual.left y.base (r z t)))).hom.app (op W) t'))) →
      ∃ (d₀ : ∀ w : W,
        let y := G.functor.obj w
        letI : MonoidalCategory (K.obj ⟨op y.base⟩) := M.monoidal y.base
        G.functor.obj ((map A.zeroSection).obj ((map Z.toBase).obj w)) ≅ ⟨y.base, 𝟙_ (K.obj ⟨op y.base⟩)⟩),
      (∀ w, (d₀ w).hom.base ≫ (β w).hom =
        (β ((map A.zeroSection).obj ((map Z.toBase).obj w))).hom ≫
          D.map ((Pseudofunctor.CoGrothendieck.ι (schemeStack U).toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (onTest(A.zeroSection_over,w.base) ((map Z.toBase).obj w).fiber)))) ∧
      normalScalarZeroEquation A M G.functor r a d₀ := by
  intro O J B Oq Flq toFlat dual ad K Z real W G g M A sm u tests l hl laws
    D κ β r R hR hβ v r₀ hv hr₀ hr a ha
  have := conormalTranslationGrpObjAdapter H
  have := conormalTranslationAction d
  have h0 : ∀ z : W, r z 0 = 0 := by
    intro z
    have hz := hr z 0
    have key : real.choose.hom.app (op (Over.mk (v z))) (r z 0) =
        real.choose.hom.app (op (Over.mk (v z))) 0 := by
      apply ULift.ext
      rw [hz, hr₀ z, map_zero (ConcreteCategory.hom (real.choose.hom.app (op (Over.mk (v z))))),
        ULift.zero_down]
      exact map_zero _
    have hinj := congrArg (⇑(real.choose.inv.app (op (Over.mk (v z))))) key
    rw [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply] at hinj
    exact hinj
  exact normalScalarZeroEquation_of_units A M G.functor D β r a h0
    (fun w => chartForwardPointBaseLaw F site ground q sameScheme d hg dual G g D κ β r hβ a
      (fun x t => (ha x t).1) w 0)
    (chartForwardZeroBaseNatural F site ground q sameScheme d hg dual G g D κ β hβ)

end CotangentLocal
end HodgeAtoms.Stack

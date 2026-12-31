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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroGlue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroNatural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarRestriction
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
theorem chartForwardZeroBaseNatural {Base : Scheme.{0}}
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
    ∀ (D : (schemeStack U).toSchPseudofunctor.CoGrothendieck ⥤ Over q)
      (κ : D ⋙ Over.forget q ⋙ B ≅ Pseudofunctor.CoGrothendieck.forget (schemeStack U).toSchPseudofunctor)
      (β : ∀ x : W, (G.functor.obj x).base ≅ D.obj ((map Z.toBase).obj x)),
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
        ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
      (∀ x : W, B.map (β x).hom.left ≫ κ.hom.app ((map Z.toBase).obj x) =
        (g.base.inv.app x).left ≫ eqToHom x.fiber.2) →
      ∀ {x y : W} (f : x ⟶ y), (G.functor.map f).base ≫ (β y).hom =
        (β x).hom ≫ D.map ((map Z.toBase).map f) := by
  intro O J B Oq Flq toFlat dual ad K Z real W G g M A sm u tests D κ β hβ
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  have hAff : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  have : tests.IsEquivalence := (normalSheafChartTests_site F site q sameScheme).1
  have h (x y : W) (p : (G.functor.obj y).base ⟶ (G.functor.obj x).base)
      (f : (map Z.toBase).obj y ⟶ (map Z.toBase).obj x)
      (hx : B.map p.left ≫ (B.map (β x).hom.left ≫ κ.hom.app ((map Z.toBase).obj x)) =
        (B.map (β y).hom.left ≫ κ.hom.app ((map Z.toBase).obj y)) ≫ f.base) :
      p ≫ (β x).hom = (β y).hom ≫ D.map f := by
    apply tests.map_injective
    apply Over.OverMorphism.ext
    change B.map (p ≫ (β x).hom).left = B.map ((β y).hom ≫ D.map f).left
    rw [Over.comp_left, Over.comp_left, B.map_comp, B.map_comp]
    apply (cancel_mono (κ.hom.app ((map Z.toBase).obj x))).mp
    rw [Category.assoc, Category.assoc]
    have hk : B.map (D.map f).left ≫ κ.hom.app ((map Z.toBase).obj x) =
        κ.hom.app ((map Z.toBase).obj y) ≫ f.base := κ.hom.naturality f
    rw [hk, ← Category.assoc (B.map (β y).hom.left)]
    exact hx
  intro x y f
  apply h
  rw [hβ, hβ]
  have hn : tests.map (G.functor.map f).base ≫ g.base.inv.app y =
      g.base.inv.app x ≫ ((conormalQuotientTotal d).map f).base := g.base.inv.naturality f
  have e := congrArg (fun k => k.left) hn
  dsimp only [Over.comp_left] at e
  have he : eqToHom x.fiber.2.symm ≫ ((conormalQuotientTotal d).map f).base.left ≫
      eqToHom y.fiber.2 = f.base :=
    HodgeAtoms.sliceExtensionTotalComparison_map_base_left
      (quotientSlice ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X) f
  have ee := congrArg (fun k => eqToHom x.fiber.2 ≫ k) he
  dsimp only at ee
  rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at ee
  erw [← Category.assoc]
  exact (congrArg (fun k => k ≫ eqToHom y.fiber.2) e).trans
    (by rw [Category.assoc, ee, Category.assoc]; rfl)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardZeroNatural {Base : Scheme.{0}}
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
      ∀ (d₀ : ∀ w : W,
        let y := G.functor.obj w
        letI : MonoidalCategory (K.obj ⟨op y.base⟩) := M.monoidal y.base
        G.functor.obj ((map A.zeroSection).obj ((map Z.toBase).obj w)) ≅ ⟨y.base, 𝟙_ (K.obj ⟨op y.base⟩)⟩),
      (∀ w, (d₀ w).hom.base ≫ (β w).hom =
        (β ((map A.zeroSection).obj ((map Z.toBase).obj w))).hom ≫
          D.map ((Pseudofunctor.CoGrothendieck.ι (schemeStack U).toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (onTest(A.zeroSection_over,w.base) ((map Z.toBase).obj w).fiber)))) →
      normalScalarZeroEquation A M G.functor r a d₀ →
      let T := map A.zeroSection ⋙ G.functor
      let U₀ := D ⋙ R
      let p := map Z.toBase
      ∀ (c : ∀ x : W, T.obj (p.obj x) ≅ U₀.obj (p.obj x)),
      (∀ x, HEq (d₀ x).hom ((c x).hom ≫ R.map (β x).inv)) →
      chartForwardZeroNaturality p T U₀ c := by
  intro O J B Oq Flq toFlat dual ad K Z real W G g M A sm u tests l hl laws D κ β r R hR
    hβ v r₀ hv hr₀ hr a ha d₀ hd₀ hz T U₀ p c hc
  have hres := chartForwardScalarRestriction F site ground q sameScheme d hg dual G g l hl laws
    r v r₀ hv hr₀ hr a ha
  let v₀ := G.functor ⋙ Pseudofunctor.CoGrothendieck.forget K
  refine chartZeroComparisonNatural p T D R v₀ β _ d₀ c
    (fun x => hR.obj (G.functor.obj x).base) hc ?_ ?_
  · exact chartForwardZeroBaseNatural F site ground q sameScheme d hg dual G g D κ β hβ
  · intro x y f
    exact ⟨_, hR.map (G.functor.map f).base, chartZeroScalarNaturality A M G.functor r a d₀ hz hres f⟩

end CotangentLocal
end HodgeAtoms.Stack

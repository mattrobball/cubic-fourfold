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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroFibre.action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroFibre.base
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
theorem chartForwardZeroFibre {Base : Scheme.{0}}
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
      ∀ x y : W, p.obj x = p.obj y → HEq (c x) (c y) := by
  refine fun dual G g l hl laws D κ β r R hR hβ v r₀ hv hr₀ hr a ha d₀ hd₀ hz c hc => ?_
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  have hAff : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  refine (chartZeroCarrierFactor ground d (quotientScalarModel ground d hg) laws).elim fun t ht => ?_
  refine chartZeroFibreAction (quotientScalarAction ground d hg)
    (tests := normalSheafChartTests F q sameScheme) (geom := conormalQuotientTotal d)
    (site.structureSheafAsSmall.{0,1,1}.over q) dual G.functor g
    (moduleQuotient_linearPicard (site.structureSheafAsSmall.{0,1,1}.over q) dual.hom).choose
    l hl r a d₀ hz (fun x => (quotientScalarModel ground d hg).unit x 0) D R β c hR hc
    (fun x => (ha x 0).2) (fun x => (ht x).choose) t (fun x => (ht x).choose_spec.2) ?_
    (chartZeroSectionBase F site ground q sameScheme d hg dual G g D κ β hβ
      (fun x => (ht x).choose) (fun x => (ht x).choose_spec.1))
  intro x y e
  let u : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := 𝟙 _
  let f (w : (schemeStack U).toSchPseudofunctor.CoGrothendieck) :=
    (β ((map (quotientScalarAction ground d hg).zeroSection).obj w)).hom ≫
      D.map ((Pseudofunctor.CoGrothendieck.ι (schemeStack U).toSchPseudofunctor w.base).map
        (atTest(u,w.base).map
          (onTest((quotientScalarAction ground d hg).zeroSection_over,w.base) w.fiber)))
  have eq {w w' : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (h : w = w') :
      HEq (f w) (f w') := by subst w'; rfl
  exact (heq_of_eq (hd₀ x)).trans ((eq e).trans (heq_of_eq (hd₀ y).symm))

end CotangentLocal
end HodgeAtoms.Stack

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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarOne.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTotalSections
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarOne.comparisons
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
private theorem chartScalarOneOfModel {Base : Scheme.{0}}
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
    ∀ (A : PointedContractingA1Action (schemeStack U) Z.X Z.toBase (schemeStackMap ground))
      (sm : conormalQuotientScalarModel d A),
    let tests := normalSheafChartTests F q sameScheme
    ∀ (l : QuotientScalarWitness Oq dual.hom M),
    QuotientScalarLaws Oq dual.hom M l →
    quotientScalarUnitLaws ground d sm →
    ∀ (r : ∀ x : W, Γ(x.base, ⊤) → O.obj.obj (op (G.functor.obj x).base.left)),
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
        ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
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
      normalScalarOneEquation A M G.functor r a := by
  intro O J B Oq Flq toFlat dual ad K Z real W G g M A sm tests l hl laws r v r₀ hv hr₀ hr a ha
  refine (normalScalarOneEquation_iff A M G.functor r a).2 ?_
  intro z IN
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction d
  haveI hAff : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  -- Step 2: the scalar at one is one.
  have hρ : r z 1 = 1 := by as_aux_lemma =>
    have hs := hr z 1
    rw [hv z, hr₀ z] at hs
    have hdown : (real.choose.hom.app (op (Over.mk ((G.functor.obj z).base.hom))) (r z 1)).down
        = (real.choose.hom.app (op (Over.mk ((G.functor.obj z).base.hom))) 1).down := by
      rw [hs]
      simp only [map_one]
      rfl
    have hUL : real.choose.hom.app (op (Over.mk ((G.functor.obj z).base.hom))) (r z 1)
        = real.choose.hom.app (op (Over.mk ((G.functor.obj z).base.hom))) 1 :=
      ULift.ext_iff.mpr hdown
    have hinv := congrArg (real.choose.inv.app (op (Over.mk ((G.functor.obj z).base.hom)))) hUL
    have key : ∀ t, real.choose.inv.app (op (Over.mk ((G.functor.obj z).base.hom)))
        (real.choose.hom.app (op (Over.mk ((G.functor.obj z).base.hom))) t) = t := by
      intro t
      change ((real.choose.hom.app (op (Over.mk ((G.functor.obj z).base.hom))) ≫
        real.choose.inv.app (op (Over.mk ((G.functor.obj z).base.hom)))) t) = t
      rw [Iso.hom_inv_id_app]
      rfl
    rw [key (r z 1), key 1] at hinv
    exact hinv
  -- Base maps: the inverse comparison and the unit arrow have the same base.
  have hbcore := chartScalarOneBase F site ground q sameScheme d hg dual G g A sm z _
    (a z 1) (ha z 1).1
  -- Compare the two arrows out of the scalar-one object.
  let u := IN.map ((A.unitIso z.base).hom.app z.fiber)
  have hv₁ := normalScalarUnitAtOne ground d sm laws z u rfl
  refine ⟨hρ, ?_⟩
  have f := chartScalarOneVertical (tests := tests) (geom := conormalQuotientTotal d) Oq dual G.functor g M l hl z
  have f₁ := f ⟨z.base, (A.m z.base 1).obj z.fiber⟩ u (sm.unit z 1) hv₁
  have f₂ := f₁ (r z 1) hρ (a z 1) hbcore (ha z 1).2
  exact f₂

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardScalarOne {Base : Scheme.{0}}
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
    let tests := normalSheafChartTests F q sameScheme
    ∀ (l : QuotientScalarWitness Oq dual.hom M),
    QuotientScalarLaws Oq dual.hom M l →
    quotientScalarUnitLaws ground d sm →
    ∀ (r : ∀ x : W, Γ(x.base, ⊤) → O.obj.obj (op (G.functor.obj x).base.left)),
      letI := conormalTranslationGrpObjAdapter H
      letI := conormalTranslationAction d
      letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
        ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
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
      normalScalarOneEquation A M G.functor r a := by
  intro O J B Oq Flq toFlat dual ad K Z real W G g M A sm
  exact chartScalarOneOfModel F site ground q sameScheme d hg dual G g A sm

end CotangentLocal
end HodgeAtoms.Stack

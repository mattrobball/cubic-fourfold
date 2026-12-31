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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSectionExt.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTotalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_res_gen
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitsNatural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitOnSections.api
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

universe u v
open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false
local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

section
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{1}) [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type 1)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type 1)]
  (d : Arrow (SheafOfModules.{1} (ringCatSheaf O)))
  (L : StructureSheafLinearPicardStack J O Quot(J, O, d))
  (l : QuotientScalarWitness O d.hom L)

local notation "Sec(" f ", " W ")" => (f).toIso.hom.hom.hom.app (op W)
local notation "Gen(" V ", " s ", " x ", " W ", " p ")" =>
  Sec((l.chi V s).inv.app x, W) (((x).torsor.toMap ((abelianSheafToGrpSheaf _).map
    (_root_.SheafOfModules.sliceSMul d.left V s))).hom.app (op W) p)



set_option backward.isDefEq.respectTransparency false in
theorem normalQuotientUnitOnSections_restrict (hl : QuotientScalarLaws O d.hom L l)
    {U : Scheme.{0}} {A C₀ : Over U} [GrpObj A] [ModObj A C₀] {δ : A ⟶ C₀}
    {K : Type 1} [Category.{0} K] {tests : C ⥤ Over U} [tests.Faithful]
    {geom : K ⥤ (quotientSlice A C₀).CoGrothendieck}
    {pic : K ⥤ (Quot(J, O, d)).CoGrothendieck}
    (P : NormalQuotientPointModel.{0,1} δ (Arr(O, d)).hom tests geom pic)
    {z w w' : K} (f : z ⟶ w) (u : (geom.obj w).fiber.E ⟶ (geom.obj w').fiber.E)
    (s : O.obj.obj (op (pic.obj w).base)) (r : O.obj.obj (op (pic.obj z).base))
    (hr : r = O.obj.map (pic.map f).base.op s)
    (b : (⟨(pic.obj w).base, (L.scalar (pic.obj w).base s).obj (pic.obj w).fiber⟩ :
      (Quot(J, O, d)).CoGrothendieck) ⟶ pic.obj w')
    (h : normalQuotientUnitOnSections P w w' u b
      (fun W p => Gen((pic.obj w).base, s, (pic.obj w).fiber, W, p))) :
    normalQuotientUnitOnSections P z w' (normalQuotientCarrierMap (geom.map f) ≫ u)
      (normalPicardScaledArrowFrom L (pic.map f) s r hr ≫ b)
      (fun W p => Gen((pic.obj z).base, r, (pic.obj z).fiber, W, p)) := by
  subst r
  rw [normalPicardScaledArrowFrom_eq, eqToHom_refl, Category.id_comp,
    normalQuotientUnitOnSections_iff]
  rw [normalQuotientUnitOnSections_iff] at h
  intro W e
  obtain ⟨u₁, hu, h₁⟩ := P.naturality f W e
  obtain ⟨v, hv, h₂⟩ := h _ u₁
  let a := pic.map f
  let t := O.obj.map a.base.op s
  let x := pic.obj z
  let y := pic.obj w
  let cell : (⟨x.base, (L.scalar x.base t).obj x.fiber⟩ : (Quot(J, O, d)).CoGrothendieck) ⟶
      ⟨y.base, (L.scalar y.base s).obj y.fiber⟩ :=
    ⟨a.base, (L.scalar x.base t).map a.fiber ≫ (L.scalarRestriction a.base s).inv.app y.fiber⟩
  let p₀ := (P.sections z).hom.app (op W) (ULift.up e)
  let p := Gen(x.base, t, x.fiber, W, p₀)
  let W₁ := (Over.map (cell ≫ b).base).obj W
  let W₂ := (Over.map b.base).obj ((Over.map a.base).obj W)
  have he : W₁ = W₂ := Functor.congr_obj (Over.mapComp_eq a.base b.base) W
  have hgen : Sec(cell.fiber, W) p =
      Gen(y.base, s, y.fiber, (Over.map a.base).obj W, Sec(a.fiber, W) p₀) := by
    let ρ := L.scalarRestriction a.base s
    have hm := quotientScalar_map_gen O d L l x.base t a.fiber W p₀
    have hr := quotientScalarRestriction_gen O d L l hl a.base s y.fiber W
      (Sec(a.fiber, W) p₀)
    refine (congrArg (Sec(ρ.inv.app y.fiber, W)) (hm.trans hr.symm)).trans ?_
    let v₀ := Gen(y.base, s, y.fiber, (Over.map a.base).obj W, Sec(a.fiber, W) p₀)
    exact congrArg (fun k => Sec(k, W) v₀) (ρ.hom_inv_id_app y.fiber)
  let q := Sec((cell ≫ b).fiber, W) p
  have hq : HEq q ((P.sections w').hom.app (op W₂) (ULift.up v)) := by
    refine (quotientTotalSection_comp cell b W p).trans (heq_of_eq ?_)
    exact (congrArg (Sec(b.fiber, (Over.map a.base).obj W)) (hgen.trans
      (congrArg (fun t' => Gen(y.base, s, y.fiber, (Over.map a.base).obj W, t')) h₁.symm))).trans h₂.symm
  have aux : ∀ (X : Over (pic.obj w').base) (l : W₁ = X)
      (b : (Over.post tests ⋙ Over.map (P.base.inv.app w')).obj X ⟶ Over.mk (geom.obj w').fiber.π),
      HEq q ((P.sections w').hom.app (op X) (ULift.up b)) →
      ∃ b' : (Over.post tests ⋙ Over.map (P.base.inv.app w')).obj W₁ ⟶ Over.mk (geom.obj w').fiber.π,
        HEq b'.left b.left ∧ (P.sections w').hom.app (op W₁) (ULift.up b') = q := by
    rintro _ rfl b hb
    exact ⟨b, HEq.rfl, (eq_of_heq hb).symm⟩
  obtain ⟨b, hb, hb'⟩ := aux W₂ he v hq
  refine ⟨b, (eq_of_heq hb).trans (hv.trans ?_), hb'⟩
  erw [hu, Category.assoc]

end

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardScalarRestriction_hprime {Base : Scheme.{0}}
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
    ∀ (z w : W) (f : z ⟶ w) (s : Γ(w.base, ⊤))
      (hRes : r z (f.base.appTop s) = Oq.obj.map (G.functor.map f).base.op (r w s)),
      normalQuotientUnitOnSections g z ⟨w.base, (A.m w.base s).obj w.fiber⟩
        (sm.unit z (f.base.appTop s) ≫
          normalQuotientCarrierMap ((conormalQuotientTotal d).map
            (normalActionScaledArrow A f s)))
        (normalPicardScaledArrowFrom M (G.functor.map f) (r w s) (r z (f.base.appTop s)) hRes ≫
          (a w s).inv) (fun W₀ t => ((l.chi (G.functor.obj z).base (r z (f.base.appTop s))).inv.app (G.functor.obj z).fiber).toIso.hom.hom.hom.app (op W₀) (((G.functor.obj z).fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map (_root_.SheafOfModules.sliceSMul dual.left (G.functor.obj z).base (r z (f.base.appTop s))))).hom.app (op W₀) t)) := by
  intro O J B Oq Flq toFlat dual ad K Z real W G g M A sm tests l hl laws r v r₀ hv hr₀ hr a ha
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  have : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  haveI : tests.IsEquivalence := (normalSheafChartTests_site F site q sameScheme).1
  intro z w f s hRes
  have hnat := normalQuotientUnitsNatural_eq (conormalQuotientTotal d) f
    (normalActionScaledArrow A f s) (sm.unit z (f.base.appTop s)) (sm.unit w s)
    (sm.naturality f s)
  rw [← hnat]
  exact normalQuotientUnitOnSections_restrict Oq dual M l hl g f (sm.unit w s)
    (r w s) (r z (f.base.appTop s)) hRes (a w s).inv (ha w s).2

end CotangentLocal
end HodgeAtoms.Stack

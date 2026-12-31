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

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

/-- Two over-objects identified in pairs transport the same underlying arrow
between the identified schemes. -/
theorem chartForwardTransportSquare {C : Type*} [Category C] {U X Y : C}
    {A B A' B' : Over U} (i : A' = A) (j : B' = B)
    (f : A ⟶ B) (g : A' ⟶ B') (k : X ⟶ Y)
    {a : A.left = X} {b : B.left = Y} {a' : A'.left = X} {b' : B'.left = Y}
    (h : eqToHom a.symm ≫ f.left ≫ eqToHom b = k)
    (h' : eqToHom a'.symm ≫ g.left ≫ eqToHom b' = k) :
    (eqToIso i).inv ≫ g = f ≫ (eqToIso j).inv := by
  subst A' B' X Y
  apply Over.OverMorphism.ext
  simpa using h'.trans h.symm

theorem chartForwardBaseSquare {C D : Type*} [Category* C] [Category* D]
    (T : C ⥤ D) [T.Faithful] {x y x' y' : C}
    {a b a' b' : D} (i : x' ≅ x) (j : y' ≅ y) (f : x ⟶ y) (f' : x' ⟶ y')
    (p : T.obj x ≅ a) (q : T.obj y ≅ b) (p' : T.obj x' ≅ a') (q' : T.obj y' ≅ b')
    (u : a' ≅ a) (v : b' ≅ b) (g : a ⟶ b) (g' : a' ⟶ b')
    (hi : T.map i.hom ≫ p.hom = p'.hom ≫ u.hom)
    (hj : T.map j.hom ≫ q.hom = q'.hom ≫ v.hom)
    (hf : T.map f ≫ q.hom = p.hom ≫ g)
    (hf' : T.map f' ≫ q'.hom = p'.hom ≫ g')
    (hm : u.inv ≫ g' = g ≫ v.inv) :
    i.inv ≫ f' = f ≫ j.inv := by
  have hi' : T.map i.inv ≫ p'.hom = p.hom ≫ u.inv := by
    apply (cancel_mono u.hom).mp
    rw [Category.assoc, ← hi, ← Category.assoc, ← T.map_comp, Iso.inv_hom_id, T.map_id,
      Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hj' : T.map j.inv ≫ q'.hom = q.hom ≫ v.inv := by
    apply (cancel_mono v.hom).mp
    rw [Category.assoc, ← hj, ← Category.assoc, ← T.map_comp, Iso.inv_hom_id, T.map_id,
      Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply T.map_injective
  apply (cancel_mono q'.hom).mp
  rw [T.map_comp, T.map_comp, Category.assoc, hf', ← Category.assoc, hi',
    Category.assoc, hm, ← Category.assoc, ← hf, Category.assoc, ← hj', Category.assoc]

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardScalarRestriction_key {Base : Scheme.{0}}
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
          (a w s).inv) (fun W₀ t => ((l.chi (G.functor.obj z).base (r z (f.base.appTop s))).inv.app (G.functor.obj z).fiber).toIso.hom.hom.hom.app (op W₀) (((G.functor.obj z).fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map (_root_.SheafOfModules.sliceSMul dual.left (G.functor.obj z).base (r z (f.base.appTop s))))).hom.app (op W₀) t)) →
      (a z (f.base.appTop s)).inv ≫ G.functor.map (normalActionScaledArrow A f s) =
        normalPicardScaledArrowFrom M (G.functor.map f) (r w s) (r z (f.base.appTop s)) hRes ≫
          (a w s).inv := by
  intro O J B Oq Flq toFlat dual ad K Z real W G g M A sm tests l hl laws r v r₀ hv hr₀ hr a ha
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  have : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  haveI : tests.IsEquivalence := (normalSheafChartTests_site F site q sameScheme).1
  intro z w f s hRes hright
  have hcompbase : ∀ {x y z₁ : K.CoGrothendieck} (φ : x ⟶ y) (ψ : y ⟶ z₁),
      (φ ≫ ψ).base = φ.base ≫ ψ.base := fun φ ψ => rfl
  have hscaled_base : (normalPicardScaledArrowFrom M (G.functor.map f) (r w s)
      (r z (f.base.appTop s)) hRes).base = (G.functor.map f).base := by
    simp only [normalPicardScaledArrowFrom_eq]
  have ha1z : tests.map (a z (f.base.appTop s)).hom.base ≫ g.base.inv.app z =
      g.base.inv.app ⟨z.base, (A.m z.base (f.base.appTop s)).obj z.fiber⟩ ≫
        (eqToIso (sm.overTest z (f.base.appTop s))).hom := (ha z (f.base.appTop s)).1
  have ha1w : tests.map (a w s).hom.base ≫ g.base.inv.app w =
      g.base.inv.app ⟨w.base, (A.m w.base s).obj w.fiber⟩ ≫
        (eqToIso (sm.overTest w s)).hom := (ha w s).1
  have hnatf : tests.map (G.functor.map f).base ≫ g.base.inv.app w =
      g.base.inv.app z ≫ ((conormalQuotientTotal d).map f).base :=
    g.base.inv.naturality f
  have hnatfs : tests.map (G.functor.map (normalActionScaledArrow A f s)).base ≫
        g.base.inv.app ⟨w.base, (A.m w.base s).obj w.fiber⟩ =
      g.base.inv.app ⟨z.base, (A.m z.base (f.base.appTop s)).obj z.fiber⟩ ≫
        ((conormalQuotientTotal d).map (normalActionScaledArrow A f s)).base :=
    g.base.inv.naturality _
  have hmid : (eqToIso (sm.overTest z (f.base.appTop s))).inv ≫
        ((conormalQuotientTotal d).map (normalActionScaledArrow A f s)).base =
      ((conormalQuotientTotal d).map f).base ≫ (eqToIso (sm.overTest w s)).inv := by
    have hgeomf : eqToHom z.fiber.2.symm ≫ ((conormalQuotientTotal d).map f).base.left ≫
        eqToHom w.fiber.2 = f.base :=
      HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ f
    have hgeomfs : eqToHom (⟨z.base, (A.m z.base (f.base.appTop s)).obj z.fiber⟩ : W).fiber.2.symm ≫
          ((conormalQuotientTotal d).map (normalActionScaledArrow A f s)).base.left ≫
          eqToHom (⟨w.base, (A.m w.base s).obj w.fiber⟩ : W).fiber.2 =
        (normalActionScaledArrow A f s).base :=
      HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ _
    have hfbase : (normalActionScaledArrow A f s).base = f.base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base
        (normalActionScaledArrow_apply (B := A) (f := f) (s := s))
    exact chartForwardTransportSquare (sm.overTest z (f.base.appTop s)) (sm.overTest w s)
      _ _ f.base (a := z.fiber.2) (b := w.fiber.2)
      (a' := (⟨z.base, (A.m z.base (f.base.appTop s)).obj z.fiber⟩ : W).fiber.2)
      (b' := (⟨w.base, (A.m w.base s).obj w.fiber⟩ : W).fiber.2) hgeomf (hgeomfs.trans hfbase)
  have hb : ((a z (f.base.appTop s)).inv ≫
        G.functor.map (normalActionScaledArrow A f s)).base =
      (normalPicardScaledArrowFrom M (G.functor.map f) (r w s) (r z (f.base.appTop s)) hRes ≫
        (a w s).inv).base := by
    rw [hcompbase, hcompbase, hscaled_base]
    exact chartForwardBaseSquare tests
      ((Pseudofunctor.CoGrothendieck.forget K).mapIso (a z (f.base.appTop s)))
      ((Pseudofunctor.CoGrothendieck.forget K).mapIso (a w s))
      (G.functor.map f).base (G.functor.map (normalActionScaledArrow A f s)).base
      (g.base.symm.app z) (g.base.symm.app w)
      (g.base.symm.app ⟨z.base, (A.m z.base (f.base.appTop s)).obj z.fiber⟩)
      (g.base.symm.app ⟨w.base, (A.m w.base s).obj w.fiber⟩)
      (eqToIso (sm.overTest z (f.base.appTop s))) (eqToIso (sm.overTest w s))
      _ _ ha1z ha1w hnatf hnatfs hmid
  let genZ : ∀ W₀ : Over (G.functor.obj z).base,
      (G.functor.obj z).fiber.torsor.sheaf.obj.obj (op W₀) →
      ((M.scalar (G.functor.obj z).base (r z (f.base.appTop s))).obj
        (G.functor.obj z).fiber).torsor.sheaf.obj.obj (op W₀) :=
    fun W₀ t => ((l.chi (G.functor.obj z).base (r z (f.base.appTop s))).inv.app
        (G.functor.obj z).fiber).toIso.hom.hom.hom.app (op W₀)
      (((G.functor.obj z).fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map
        (_root_.SheafOfModules.sliceSMul dual.left (G.functor.obj z).base
          (r z (f.base.appTop s))))).hom.app (op W₀) t)
  have hpost := normalQuotientUnitOnSections_post g z
    ⟨z.base, (A.m z.base (f.base.appTop s)).obj z.fiber⟩ (sm.unit z (f.base.appTop s))
    (a z (f.base.appTop s)).inv genZ (ha z (f.base.appTop s)).2
    (normalActionScaledArrow A f s)
  exact normalPointSection_ext g z ⟨w.base, (A.m w.base s).obj w.fiber⟩
    (sm.unit z (f.base.appTop s) ≫
      normalQuotientCarrierMap ((conormalQuotientTotal d).map
        (normalActionScaledArrow A f s)))
    ((a z (f.base.appTop s)).inv ≫ G.functor.map (normalActionScaledArrow A f s))
    (normalPicardScaledArrowFrom M (G.functor.map f) (r w s) (r z (f.base.appTop s)) hRes ≫
      (a w s).inv) genZ hb hpost hright

end CotangentLocal
end HodgeAtoms.Stack

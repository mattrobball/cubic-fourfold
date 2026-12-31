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

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardScalarRestriction_hRes {Base : Scheme.{0}}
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
    ∀ (z w : W) (f : z ⟶ w) (s : Γ(w.base, ⊤)),
      r z (f.base.appTop s) = Oq.obj.map (G.functor.map f).base.op (r w s) := by
  intro O J B Oq Flq toFlat dual ad K Z real W G g M A sm tests l hl laws r v r₀ hv hr₀ hr a ha
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  have : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  intro z w f s
  have hz' : (real.choose.hom.app (op (G.functor.obj z).base) (r z (f.base.appTop s))).down =
      ((g.base.inv.app z).left ≫ eqToHom z.fiber.2).appTop (f.base.appTop s) := by
    have hz := hr z (f.base.appTop s)
    rw [hv z, hr₀ z] at hz
    exact hz
  have hw' : (real.choose.hom.app (op (G.functor.obj w).base) (r w s)).down =
      ((g.base.inv.app w).left ≫ eqToHom w.fiber.2).appTop s := by
    have hw := hr w s
    rw [hv w, hr₀ w] at hw
    exact hw
  have hn' : (real.choose.hom.app (op (G.functor.obj z).base)
        (Oq.obj.map (G.functor.map f).base.op (r w s))).down =
      (tests.map (G.functor.map f).base).left.appTop
        ((real.choose.hom.app (op (G.functor.obj w).base) (r w s)).down) := by
    have hn := congrArg ULift.down
      (ConcreteCategory.congr_hom (real.choose.hom.naturality (G.functor.map f).base.op) (r w s))
    exact hn
  have happTop_comp : ∀ {X Y Z₁ : Scheme.{0}} (φ : X ⟶ Y) (ψ : Y ⟶ Z₁) (t : Γ(Z₁, ⊤)),
      (φ ≫ ψ).appTop t = φ.appTop (ψ.appTop t) := by
    intro X Y Z₁ φ ψ t
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hgeom : eqToHom z.fiber.2.symm ≫ ((conormalQuotientTotal d).map f).base.left ≫
      eqToHom w.fiber.2 = f.base :=
    HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ f
  have hnat' : (tests.map (G.functor.map f).base).left ≫ (g.base.inv.app w).left =
      (g.base.inv.app z).left ≫ ((conormalQuotientTotal d).map f).base.left := by
    have h := congrArg (fun φ => φ.left) (g.base.inv.naturality f)
    exact h
  have hdown : (real.choose.hom.app (op (G.functor.obj z).base) (r z (f.base.appTop s))).down =
      (real.choose.hom.app (op (G.functor.obj z).base)
        (Oq.obj.map (G.functor.map f).base.op (r w s))).down := by
    rw [hz', hn', hw']
    calc ((g.base.inv.app z).left ≫ eqToHom z.fiber.2).appTop (f.base.appTop s)
        = (g.base.inv.app z).left.appTop
            (((conormalQuotientTotal d).map f).base.left.appTop
              ((eqToHom w.fiber.2).appTop s)) := by
          rw [happTop_comp]
          congr 1
          rw [← hgeom, happTop_comp, happTop_comp, ← happTop_comp]
          simp
          try rfl
      _ = ((g.base.inv.app z).left ≫ ((conormalQuotientTotal d).map f).base.left).appTop
            ((eqToHom w.fiber.2).appTop s) := by
          rw [happTop_comp]
          rfl
      _ = ((tests.map (G.functor.map f).base).left ≫ (g.base.inv.app w).left).appTop
            ((eqToHom w.fiber.2).appTop s) := by
          rw [hnat']
          rfl
      _ = (tests.map (G.functor.map f).base).left.appTop
            (((g.base.inv.app w).left ≫ eqToHom w.fiber.2).appTop s) := by
          rw [happTop_comp, happTop_comp]
          rfl
  have happ : real.choose.hom.app (op (G.functor.obj z).base) (r z (f.base.appTop s)) =
      real.choose.hom.app (op (G.functor.obj z).base)
        (Oq.obj.map (G.functor.map f).base.op (r w s)) :=
    ULift.down_injective hdown
  have hinv : ∀ t, real.choose.inv.app (op (G.functor.obj z).base)
      (real.choose.hom.app (op (G.functor.obj z).base) t) = t := by
    intro t
    simp only [← ConcreteCategory.comp_apply, Iso.hom_inv_id_app, ConcreteCategory.id_apply]
  calc r z (f.base.appTop s)
      = real.choose.inv.app (op (G.functor.obj z).base)
          (real.choose.hom.app (op (G.functor.obj z).base) (r z (f.base.appTop s))) :=
        (hinv _).symm
    _ = real.choose.inv.app (op (G.functor.obj z).base)
          (real.choose.hom.app (op (G.functor.obj z).base)
            (Oq.obj.map (G.functor.map f).base.op (r w s))) := congrArg _ happ
    _ = Oq.obj.map (G.functor.map f).base.op (r w s) := hinv _

end CotangentLocal
end HodgeAtoms.Stack

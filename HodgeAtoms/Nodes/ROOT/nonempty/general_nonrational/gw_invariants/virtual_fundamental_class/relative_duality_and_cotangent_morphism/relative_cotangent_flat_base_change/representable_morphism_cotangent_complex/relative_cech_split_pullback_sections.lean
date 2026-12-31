module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

set_option autoImplicit false

universe u

private noncomputable def spModPbDefEquiv {W A : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W))) (q : A ⟶ W) :
    chartSections ((spModPbDef q).obj MW) ≃ chartSections ((spModPb q).obj MW) :=
  let iso := eqToIso (Functor.congr_obj (spModPbDef_eq q) MW)
  { toFun := iso.hom.val.app (op (identityChart A))
    invFun := iso.inv.val.app (op (identityChart A))
    left_inv := fun z => by
      have hz := sheafMod_hom_apply iso.hom_inv_id (op (identityChart A)) z
      rw [Stacks.Root.SheafOfModules.comp_val_app_apply,
        Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply] at hz
      exact hz
    right_inv := fun z => by
      have hz := sheafMod_hom_apply iso.inv_hom_id (op (identityChart A)) z
      rw [Stacks.Root.SheafOfModules.comp_val_app_apply,
        Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply] at hz
      exact hz }

private theorem spSectionPullback_split_def
    {W U E : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (p : U ⟶ W) (d₀ d₁ : E ⟶ U) (pE : E ⟶ W) (σ : W ⟶ U) (g : U ⟶ E)
    (hd₀ : d₀ ≫ p = pE) (hd₁ : d₁ ≫ p = pE)
    (hσ : σ ≫ p = 𝟙 W) (hg₀ : g ≫ d₀ = 𝟙 U) (hg₁ : g ≫ d₁ = p ≫ σ)
    {SW SU SE : Type (u + 1)}
    (eW : SW ≃ chartSections MW)
    (eU : SU ≃ chartSections ((spModPbDef p).obj MW))
    (eE : SE ≃ chartSections ((spModPbDef pE).obj MW))
    (pb : SW → SU) (res₀ res₁ : SU → SE)
    (hpb : ∀ x, eU (pb x) = spSectionPullbackDef p (eW x))
    (hres₀ : ∀ y, eE (res₀ y) = spCompApp MW d₀ hd₀ (eU y))
    (hres₁ : ∀ y, eE (res₁ y) = spCompApp MW d₁ hd₁ (eU y)) :
    ∃ (s : SU → SW) (r : SE → SU),
      (∀ x, s (pb x) = x) ∧
      (∀ y, r (res₀ y) = y) ∧
      (∀ y, r (res₁ y) = pb (s y)) :=
  spSectionPullback_split MW p d₀ d₁ pE σ g hd₀ hd₁ hσ hg₀ hg₁
    eW (eU.trans (spModPbDefEquiv MW p)) (eE.trans (spModPbDefEquiv MW pE))
    pb res₀ res₁
    (fun x => (congrArg (spModPbDefEquiv MW p) (hpb x)).trans
      (spSectionPullbackDef_hom p (eW x)))
    (fun y => (congrArg (spModPbDefEquiv MW pE) (hres₀ y)).trans
      (spCompApp_hom MW d₀ hd₀ (eU y)))
    (fun y => (congrArg (spModPbDefEquiv MW pE) (hres₁ y)).trans
      (spCompApp_hom MW d₁ hd₁ (eU y)))

private theorem spCompApp_cast_lift {X S : StackInGroupoids.{u}}
    {hS : IsAlgebraicStack S} {f : StackInGroupoids.Hom X S}
    {hf : IsRepresentableWith (fun _ _ _ => True) f}
    {a : SmoothAtlas S.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {U E : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {SU SE : Type (u + 1)}
    {MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W.V))}
    {p : relativeCechEtaleLift hS f hf a U W}
    {d₁ : E ⟶ U}
    {eE : ∀ q : relativeCechEtaleLift hS f hf a E W,
      SE ≃ chartSections ((spModPbDef q.liftedMap).obj MW)}
    {p₀ p₁ : relativeCechEtaleLift hS f hf a E W}
    {res₁ : SU → SE} {u₀ : SU → chartSections ((spModPbDef p.liftedMap).obj MW)}
    (hm : p₁ = p₀)
    (hd : d₁.hom.left ≫ p.liftedMap = p₁.liftedMap)
    (hr : ∀ y, eE p₁ (res₁ y) = spCompApp MW d₁.hom.left hd (u₀ y)) :
    ∃ hd' : d₁.hom.left ≫ p.liftedMap = p₀.liftedMap,
      ∀ y, eE p₀ (res₁ y) = spCompApp MW d₁.hom.left hd' (u₀ y) := by
  subst hm
  exact ⟨hd, hr⟩

/-- Pullback along a section and its graph splits the two restriction maps on
sections of the scalar-extended inverse image. The lift identifications are
chosen once, before the module. -/
@[blueprint "relative_cech_split_pullback_sections"]
theorem relativeCechSplitPullbackSections
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let P := relativeCechEtalePullbackRepresentable hS f hf a
    let ε := relativeCotangentAugmentation hS f hf a hX
    let J := etaleTopology X.toSchPseudofunctor
    let O := structureSheafCommRing X.toSchPseudofunctor
    let R := SimplicialSpaceEtaleSite.structureSheaf D
    ∃ e : ∀ W, (ε.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj ≅ P W,
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf O))
        (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (U E : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U W)
        (d₀ d₁ : E ⟶ U) (σ : W.V ⟶ U.obj.left) (g : U.obj.left ⟶ E.obj.left),
      (P W).map d₀.op p = (P W).map d₁.op p →
      σ ≫ p.liftedMap = 𝟙 W.V →
      g ≫ d₀.hom.left = 𝟙 U.obj.left →
      g ≫ d₁.hom.left = p.liftedMap ≫ σ →
      let N := (modulePullback O R ε).obj M
      let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})
      let B := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose (SimplicialSpaceEtaleSite.topology D) (forget AddCommGrpCat.{u + 1})).obj N
      let μ := (modulePullbackDirectImageAdjunction O R ε).unit.app M
      let h := Functor.congr_obj (moduleDirectImage_comp_underlying (R := O) (S := R) ε) N
      let η := F.map μ ≫ eqToHom h
      let tr := ((ε.geometric.adj.homEquiv
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W)) B).trans
        (((sheafificationAdjunction J (Type (u + 1))).homEquiv
          (yoneda.obj W) (ε.geometric.R.obj B)).trans yonedaEquiv)).symm
      let pb := fun x : (F.obj M).obj.obj (op W) =>
        ((e W).inv ≫ (tr (η.hom.app (op W) x)).hom).app (op U) p
      ∃ (s : B.obj.obj (op U) → (F.obj M).obj.obj (op W))
        (r : B.obj.obj (op E) → B.obj.obj (op U)),
        (∀ x, s (pb x) = x) ∧
        (∀ y, r (B.obj.map d₀.op y) = y) ∧
        (∀ y, r (B.obj.map d₁.op y) = pb (s y)) := by
  intro D P ε J O R
  let hc := relativeCechIdentityChartComparison hS f hf a hX
  let e := hc.choose
  have hcomp := hc.choose_spec
  refine Exists.intro e ?_
  intro M W U E p d₀ d₁ σ g hmatch hσ hg₀ hg₁ N F B μ h η tr pb
  have hMW := hcomp M W
  let eW := hMW.choose
  have hMW₁ := hMW.choose_spec
  let eU := hMW₁.choose
  have hpb := hMW₁.choose_spec.1
  have hres := hMW₁.choose_spec.2
  have h0 := hres U E p d₀
  let hd₀ := h0.choose
  have hres₀ := h0.choose_spec
  have h1 := hres U E p d₁
  let hd₁_raw := h1.choose
  have hres₁_raw := h1.choose_spec
  have hmatch' : (P W).map d₁.op p = (P W).map d₀.op p := hmatch.symm
  have h1c := spCompApp_cast_lift (eE := eU E) hmatch' hd₁_raw hres₁_raw
  let hd₁ := h1c.choose
  have hres₁ := h1c.choose_spec
  dsimp only [pb]
  apply spSectionPullback_split_def ((restrictChartFunctor hX W).obj M)
    p.liftedMap d₀.hom.left d₁.hom.left ((P W).map d₀.op p).liftedMap σ g
  case hσ => exact hσ
  case hg₀ => exact hg₀
  case hg₁ => exact hg₁
  case hd₀ => exact hd₀
  case hd₁ => exact hd₁
  case eW => dsimp only [D, P, ε, J, O, R, N, F, B]; exact eW
  case eU => dsimp only [D, P, ε, J, O, R, N, F, B]; exact eU U p
  case eE => dsimp only [D, P, ε, J, O, R, N, F, B]; exact eU E ((P W).map d₀.op p)
  case hpb =>
    dsimp only [id, e, eW, eU, D, P, ε, J, O, R, N, F, B, μ, h, η, tr] at hpb ⊢
    intro x
    convert hpb U p x using 1
  case hres₀ =>
    dsimp only [id, eU, D, P, ε, J, O, R, N, F, B] at hres₀ ⊢
    exact hres₀
  case hres₁ =>
    dsimp only [id, eU, D, P, ε, J, O, R, N, F, B] at hres₁ ⊢
    exact hres₁

end HodgeAtoms.Stack

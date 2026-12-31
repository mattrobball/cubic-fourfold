module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.ring_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_global_functions

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A bijection of lifted sections carries one operation to another when a
composite of four maps respecting the operations identifies it with an injective map. -/
theorem chartFlatEval_intertwine {A B C D : Type 1} {P Q : Type}
    (u : A → B) (t : B → C) (c : C → D) (j : D → ULift.{1} Q)
    (e : ULift.{1} P ≃ A) (n : P → Q)
    (sA : A → A) (sB : B → B) (sC : C → C) (sD : D → D) (sP : P → P) (sQ : Q → Q)
    (hu : ∀ x, u (sA x) = sB (u x))
    (ht : ∀ x, t (sB x) = sC (t x))
    (hc : ∀ x, c (sC x) = sD (c x))
    (hj : ∀ x, j (sD x) = ULift.up (sQ (j x).down))
    (hn : ∀ x, sQ (n x) = n (sP x))
    (hi : Function.Injective n)
    (hs : ∀ x, j (c (t (u (e (ULift.up x))))) = ULift.up (n x)) :
    ∀ x, e (ULift.up (sP x)) = sA (e (ULift.up x)) := by
  intro x
  obtain ⟨⟨z⟩, hz⟩ := e.surjective (sA (e ⟨x⟩))
  rw [← hz]
  apply congrArg e
  apply ULift.ext
  apply hi
  have hz' := hs z
  rw [hz, hu, ht, hc, hj, hs] at hz'
  exact (hn x).symm.trans (congrArg ULift.down hz')

/-- Pullback of a section to a smaller open is semilinear for the pullback of functions. -/
theorem pullbackSectionsLE_smul_apply {X Y : Scheme.{0}} (g : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ U) (a : Γ(X, U)) (s : Γ(M, U)) :
    g.pullbackSectionsLE M U V h (a • s) =
      (g.appLE U V h).hom a • g.pullbackSectionsLE M U V h s :=
  LinearMap.map_smulₛₗ (g.pullbackSectionsLE M U V h) a s

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the product of a function and a section to a flat test given by a map of schemes
is the product of the pullbacks. -/
theorem chartNativeFlatOpenSection_smul_mk
    {A U U' : Scheme.{0}} (hU : U' = U)
    (f : A ⟶ U') (M : QuasicoherentSheaf U) (W : U.Opens)
    (o : IsOpenImmersion (Over.mk f).hom) (range : HEq (Over.mk f).hom.opensRange W)
    (hBaseW : A = (AlgebraicGeometry.Scheme.Opens.toScheme W))
    (hHom : f = eqToHom hBaseW ≫ W.ι ≫ eqToHom hU.symm)
    (a : U.ringCatSheaf.obj.obj (op W)) (s : M.obj.val.obj (op W)) :
    (show (Scheme.bigRingCatSheaf U').obj.obj (op (Over.mk f)) from
      (Scheme.Γ.map (eqToHom hBaseW).op).hom ((U.restrictFunctorΓ.inv.app (op W)).hom a)) •
        chartNativeFlatOpenSection hU (Over.mk f) M W o range s =
      chartNativeFlatOpenSection hU (Over.mk f) M W o range (a • s) := by
  cases hU
  cases hBaseW
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hHom
  subst hHom
  have hV : (⊤ : (AlgebraicGeometry.Scheme.Opens.toScheme W).Opens) ≤ W.ι ⁻¹ᵁ W := by
    simp
  rw [chartNativeFlatOpenSection_rfl (Over.mk W.ι) M W o range s hV,
    chartNativeFlatOpenSection_rfl (Over.mk W.ι) M W o range (a • s) hV]
  refine Eq.trans ?_ (pullbackSectionsLE_smul_apply W.ι M.obj W ⊤ hV a s).symm
  refine congrArg (fun r : Γ((AlgebraicGeometry.Scheme.Opens.toScheme W), ⊤) =>
    r • Scheme.Hom.pullbackSectionsLE W.ι M.obj W ⊤ hV s) ?_
  change (Scheme.Γ.map (𝟙 (op (AlgebraicGeometry.Scheme.Opens.toScheme W)))).hom ((U.restrictFunctorΓ.inv.app (op W)).hom a) =
    (W.ι.appLE W ⊤ hV).hom a
  rw [Scheme.Γ.map_id]
  exact restrictFunctorΓ_inv_app_apply W hV a

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a section to a flat test over an open immersion carries multiplication
by a function on the open to multiplication by its pullback. -/
theorem chartNativeFlatOpenSection_smul {U U' : Scheme.{0}} (h : U' = U) (V : Over U')
    (M : QuasicoherentSheaf U) (W : U.Opens) (o : IsOpenImmersion V.hom)
    (range : HEq V.hom.opensRange W)
    (hBase : V.left = AlgebraicGeometry.Scheme.Opens.toScheme W)
    (hHom : V.hom = eqToHom hBase ≫ W.ι ≫ eqToHom h.symm)
    (a : U.ringCatSheaf.obj.obj (op W)) (s : M.obj.val.obj (op W)) :
    (show (Scheme.bigRingCatSheaf U').obj.obj (op V) from
      (Scheme.Γ.map (eqToHom hBase).op).hom ((U.restrictFunctorΓ.inv.app (op W)).hom a)) •
        chartNativeFlatOpenSection h V M W o range s =
      chartNativeFlatOpenSection h V M W o range (a • s) :=
  chartNativeFlatOpenSection_smul_mk h V.hom M W o range hBase hHom a s

/-- The comparison of the underlying sheaf of the Zariski restriction is the identity on sections. -/
theorem etaleZariskiUnderlying_apply (U : Scheme.{0})
    (E : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (W : U.Opens) (z : (schemeEtaleZariskiModulePresheaf U E).obj (op W)) :
    let Y := (schemeStack U).toSchPseudofunctor
    let trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opensSite := zariskiRestrictionSiteFunctor Y U trivialChart.v trivialChart.isEtale
    let opens : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
    let eps := etaleZariskiRingedToposMorphism U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    (uD.hom.app E).hom.app (op (opens.functor.obj W)) z =
      (show E.val.obj (op (opensSite.obj W)) from z) := by
  have eqToIso_sheaf_apply :
      ∀ {D' : Type 2} [Category.{1} D'] {C' : Type 1} [Category.{1} C']
        {J' : GrothendieckTopology C'} {F₁ F₂ : D' ⥤ Sheaf J' (Type 1)}
        (h : F₁ = F₂) (M' : D') (U' : C'ᵒᵖ)
        (x : (F₁.obj M').obj.obj U') (y' : (F₂.obj M').obj.obj U'),
        HEq x y' → ((eqToIso h).hom.app M').hom.app U' x = y' := by
    intro D' _ C' _ J' F₁ F₂ h M' U' x y' hxy
    subst h
    exact eq_of_heq hxy
  intro Y trivialChart opensSite opens eps uD
  exact eqToIso_sheaf_apply (Sheaf.moduleDirectImage_comp_underlying eps) E
    (op (opens.functor.obj W)) z z HEq.rfl

/-- A map that agrees pointwise with one carrying one operation to another carries it as well. -/
theorem map_intertwine_of_eq {A B : Type 1} (u i : A → B) (hu : ∀ z, u z = i z)
    (sA : A → A) (sB : B → B) (h : ∀ y, i (sA y) = sB (i y)) (y : A) :
    u (sA y) = sB (u y) := by
  rw [hu, hu]
  exact h y

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a function on Zariski sections of an étale module is multiplication by its
sheafified value. -/
theorem etaleZariskiSection_smul (U : Scheme.{0})
    (E : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
      (schemeStack U).toSchPseudofunctor))) (W : U.Opens)
    (a : U.ringCatSheaf.obj.obj (op W)) (y : (schemeEtaleZariskiModulePresheaf U E).obj (op W)) :
    let Y := (schemeStack U).toSchPseudofunctor
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let G := zariskiRestrictionSiteFunctor Y U tr.v tr.isEtale
    let gFunc : globalFunctions (G.obj W).V.obj :=
      (representedGlobalSectionsEvaluation (AlgebraicGeometry.Scheme.Opens.toScheme W)).symm
        (U.restrictFunctorΓ.inv.app (op W) a)
    let b : (ringCatSheaf (structureSheafCommRing Y)).obj.obj (op (G.obj W)) :=
      (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj W)) gFunc
    (show E.val.obj (op (G.obj W)) from a • y) = b • (show E.val.obj (op (G.obj W)) from y) := by
  intro Y tr G gFunc b
  exact etaleZariskiDirectImage_smul U E (op (AsSmall.equiv.functor.obj W)) (ULift.up a) y

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from Zariski sections on an open to étale sections carries
multiplication by a function to multiplication by its sheafified value. -/
theorem etaleZariskiUnderlying_smul (U : Scheme.{0})
    (E : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
      (schemeStack U).toSchPseudofunctor))) (W : U.Opens) :
    let Y := (schemeStack U).toSchPseudofunctor
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let G := zariskiRestrictionSiteFunctor Y U tr.v tr.isEtale
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    let u : (schemeEtaleZariskiModulePresheaf U E).obj (op W) → E.val.obj (op (G.obj W)) :=
      fun x => (uD.hom.app E).hom.app (op (AsSmall.equiv.functor.obj W)) x
    ∀ (a : U.ringCatSheaf.obj.obj (op W)) (y : (schemeEtaleZariskiModulePresheaf U E).obj (op W)),
    let gFunc : globalFunctions (G.obj W).V.obj :=
      (representedGlobalSectionsEvaluation (AlgebraicGeometry.Scheme.Opens.toScheme W)).symm
        (U.restrictFunctorΓ.inv.app (op W) a)
    let b : (ringCatSheaf (structureSheafCommRing Y)).obj.obj (op (G.obj W)) :=
      (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj W)) gFunc
    u (a • y) = b • u y := by
  intro Y tr G uD u a y gFunc b
  exact map_intertwine_of_eq u (fun z => (show E.val.obj (op (G.obj W)) from z))
    (etaleZariskiUnderlying_apply U E W) (fun z => a • z) (fun z => b • z)
    (fun z => etaleZariskiSection_smul U E W a z) y

/-- On the slice of a stack at an étale chart, multiplication by the sheafified value of a
function agrees with multiplication on the transported module over the chart. -/
theorem normalChartSliceModules_smul_toSheafify
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (M : SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)))
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
    (gFunc : globalFunctions Q.V.obj)
    (y : ((normalChartSliceModules hX Z).obj M).val.obj (op Q)) :
    let B := (sliceChartFunctor hX Z).obj Q
    let rEt : (ringCatSheaf (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)).obj.obj (op Q) :=
      (toSheafify (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
        (structurePresheaf (ofAlgSpace Z.V).toSchPseudofunctor)).app (op Q) gFunc
    let bSlice : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)).obj.obj (op B) :=
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op B.left) gFunc
    (show M.val.obj (op B) from rEt • y) =
      bSlice • (show M.val.obj (op B) from y) := by
  have presheafOfModules_smul_pushforward :
      ∀ {C' D' : Type 1} [Category.{1} C'] [Category.{1} D']
        {F' : C' ⥤ D'} {R₁ : C'ᵒᵖ ⥤ RingCat.{1}} {R₂ : D'ᵒᵖ ⥤ RingCat.{1}}
        {φ : R₁ ⟶ F'.op ⋙ R₂} {M₁ : PresheafOfModules.{1} R₁}
        {M₂ : PresheafOfModules.{1} R₂}
        (h : M₁ = (PresheafOfModules.pushforward φ).obj M₂) (Q' : C'ᵒᵖ)
        (r : R₁.obj Q') (x : M₁.obj Q') (x' : M₂.obj (F'.op.obj Q')),
        HEq x x' →
          HEq (r • x)
            ((show R₂.obj (F'.op.obj Q') from φ.app Q' r) • x') := by
    intro C' _ D' _ F' R₁ R₂ φ M₁ M₂ h Q' r x x' hx
    subst h
    cases eq_of_heq hx
    rfl
  intro B rEt bSlice
  have hpush : ∀ (r : (ringCatSheaf (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)).obj.obj (op Q)),
      (show M.val.obj (op B) from r • y) =
        (show (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)).obj.obj (op B) from
          (normalChartSliceStructureIso hX Z).inv.hom.app (op Q) r) •
          (show M.val.obj (op B) from y) := fun r =>
    eq_of_heq (presheafOfModules_smul_pushforward
      (normalChartSliceModules_obj_val hX Z M) (op Q) r y y HEq.rfl)
  exact (hpush rEt).trans (congrArg (· • (show M.val.obj (op B) from y))
    (normalChartSliceStructureIso_inv_toSheafify hX Z Q gFunc))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from Zariski sections on an open of the chart to sections on the
slice carries multiplication by a function to multiplication by its sheafified value. -/
theorem chartSliceUnderlying_smul {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (chart : RelativeConeEmbeddingChart p)
    (M : SheafOfModules.{1} (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over
      (normalSheafChartEtaleObject chart).object))) (W : chart.U.Opens) :
    let Z := normalSheafChartEtaleObject chart
    let E := (normalChartSliceModules hX Z.object).obj M
    let U := chart.U
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    let B := (sliceChartFunctor hX Z.object).obj (G.obj W)
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    let u : (schemeEtaleZariskiModulePresheaf U E).obj (op W) → M.val.obj (op B) :=
      fun x => (uD.hom.app E).hom.app (op (AsSmall.equiv.functor.obj W)) x
    ∀ (a : U.ringCatSheaf.obj.obj (op W)) (y : (schemeEtaleZariskiModulePresheaf U E).obj (op W)),
    let gFunc : globalFunctions (G.obj W).V.obj :=
      (representedGlobalSectionsEvaluation (AlgebraicGeometry.Scheme.Opens.toScheme W)).symm
        (U.restrictFunctorΓ.inv.app (op W) a)
    let b : (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z.object)).obj.obj (op B) :=
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op B.left) gFunc
    u (a • y) = b • u y := by
  exact fun a y => (etaleZariskiUnderlying_smul chart.U
    ((normalChartSliceModules hX (normalSheafChartEtaleObject chart).object).obj M) W a y).trans
    (normalChartSliceModules_smul_toSheafify hX (normalSheafChartEtaleObject chart).object M _ _ _)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Sites.CommRingCat
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_comp_id_identity_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

/-- For an open subscheme of `X` viewed in the small étale chart site of the identity chart of `X`,
the chart-to-base scheme morphism is the canonical open immersion. -/
private theorem etaleIdentityChartOpenToBase (X : Scheme.{u}) (U : X.Opens) :
    let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
    let T : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
          A.object) :=
      (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk U.ι)
    schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom source.chart.hom.hom) = U.ι := by
  intro source T
  apply Yoneda.fullyFaithful.map_injective
  dsimp only [schemeChartToBase]
  rw [yoneda.map_preimage]
  ext B f
  rfl

/-- Under the identity chart of `X`, the relative chart-site functor sends the étale inclusion
arrow between two open subschemes to the corresponding arrow of `zariskiRestrictionSiteFunctor`. -/
private theorem etaleIdentityChartMapEq (X : Scheme.{u}) {V U : X.Opens} (i : V ⟶ U) :
    let Y := (schemeStack X).toSchPseudofunctor
    let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
    let G := zariskiRestrictionSiteFunctor Y X source.object.v source.object.isEtale
    let mOf : Scheme.Etale.mk V.ι ⟶ Scheme.Etale.mk U.ι :=
      MorphismProperty.Over.homMk (X.homOfLE i.le) (X.homOfLE_ι i.le)
    let iEt :
        ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk V.ι) :
          InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
            (fun B : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
              B.object)) ⟶
        (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk U.ι) :=
      (schemeEtaleComparisonFunctor X).map mOf
    (relativeChartSiteFunctor source.object).map iEt = G.map i := by
  intro Y source G mOf iEt
  have hrel_φ : ∀ {B₁ B₂ : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
          B.object)}
      (f : B₁ ⟶ B₂),
      EtaleSiteHom.φ ((relativeChartSiteFunctor source.object).map f) = f.hom.φ :=
    fun _ => rfl
  have hzar_φ : ∀ {Y' : SchPseudofunctor.{u}} {U₀ : Scheme.{u}}
      (u : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U₀)).StrongTrans Y')
      (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
      {W₁ W₂ : U₀.Opens} (j : W₁ ⟶ W₂),
      EtaleSiteHom.φ ((zariskiRestrictionSiteFunctor Y' U₀ u hu).map j) =
        AlgSpace.ofScheme.map ((U₀.restrictFunctor ⋙ Over.forget U₀).map j) := by
    intro Y' U₀ u hu W₁ W₂ j
    rfl
  have hφ : EtaleSiteHom.φ ((relativeChartSiteFunctor source.object).map iEt) =
      EtaleSiteHom.φ (G.map i) :=
    (hrel_φ iEt).trans
      ((schemeEtaleComparisonFunctor_map_φ X mOf).trans
        (hzar_φ source.object.v source.object.isEtale i).symm)
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M₁ N₁ : Y.obj ⟨C⟩), Subsingleton (M₁ ⟶ N₁) :=
    fun _ M₁ N₁ => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M₁).down ⟶
        (show ULift (Discrete _) from N₁).down))
  have hhom : ∀ {B₁ B₂ : AlgebraicSpaceEtaleObject Y} (a b : EtaleSiteHom B₁ B₂),
      a.φ = b.φ → a = b := by
    rintro B₁ B₂ ⟨φ₁, α₁⟩ ⟨φ₂, α₂⟩ h
    dsimp at h
    subst h
    exact EtaleSiteHom.ext_α rfl (fun S x => heq_of_eq ((hsub S _ _).elim _ _))
  exact hhom _ _ hφ

/-- Applying a morphism into an étale module realization and unwrapping `ULift` preserves
addition in the target chart-realization fibre. -/
private theorem etaleModuleRealization_hom_map_add
    {V₀ : AlgSpace.{u}} {Z₀ : Scheme.{u}}
    (g₀ : V₀ ⟶ AlgSpace.ofScheme.obj Z₀) (N₀ : Z₀.Modules) (hN₀ : N₀.IsQuasicoherent)
    {F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf V₀⟩}
    (f : F ⟶ etaleModuleRealization V₀ Z₀ g₀ N₀ hN₀)
    (A : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V₀).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace V₀).toSchPseudofunctor => B.object))ᵒᵖ)
    (y₁ y₂ : F.val.obj A) :
    ((f.val.app A (y₁ + y₂)).down :
        Γ((Scheme.Modules.pullback
          (schemeChartToBase A.unop (HodgeAtoms.Stack.ofPresheafHom g₀.hom))).obj N₀, ⊤)) =
      (f.val.app A y₁).down + (f.val.app A y₂).down :=
  congrArg ULift.down ((f.val.app A).hom.map_add y₁ y₂)

/-- Applying a morphism into an étale module realization and unwrapping `ULift` respects scalar
multiplication by chart functions evaluated on the stored scheme chart. -/
private theorem etaleModuleRealization_hom_map_smul
    {V₀ : AlgSpace.{u}} {Z₀ : Scheme.{u}}
    (g₀ : V₀ ⟶ AlgSpace.ofScheme.obj Z₀) (N₀ : Z₀.Modules) (hN₀ : N₀.IsQuasicoherent)
    {F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf V₀⟩}
    (f : F ⟶ etaleModuleRealization V₀ Z₀ g₀ N₀ hN₀)
    (A : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V₀).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace V₀).toSchPseudofunctor => B.object))ᵒᵖ)
    (a : ((chartRealizationStructureRingPresheaf (ofAlgSpace V₀).toSchPseudofunctor) ⋙
      forget₂ CommRingCat RingCat).obj A)
    (y : F.val.obj A) :
    let y' : Γ((Scheme.Modules.pullback
      (schemeChartToBase A.unop (HodgeAtoms.Stack.ofPresheafHom g₀.hom))).obj N₀, ⊤) :=
      (f.val.app A y).down
    ((f.val.app A (a • y)).down :
        Γ((Scheme.Modules.pullback
          (schemeChartToBase A.unop (HodgeAtoms.Stack.ofPresheafHom g₀.hom))).obj N₀, ⊤)) =
      ((representedGlobalSectionsEvaluation A.unop.U)
        (globalFunctionsMap A.unop.chart.inv.hom a)) • y' :=
  congrArg ULift.down ((f.val.app A).hom.map_smul a y)

/-- Naturality of a morphism into an étale module realization, after unwrapping `ULift`,
identifies restriction with `chartRealizationRestriction`. -/
private theorem etaleModuleRealization_hom_naturality_down
    {V₀ : AlgSpace.{u}} {Z₀ : Scheme.{u}}
    (g₀ : V₀ ⟶ AlgSpace.ofScheme.obj Z₀) (N₀ : Z₀.Modules) (hN₀ : N₀.IsQuasicoherent)
    {F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf V₀⟩}
    (f : F ⟶ etaleModuleRealization V₀ Z₀ g₀ N₀ hN₀)
    {A₁ A₂ : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V₀).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace V₀).toSchPseudofunctor => B.object))ᵒᵖ}
    (φ : A₁ ⟶ A₂) (y : F.val.obj A₁) :
    ((f.val.app A₂ (F.val.map φ y)).down :
        Γ((Scheme.Modules.pullback
          (schemeChartToBase A₂.unop (HodgeAtoms.Stack.ofPresheafHom g₀.hom))).obj N₀, ⊤)) =
      chartRealizationRestriction V₀ Z₀ g₀ N₀ hN₀ A₁ A₂ φ
        ((f.val.app A₁ y).down :
          Γ((Scheme.Modules.pullback
            (schemeChartToBase A₁.unop (HodgeAtoms.Stack.ofPresheafHom g₀.hom))).obj N₀, ⊤)) :=
  congrArg ULift.down (ConcreteCategory.congr_hom (f.val.naturality φ) y)

/-- Chart-realization restriction along an arrow of scheme-charted étale objects carries a
pulled-back section of a quasi-coherent module over an open `U` to the pullback of the
restricted section over a smaller open `V`. -/
private theorem chartRealizationRestriction_pullbackSectionsLE
    {V₀ : AlgSpace.{u}} {Z₀ : Scheme.{u}}
    (g₀ : V₀ ⟶ AlgSpace.ofScheme.obj Z₀) (N₀ : Z₀.Modules) (hN₀ : N₀.IsQuasicoherent)
    (B₁ B₂ : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V₀).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace V₀).toSchPseudofunctor => B.object))
    (f₀ : B₂ ⟶ B₁) {V U : Z₀.Opens} (i : V ⟶ U) (m : Γ(N₀, U)) :
    let gT := HodgeAtoms.Stack.ofPresheafHom g₀.hom
    let fA₁ : B₁.U ⟶ Z₀ := schemeChartToBase B₁ gT
    let fA₂ : B₂.U ⟶ Z₀ := schemeChartToBase B₂ gT
    ∀ (hTopU : (⊤ : B₁.U.Opens) ≤ fA₁ ⁻¹ᵁ U)
      (hTopV : (⊤ : B₂.U.Opens) ≤ fA₂ ⁻¹ᵁ V),
      chartRealizationRestriction V₀ Z₀ g₀ N₀ hN₀ (op B₁) (op B₂) f₀.op
        (fA₁.pullbackSectionsLE N₀ U ⊤ hTopU m) =
      fA₂.pullbackSectionsLE N₀ V ⊤ hTopV (N₀.presheaf.map i.op m) := by
  intro gT fA₁ fA₂ hTopU hTopV
  let h₀ : B₂.U ⟶ B₁.U :=
    AlgSpace.ofScheme.preimage (B₂.chart.inv ≫ f₀.hom.φ ≫ B₁.chart.hom)
  have hbase : h₀ ≫ fA₁ = fA₂ :=
    chartRealizationRestrictionBaseCompatibility _ Z₀ (op B₁) (op B₂) f₀.op gT
  have hstep :
      chartRealizationRestriction V₀ Z₀ g₀ N₀ hN₀ (op B₁) (op B₂) f₀.op
        (fA₁.pullbackSectionsLE N₀ U ⊤ hTopU m) =
      ((Scheme.Modules.pullbackCongr hbase).hom.app N₀).app ⊤
        (((Scheme.Modules.pullbackComp h₀ fA₁).hom.app N₀).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction h₀).unit.app
            ((Scheme.Modules.pullback fA₁).obj N₀)).app ⊤
            (fA₁.pullbackSectionsLE N₀ U ⊤ hTopU m))) :=
    rfl
  rw [hstep]
  rw [← Scheme.Hom.pullbackSections_apply h₀ ((Scheme.Modules.pullback fA₁).obj N₀) ⊤
    (fA₁.pullbackSectionsLE N₀ U ⊤ hTopU m)]
  rw [← Scheme.Hom.pullbackSectionsLE_top h₀ ((Scheme.Modules.pullback fA₁).obj N₀)
    (fA₁.pullbackSectionsLE N₀ U ⊤ hTopU m)]
  exact (congrArg (((Scheme.Modules.pullbackCongr hbase).hom.app N₀).app ⊤)
      (Scheme.Hom.pullbackSectionsLE_comp_hom fA₁ N₀ U h₀ ⊤ hTopU h₀.preimage_top.ge m)).trans
    ((Scheme.Hom.pullbackSectionsLE_congr (h₀ ≫ fA₁) N₀ U ⊤ _ hbase m).trans
      (Scheme.Hom.pullbackSectionsLE_map fA₂ N₀ U ⊤ _ i hTopV m).symm)

/-- Evaluation of a morphism from the identity-chart restriction of an étale module to the étale
realization of a quasi-coherent `O_X`-module is additive on sections of the Zariski realization
over each open `U`. -/
private theorem etaleRealizationEvalAdd (X : Scheme.{u})
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)))
    (M : X.Modules) (hM : M.IsQuasicoherent)
    (eChart :
      let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
      (relativeChartRestriction source.object).obj N ⟶
        etaleModuleRealization source.object.V source.U source.chart.hom M hM)
    (U : X.Opens) :
    let Y := (schemeStack X).toSchPseudofunctor
    let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
    let G := zariskiRestrictionSiteFunctor Y X source.object.v source.object.isEtale
    let T : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
          B.object) :=
      (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk U.ι)
    let gT : (ofAlgSpace source.object.V).toSchPseudofunctor.StrongTrans Y :=
      HodgeAtoms.Stack.ofPresheafHom source.chart.hom.hom
    let k : U.toScheme ⟶ X := schemeChartToBase T gT
    let eValN (x : N.val.obj (op (G.obj U))) :
        Γ((Scheme.Modules.pullback k).obj M, ⊤) :=
      ((eChart.val.app (op T)) x).down
    ∀ t₁ t₂ : (schemeEtaleZariskiModulePresheaf X N).obj (op U),
      eValN (t₁ + t₂) = eValN t₁ + eValN t₂ := by
  intro Y source G T gT k eValN t₁ t₂
  have hRelAdd : ∀ {V₀ : AlgebraicSpaceEtaleObject Y}
      {A : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V₀.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace V₀.V).toSchPseudofunctor => B.object)}
      (x y : N.val.obj (op ((relativeChartSiteFunctor V₀).obj A))),
      @Add.add (((relativeChartRestriction V₀).obj N).val.obj (op A)) _ x y = x + y := by
    intro V₀ A x y
    rfl
  obtain ⟨⟨fβ, _, _, _⟩, hβ⟩ := etaleDirectImageSectionsEquiv X N U
  have hfβ : ∀ t, fβ t = t := fun t => hβ t
  have h1 : eValN (t₁ + t₂) = eValN (fβ (t₁ + t₂)) := congrArg eValN (hfβ _).symm
  have h2 : fβ (t₁ + t₂) = fβ t₁ + fβ t₂ := fβ.map_add t₁ t₂
  let y₁ : ((relativeChartRestriction source.object).obj N).val.obj (op T) := fβ t₁
  let y₂ : ((relativeChartRestriction source.object).obj N).val.obj (op T) := fβ t₂
  have h3 : (fβ t₁ + fβ t₂ : N.val.obj (op (G.obj U))) = y₁ + y₂ :=
    (hRelAdd (V₀ := source.object) (A := T) (fβ t₁) (fβ t₂)).symm
  have h4 : eValN (y₁ + y₂) = eValN (fβ t₁) + eValN (fβ t₂) :=
    etaleModuleRealization_hom_map_add source.chart.hom M hM eChart (op T) y₁ y₂
  have h5 : eValN (fβ t₁) + eValN (fβ t₂) = eValN t₁ + eValN t₂ :=
    congrArg₂ (· + ·) (congrArg eValN (hfβ t₁)) (congrArg eValN (hfβ t₂))
  exact h1.trans ((congrArg eValN (h2.trans h3)).trans (h4.trans h5))

/-- Evaluation of a morphism from the identity-chart restriction of an étale module to the étale
realization of a quasi-coherent `O_X`-module is semilinear over `k.appLE U ⊤` on sections of the
Zariski realization over each open `U`. -/
private theorem etaleRealizationEvalSmul (X : Scheme.{u})
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)))
    (M : X.Modules) (hM : M.IsQuasicoherent)
    (eChart :
      let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
      (relativeChartRestriction source.object).obj N ⟶
        etaleModuleRealization source.object.V source.U source.chart.hom M hM)
    (U : X.Opens) :
    let Y := (schemeStack X).toSchPseudofunctor
    let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
    let G := zariskiRestrictionSiteFunctor Y X source.object.v source.object.isEtale
    let T : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
          B.object) :=
      (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk U.ι)
    let gT : (ofAlgSpace source.object.V).toSchPseudofunctor.StrongTrans Y :=
      HodgeAtoms.Stack.ofPresheafHom source.chart.hom.hom
    let k : U.toScheme ⟶ X := schemeChartToBase T gT
    let eValN (x : N.val.obj (op (G.obj U))) :
        Γ((Scheme.Modules.pullback k).obj M, ⊤) :=
      ((eChart.val.app (op T)) x).down
    ∀ (hTop : (⊤ : U.toScheme.Opens) ≤ k ⁻¹ᵁ U)
      (r : Γ(X, U)) (t : (schemeEtaleZariskiModulePresheaf X N).obj (op U)),
      eValN (r • t) = (k.appLE U ⊤ hTop).hom r • eValN t := by
  intro Y source G T gT k eValN hTop r t
  have hk : k = U.ι := etaleIdentityChartOpenToBase X U
  have happLE : k.appLE U ⊤ hTop = X.restrictFunctorΓ.inv.app (op U) := by
    have haux : ∀ (f : U.toScheme ⟶ X) (hf : f = U.ι) (hle : (⊤ : U.toScheme.Opens) ≤ f ⁻¹ᵁ U),
        f.appLE U ⊤ hle = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
      rintro _ rfl _
      rfl
    rw [haux k hk hTop, Scheme.Opens.ι_appLE, Scheme.restrictFunctorΓ_inv_app]
    congr 1
  have hRelSmul : ∀ {V₀ : AlgebraicSpaceEtaleObject Y}
      {A : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V₀.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace V₀.V).toSchPseudofunctor => B.object)}
      (a : ((chartRealizationStructureRingPresheaf (ofAlgSpace V₀.V).toSchPseudofunctor) ⋙
        forget₂ CommRingCat RingCat).obj (op A))
      (x : N.val.obj (op ((relativeChartSiteFunctor V₀).obj A))),
      @SMul.smul _ (((relativeChartRestriction V₀).obj N).val.obj (op A)) _ a x =
        @SMul.smul ((ringCatSheaf (structureSheafCommRing Y)).obj.obj
            (op ((relativeChartSiteFunctor V₀).obj A)))
          (N.val.obj (op ((relativeChartSiteFunctor V₀).obj A))) _
          ((toSheafify (etaleTopology Y) (structurePresheaf Y)).app
            (op ((relativeChartSiteFunctor V₀).obj A)) a) x := by
    intro V₀ A a x
    rfl
  let x : N.val.obj (op (G.obj U)) := t
  let a : globalFunctions (yoneda.obj U.toScheme) :=
    (representedGlobalSectionsEvaluation U.toScheme).symm (X.restrictFunctorΓ.inv.app (op U) r)
  let aR : ((chartRealizationStructureRingPresheaf
      (ofAlgSpace source.object.V).toSchPseudofunctor) ⋙
      forget₂ CommRingCat RingCat).obj (op T) := a
  have h1 : (r • t : (schemeEtaleZariskiModulePresheaf X N).obj (op U)) =
      @SMul.smul ((ringCatSheaf (structureSheafCommRing Y)).obj.obj (op (G.obj U)))
        (N.val.obj (op (G.obj U))) _
        ((toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj U)) a) x :=
    SchemeEtaleZariski.etaleZariskiDirectImage_smul X N (op (AsSmall.equiv.functor.obj U))
      (ULift.up r) x
  let y : ((relativeChartRestriction source.object).obj N).val.obj (op T) := x
  have h2 : @SMul.smul ((ringCatSheaf (structureSheafCommRing Y)).obj.obj (op (G.obj U)))
        (N.val.obj (op (G.obj U))) _
        ((toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj U)) a) x =
      (aR • y : N.val.obj (op (G.obj U))) :=
    (hRelSmul (V₀ := source.object) (A := T) aR x).symm
  have hgi : globalFunctionsMap T.chart.inv.hom a = a :=
    globalFunctionsMap_id_apply (V := yoneda.obj U.toScheme) a
  have ha_eval : representedGlobalSectionsEvaluation U.toScheme
      (globalFunctionsMap T.chart.inv.hom a) = (k.appLE U ⊤ hTop).hom r :=
    (congrArg (representedGlobalSectionsEvaluation U.toScheme) hgi).trans
      (((representedGlobalSectionsEvaluation U.toScheme).apply_symm_apply _).trans
        (congrArg (fun f : Γ(X, U) ⟶ Γ(U.toScheme, ⊤) => f.hom r) happLE.symm))
  let y' : Γ((Scheme.Modules.pullback k).obj M, ⊤) := (eChart.val.app (op T) y).down
  have h4 : eValN (aR • y) =
      ((representedGlobalSectionsEvaluation U.toScheme) (globalFunctionsMap T.chart.inv.hom a)) • y' :=
    etaleModuleRealization_hom_map_smul source.chart.hom M hM eChart (op T) aR y
  exact (congrArg eValN (h1.trans h2)).trans
    (h4.trans (congrArg (fun c : Γ(U.toScheme, ⊤) => c • y') ha_eval))

/-- Restriction of a section of an étale module along `zariskiRestrictionSiteFunctor` for the
identity chart of `X` agrees with restriction along the corresponding étale open inclusion in
the identity-chart restriction of that module. -/
private theorem etaleZariskiMapEqRelativeChartMap (X : Scheme.{u})
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)))
    {V U : X.Opens} (i : V ⟶ U) :
    let Y := (schemeStack X).toSchPseudofunctor
    let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
    let G := zariskiRestrictionSiteFunctor Y X source.object.v source.object.isEtale
    let TU : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
          B.object) :=
      (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk U.ι)
    let TV : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
          B.object) :=
      (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk V.ι)
    let mOf : Scheme.Etale.mk V.ι ⟶ Scheme.Etale.mk U.ι :=
      MorphismProperty.Over.homMk (X.homOfLE i.le) (X.homOfLE_ι i.le)
    let iEt : TV ⟶ TU := (schemeEtaleComparisonFunctor X).map mOf
    ∀ (x : N.val.obj (op (G.obj U))),
      let y : ((relativeChartRestriction source.object).obj N).val.obj (op TU) := x
      N.val.map (G.map i).op x =
        ((relativeChartRestriction source.object).obj N).val.map iEt.op y := by
  intro Y source G TU TV mOf iEt x y
  have hRelMap : ∀ {V₀ : AlgebraicSpaceEtaleObject Y}
      {A₁ A₂ : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V₀.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace V₀.V).toSchPseudofunctor => B.object)}
      (f₀ : A₁ ⟶ A₂) (z : N.val.obj (op ((relativeChartSiteFunctor V₀).obj A₂))),
      ((relativeChartRestriction V₀).obj N).val.map f₀.op z =
        N.val.map ((relativeChartSiteFunctor V₀).map f₀).op z := by
    intro V₀ A₁ A₂ f₀ z
    rfl
  have hmapG : N.val.map (G.map i).op x =
      N.val.map ((relativeChartSiteFunctor source.object).map iEt).op x :=
    congrArg (fun φ : G.obj V ⟶ G.obj U => N.val.map φ.op x)
      (etaleIdentityChartMapEq X i).symm
  exact hmapG.trans (hRelMap (V₀ := source.object) iEt x).symm

/-- A morphism into an étale module realization sends restrictions of sections whose image is a
pulled-back section over an open `U` to the pullback of the restricted section over a smaller
open `V`. -/
private theorem etaleModuleRealization_hom_naturality_pullbackSectionsLE
    {V₀ : AlgSpace.{u}} {Z₀ : Scheme.{u}}
    (g₀ : V₀ ⟶ AlgSpace.ofScheme.obj Z₀) (N₀ : Z₀.Modules) (hN₀ : N₀.IsQuasicoherent)
    {F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf V₀⟩}
    (f : F ⟶ etaleModuleRealization V₀ Z₀ g₀ N₀ hN₀)
    (B₁ B₂ : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V₀).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace V₀).toSchPseudofunctor => B.object))
    (f₀ : B₂ ⟶ B₁) {V U : Z₀.Opens} (i : V ⟶ U)
    (y : F.val.obj (op B₁)) (m : Γ(N₀, U)) :
    let gT := HodgeAtoms.Stack.ofPresheafHom g₀.hom
    let fA₁ : B₁.U ⟶ Z₀ := schemeChartToBase B₁ gT
    let fA₂ : B₂.U ⟶ Z₀ := schemeChartToBase B₂ gT
    ∀ (hTopU : (⊤ : B₁.U.Opens) ≤ fA₁ ⁻¹ᵁ U)
      (hTopV : (⊤ : B₂.U.Opens) ≤ fA₂ ⁻¹ᵁ V),
      ((f.val.app (op B₁) y).down : Γ((Scheme.Modules.pullback fA₁).obj N₀, ⊤)) =
        fA₁.pullbackSectionsLE N₀ U ⊤ hTopU m →
      ((f.val.app (op B₂) (F.val.map f₀.op y)).down :
          Γ((Scheme.Modules.pullback fA₂).obj N₀, ⊤)) =
        fA₂.pullbackSectionsLE N₀ V ⊤ hTopV (N₀.presheaf.map i.op m) := by
  intro gT fA₁ fA₂ hTopU hTopV hm
  exact (etaleModuleRealization_hom_naturality_down g₀ N₀ hN₀ f f₀.op y).trans
    ((congrArg (chartRealizationRestriction V₀ Z₀ g₀ N₀ hN₀ (op B₁) (op B₂) f₀.op) hm).trans
      (chartRealizationRestriction_pullbackSectionsLE g₀ N₀ hN₀ B₁ B₂ f₀ i m hTopU hTopV))

/-- Evaluation of a morphism from the identity-chart restriction of an étale module to the étale
realization of a quasi-coherent `O_X`-module is compatible with Zariski restriction and section
pullback. -/
private theorem etaleRealizationEvalNatPullback (X : Scheme.{u})
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)))
    (M : X.Modules) (hM : M.IsQuasicoherent)
    (eChart :
      let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
      (relativeChartRestriction source.object).obj N ⟶
        etaleModuleRealization source.object.V source.U source.chart.hom M hM)
    {V U : X.Opens} (i : V ⟶ U)
    (t : (schemeEtaleZariskiModulePresheaf X N).obj (op U))
    (m : Γ(M, U)) :
    let Y := (schemeStack X).toSchPseudofunctor
    let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
    let G := zariskiRestrictionSiteFunctor Y X source.object.v source.object.isEtale
    let gT : (ofAlgSpace source.object.V).toSchPseudofunctor.StrongTrans Y :=
      HodgeAtoms.Stack.ofPresheafHom source.chart.hom.hom
    let TU : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
          B.object) :=
      (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk U.ι)
    let TV : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
          B.object) :=
      (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk V.ι)
    let kU : U.toScheme ⟶ X := schemeChartToBase TU gT
    let kV : V.toScheme ⟶ X := schemeChartToBase TV gT
    let eValU (x : N.val.obj (op (G.obj U))) :
        Γ((Scheme.Modules.pullback kU).obj M, ⊤) :=
      ((eChart.val.app (op TU)) x).down
    let eValV (x : N.val.obj (op (G.obj V))) :
        Γ((Scheme.Modules.pullback kV).obj M, ⊤) :=
      ((eChart.val.app (op TV)) x).down
    ∀ (hTopU : (⊤ : U.toScheme.Opens) ≤ kU ⁻¹ᵁ U)
      (hTopV : (⊤ : V.toScheme.Opens) ≤ kV ⁻¹ᵁ V),
      eValU t = kU.pullbackSectionsLE M U ⊤ hTopU m →
      eValV ((schemeEtaleZariskiModulePresheaf X N).map i.op t) =
        kV.pullbackSectionsLE M V ⊤ hTopV (M.presheaf.map i.op m) := by
  intro Y source G gT TU TV kU kV eValU eValV hTopU hTopV hm
  let mOf : Scheme.Etale.mk V.ι ⟶ Scheme.Etale.mk U.ι :=
    MorphismProperty.Over.homMk (X.homOfLE i.le) (X.homOfLE_ι i.le)
  let iEt : TV ⟶ TU := (schemeEtaleComparisonFunctor X).map mOf
  let x : N.val.obj (op (G.obj U)) := t
  let y : ((relativeChartRestriction source.object).obj N).val.obj (op TU) := x
  have hdir : (schemeEtaleZariskiModulePresheaf X N).map i.op t = N.val.map (G.map i).op x :=
    etaleDirectImageMap_apply X N i t
  have hmapG : N.val.map (G.map i).op x =
      ((relativeChartRestriction source.object).obj N).val.map iEt.op y :=
    etaleZariskiMapEqRelativeChartMap X N i x
  have h0 :
      eValV ((schemeEtaleZariskiModulePresheaf X N).map i.op t) =
        ((eChart.val.app (op TV)
          (((relativeChartRestriction source.object).obj N).val.map iEt.op y)).down :
            Γ((Scheme.Modules.pullback kV).obj M, ⊤)) :=
    congrArg eValV (hdir.trans hmapG)
  exact h0.trans
    (etaleModuleRealization_hom_naturality_pullbackSectionsLE
      source.chart.hom M hM eChart TU TV iEt i y m hTopU hTopV hm)

/-- Given a family of additive and semilinear maps from a presheaf of `O_X`-modules `P` into
target additive groups `K U` equipped with bijective additive and semilinear comparison maps from
`Γ(M, U)` compatible with restriction, inverting the comparison maps yields a morphism from `P`
to the universe-lifted presheaf of `M`. -/
private theorem uliftModulePresheaf_hom_of_eval (X : Scheme.{u})
    (P : PresheafOfModules.{u + 1} X.ringCatSheaf.obj) (M : X.Modules)
    (K : (U : X.Opens) → Type u)
    [∀ U, AddCommGroup (K U)]
    (act : (U : X.Opens) → Γ(X, U) → K U → K U)
    (pb : (U : X.Opens) → Γ(M, U) → K U)
    (hpb_bij : ∀ U, Function.Bijective (pb U))
    (hpb_zero : ∀ U, pb U 0 = 0)
    (hpb_add : ∀ U m₁ m₂, pb U (m₁ + m₂) = pb U m₁ + pb U m₂)
    (hpb_smul : ∀ U r m, pb U (r • m) = act U r (pb U m))
    (ev : (U : X.Opens) → P.obj (op U) → K U)
    (hev_add : ∀ U t₁ t₂, ev U (t₁ + t₂) = ev U t₁ + ev U t₂)
    (hev_smul : ∀ U r t, ev U (r • t) = act U r (ev U t))
    (hev_nat : ∀ {V U : X.Opens} (i : V ⟶ U) (t : P.obj (op U)) (m : Γ(M, U)),
      ev U t = pb U m → ev V (P.map i.op t) = pb V (M.presheaf.map i.op m)) :
    ∃ g : P ⟶ uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj M.val,
      ∀ (U : X.Opens) (t : P.obj (op U)) (m : Γ(M, U)),
        ev U t = pb U m → g.app (op U) t = ULift.up m := by
  let pbEquiv (U : X.Opens) := Equiv.ofBijective (pb U) (hpb_bij U)
  have hsymm_zero (U : X.Opens) : (pbEquiv U).symm 0 = 0 := by
    apply (pbEquiv U).injective
    exact ((pbEquiv U).apply_symm_apply 0).trans (hpb_zero U).symm
  have hsymm_add (U : X.Opens) (z₁ z₂ : K U) :
      (pbEquiv U).symm (z₁ + z₂) = (pbEquiv U).symm z₁ + (pbEquiv U).symm z₂ := by
    apply (pbEquiv U).injective
    exact ((pbEquiv U).apply_symm_apply (z₁ + z₂)).trans
      ((congrArg₂ (· + ·) ((pbEquiv U).apply_symm_apply z₁).symm
        ((pbEquiv U).apply_symm_apply z₂).symm).trans (hpb_add U _ _).symm)
  have hsymm_smul (U : X.Opens) (r : Γ(X, U)) (z : K U) :
      (pbEquiv U).symm (act U r z) = r • (pbEquiv U).symm z := by
    apply (pbEquiv U).injective
    exact ((pbEquiv U).apply_symm_apply _).trans
      ((congrArg (act U r) ((pbEquiv U).apply_symm_apply z).symm).trans
        (hpb_smul U r _).symm)
  have hev_zero (U : X.Opens) : ev U 0 = 0 := by
    have h0 : ev U 0 + ev U 0 = ev U 0 + 0 :=
      (hev_add U 0 0).symm.trans
        ((congrArg (ev U) (add_zero (0 : P.obj (op U)))).trans (add_zero _).symm)
    exact add_left_cancel h0
  have hnat {V U : X.Opens} (i : V ⟶ U) (t : P.obj (op U)) :
      (pbEquiv V).symm (ev V (P.map i.op t)) = M.presheaf.map i.op ((pbEquiv U).symm (ev U t)) := by
    apply (pbEquiv V).injective
    exact ((pbEquiv V).apply_symm_apply _).trans
      (hev_nat i t ((pbEquiv U).symm (ev U t)) ((pbEquiv U).apply_symm_apply (ev U t)).symm)
  let gPre : P.presheaf ⟶ (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj M.val).presheaf :=
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun t => ULift.up ((pbEquiv U.unop).symm (ev U.unop t))
          map_zero' := congrArg ULift.up
            ((congrArg (pbEquiv U.unop).symm (hev_zero U.unop)).trans (hsymm_zero U.unop))
          map_add' := fun t₁ t₂ => congrArg ULift.up
            ((congrArg (pbEquiv U.unop).symm (hev_add U.unop t₁ t₂)).trans
              (hsymm_add U.unop _ _)) }
      naturality := fun {U V} i => by
        ext t
        exact congrArg ULift.up (hnat i.unop t) }
  let g : P ⟶ uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj M.val :=
    PresheafOfModules.homMk gPre (fun U r t => congrArg ULift.up
      ((congrArg (pbEquiv U.unop).symm (hev_smul U.unop r t)).trans (hsymm_smul U.unop r _)))
  refine ⟨g, fun U t m heq => ?_⟩
  change ULift.up ((pbEquiv U).symm (ev U t)) = ULift.up m
  exact congrArg ULift.up ((congrArg (pbEquiv U).symm heq).trans ((pbEquiv U).symm_apply_apply m))

/-- A morphism from the identity-chart restriction of an étale module on `X` to the étale
realization of a quasi-coherent `O_X`-module induces a morphism from the Zariski realization of
the étale module to the universe-lifted Zariski presheaf of `M`, inverting section pullback on
every open. -/
private theorem etaleRealizationToZariskiMap (X : Scheme.{u})
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)))
    (M : X.Modules) (hM : M.IsQuasicoherent)
    (eChart :
      let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
      (relativeChartRestriction source.object).obj N ⟶
        etaleModuleRealization source.object.V source.U source.chart.hom M hM) :
    let Y := (schemeStack X).toSchPseudofunctor
    let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
    let G := zariskiRestrictionSiteFunctor Y X source.object.v source.object.isEtale
    ∃ g : schemeEtaleZariskiModulePresheaf X N ⟶
        uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj M.val,
      ∀ (U : X.Opens) (x : N.val.obj (op (G.obj U))) (m : Γ(M, U)),
        let T := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk U.ι)
        let k := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom source.chart.hom.hom)
        (∃ hle : (⊤ : U.toScheme.Opens) ≤ k ⁻¹ᵁ U,
          ((eChart.val.app (op T)) x).down = k.pullbackSectionsLE M U ⊤ hle m) →
        g.app (op U) x = ULift.up m := by
  intro Y source G
  let T (U : X.Opens) :
      InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace source.object.V).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace source.object.V).toSchPseudofunctor =>
          B.object) :=
    (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk U.ι)
  let gT : (ofAlgSpace source.object.V).toSchPseudofunctor.StrongTrans Y :=
    HodgeAtoms.Stack.ofPresheafHom source.chart.hom.hom
  let k (U : X.Opens) : U.toScheme ⟶ X := schemeChartToBase (T U) gT
  have hk (U : X.Opens) : k U = U.ι := etaleIdentityChartOpenToBase X U
  have hTop (U : X.Opens) : (⊤ : U.toScheme.Opens) ≤ (k U) ⁻¹ᵁ U := by
    rw [hk U]
    simp
  let pb (U : X.Opens) :
      Γ(M, U) →ₛₗ[((k U).appLE U ⊤ (hTop U)).hom] Γ((Scheme.Modules.pullback (k U)).obj M, ⊤) :=
    (k U).pullbackSectionsLE M U ⊤ (hTop U)
  have hpb_bij (U : X.Opens) : Function.Bijective (pb U) := by
    have hcomp :
        (fun m : Γ(M, U) =>
            ((Scheme.Modules.pullbackCongr (hk U)).hom.app M).app ⊤ (pb U m)) =
          U.ι.pullbackSectionsLE M U ⊤ U.ι_preimage_self.ge := by
      funext m
      exact Scheme.Hom.pullbackSectionsLE_congr (k U) M U ⊤ (hTop U) (hk U) m
    have hbijComp : Function.Bijective (fun m : Γ(M, U) =>
        ((Scheme.Modules.pullbackCongr (hk U)).hom.app M).app ⊤ (pb U m)) := by
      rw [hcomp]
      exact Scheme.Modules.bijective_pullbackSectionsLE_ι M U ⊤ rfl
    have hbijIso : Function.Bijective
        (((Scheme.Modules.pullbackCongr (hk U)).hom.app M).app ⊤) :=
      ConcreteCategory.bijective_of_isIso _
    exact (Function.Bijective.of_comp_iff' hbijIso _).mp hbijComp
  let ev (U : X.Opens) (t : (schemeEtaleZariskiModulePresheaf X N).obj (op U)) :
      Γ((Scheme.Modules.pullback (k U)).obj M, ⊤) :=
    let x : N.val.obj (op (G.obj U)) := t
    ((eChart.val.app (op (T U))) x).down
  obtain ⟨g, hg⟩ := uliftModulePresheaf_hom_of_eval X (schemeEtaleZariskiModulePresheaf X N) M
    (fun U => Γ((Scheme.Modules.pullback (k U)).obj M, ⊤))
    (fun U r z => ((k U).appLE U ⊤ (hTop U)).hom r • z)
    (fun U m => pb U m)
    hpb_bij
    (fun U => map_zero (pb U))
    (fun U m₁ m₂ => (pb U).map_add m₁ m₂)
    (fun U r m => (pb U).map_smulₛₗ r m)
    ev
    (fun U t₁ t₂ => etaleRealizationEvalAdd X N M hM eChart U t₁ t₂)
    (fun U r t => etaleRealizationEvalSmul X N M hM eChart U (hTop U) r t)
    (fun {V U} i t m hm =>
      etaleRealizationEvalNatPullback X N M hM eChart i t m (hTop U) (hTop V) hm)
  exact ⟨g, fun U x m ⟨hle, heq⟩ => hg U x m heq⟩

/-- The inverse comparison map: there is a morphism from the Zariski realization
of the etale relative differential module back to the universe-lifted ordinary
relative differentials, sending the etale universal derivation of each canonical
image section to the lifted ordinary universal differential. -/
@[blueprint "ordinary_scheme_etale_degree_zero_comparison_inv_map_exists"]
theorem ordinarySchemeEtaleDegreeZeroComparisonInvMapExists {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) :
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let ε := etaleZariskiRingedToposMorphism X
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let D := X.relativeDifferentials R
    let D_et := (sheafDifferentialPair φ.structureMap).1
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    ∃ g : schemeEtaleZariskiModulePresheaf X D_et ⟶
        uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val,
      ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        g.app (op U) ((sheafDifferentialPair φ.structureMap).2.d xEt) =
          ULift.up ((X.universalDerivation R).d x) := by
  let : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
  let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
  let ε := etaleZariskiRingedToposMorphism X
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let D := X.relativeDifferentials R
  let D_et := (sheafDifferentialPair φ.structureMap).1
  let d_et := (sheafDifferentialPair φ.structureMap).2
  let ringMap :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
      ε.structureMap
  let Y := (schemeStack X).toSchPseudofunctor
  let source := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
  let target := (schemeEtaleComparisonFunctor A).obj (Scheme.Etale.mk (𝟙 A))
  let G := zariskiRestrictionSiteFunctor Y X source.object.v source.object.isEtale
  obtain ⟨σ, hσ⟩ := ordinarySchemeEtaleDegreeZeroComparisonIdChartSquare s
  let c : RelativeDifferentialChart (f := schemeStackMap s) (hX := hX) (hY := hA) :=
    ⟨source, target, σ⟩
  obtain ⟨eChart, hChart, _⟩ := etaleDifferentialPair_chartComparison c
  have hsourceChart : source.chart = Iso.refl (AlgSpace.ofScheme.obj X) := rfl
  have htargetChart : target.chart = Iso.refl (AlgSpace.ofScheme.obj A) := rfl
  have hschemeMap : c.schemeMap = s := by
    apply Yoneda.fullyFaithful.map_injective
    have hy := relativeChartMap_yonedaMap (schemeStackMap s) hX hA source target σ
    change yoneda.map c.schemeMap = _ at hy
    rw [hy, hσ, hsourceChart, htargetChart]
    ext B f
    rfl
  let q := s ≫ eA.hom
  obtain ⟨eBase, hBase⟩ := HodgeAtoms.schemeDifferentialPair_etaleBase s eA.hom
  obtain ⟨eSpec, hSpec⟩ := HodgeAtoms.schemeDifferentialPair_overSpec_iso_relativeDifferentials
    (R := R.1) X q rfl
  have hlocal : ∃ α : (schemeDifferentialPair c.schemeMap).1 ≅ D,
      ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        α.hom.val.app (op U) ((schemeDifferentialPair c.schemeMap).2.d x) =
          (X.universalDerivation R).d x := by
    rw [hschemeMap]
    refine ⟨eBase.symm ≪≫ eSpec, fun U x => ?_⟩
    have hinv : eBase.inv.val.app (op U) ((schemeDifferentialPair s).2.d x) =
        (schemeDifferentialPair q).2.d x := by
      rw [← hBase U x]
      exact congrArg
        (fun f : (schemeDifferentialPair q).1 ⟶ (schemeDifferentialPair q).1 =>
          f.val.app (op U) ((schemeDifferentialPair q).2.d x))
        eBase.hom_inv_id
    change eSpec.hom.val.app (op U) (eBase.inv.val.app (op U) ((schemeDifferentialPair s).2.d x)) = _
    rw [hinv]
    exact hSpec (op U) x
  obtain ⟨α, hα⟩ := hlocal
  let M : X.Modules := (schemeDifferentialPair c.schemeMap).1
  let hM : M.IsQuasicoherent := HodgeAtoms.schemeDifferentialPair_isQuasicoherent c.schemeMap
  obtain ⟨g₀, hg₀⟩ := etaleRealizationToZariskiMap X D_et M hM eChart.hom
  let αPre : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj M.val).presheaf ⟶
      (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val).presheaf :=
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun z => ULift.up (α.hom.val.app U z.down)
          map_zero' := congrArg ULift.up (map_zero (α.hom.val.app U).hom)
          map_add' := fun z₁ z₂ => congrArg ULift.up
            ((α.hom.val.app U).hom.map_add z₁.down z₂.down) }
      naturality := fun {U V} i => by
        ext z
        exact congrArg ULift.up (ConcreteCategory.congr_hom (α.hom.val.naturality i) z.down) }
  let αUlift : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj M.val ⟶
      uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val :=
    PresheafOfModules.homMk αPre
      (fun U r z => congrArg ULift.up ((α.hom.val.app U).hom.map_smul r z.down))
  refine ⟨g₀ ≫ αUlift, fun U x => ?_⟩
  let J := op (e.functor.obj U)
  let xEt := ringMap.hom.app J (ULift.up x)
  let T : c.site := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk U.ι)
  let gT : (ofAlgSpace source.object.V).toSchPseudofunctor.StrongTrans Y :=
    HodgeAtoms.Stack.ofPresheafHom source.chart.hom.hom
  let k : U.toScheme ⟶ X := schemeChartToBase T gT
  have hk : k = U.ι := etaleIdentityChartOpenToBase X U
  have hTop : (⊤ : U.toScheme.Opens) ≤ k ⁻¹ᵁ U := by
    rw [hk]
    simp
  have happLE : k.appLE U ⊤ hTop = X.restrictFunctorΓ.inv.app (op U) := by
    have haux : ∀ (f : U.toScheme ⟶ X) (hf : f = U.ι) (hle : (⊤ : U.toScheme.Opens) ≤ f ⁻¹ᵁ U),
        f.appLE U ⊤ hle = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
      rintro _ rfl _
      rfl
    rw [haux k hk hTop, Scheme.Opens.ι_appLE, Scheme.restrictFunctorΓ_inv_app]
    congr 1
  let a : globalFunctions (yoneda.obj U.toScheme) :=
    (representedGlobalSectionsEvaluation U.toScheme).symm (X.restrictFunctorΓ.inv.app (op U) x)
  have hxEt : xEt = (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj U)) a :=
    etaleZariskiStructureMapOnOpens X U x
  have hInter : (eChart.hom.val.app (op T) (d_et.d xEt)).down =
      (ordinaryChartDerivationValue source.chart c.schemeMap T
        (schemeChartToBase_etale source.chart T) a).down := by
    rw [hxEt]
    exact congrArg ULift.down (hChart T a)
  have hkEt : Etale k := schemeChartToBase_etale source.chart T
  let e_et := (@schemeDifferentialPair_etaleComparison X A U.toScheme A
    c.schemeMap (k ≫ c.schemeMap) k (𝟙 A) hkEt inferInstance (Category.comp_id _).symm).exists.choose
  have he_et := (@schemeDifferentialPair_etaleComparison X A U.toScheme A
    c.schemeMap (k ≫ c.schemeMap) k (𝟙 A) hkEt inferInstance
    (Category.comp_id _).symm).exists.choose_spec
  let a' : Γ(U.toScheme, ⊤) :=
    representedGlobalSectionsEvaluation U.toScheme (globalFunctionsMap T.chart.inv.hom a)
  have hgi : globalFunctionsMap T.chart.inv.hom a = a :=
    globalFunctionsMap_id_apply (V := yoneda.obj U.toScheme) a
  have ha' : a' = k.appLE U ⊤ hTop x :=
    (congrArg (representedGlobalSectionsEvaluation U.toScheme) hgi).trans
      (((representedGlobalSectionsEvaluation U.toScheme).apply_symm_apply _).trans
        (congrArg (fun f : Γ(X, U) ⟶ Γ(U.toScheme, ⊤) => f.hom x) happLE.symm))
  have hcomp_d :
      e_et.hom.app ⊤ (k.pullbackSectionsLE M U ⊤ hTop ((schemeDifferentialPair c.schemeMap).2.d x)) =
        (schemeDifferentialPair (k ≫ c.schemeMap)).2.d a' := by
    have h1 : e_et.hom.app (k ⁻¹ᵁ U)
        (k.pullbackSections M U ((schemeDifferentialPair c.schemeMap).2.d x)) =
        (schemeDifferentialPair (k ≫ c.schemeMap)).2.d (k.c.app (op U) x) :=
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply k e_et.hom U
        ((schemeDifferentialPair c.schemeMap).2.d x)).symm.trans (he_et U x)
    have h2 := congrArg
      (((schemeDifferentialPair (k ≫ c.schemeMap)).1).val.map (homOfLE hTop).op) h1
    have hnat_e :
        ((schemeDifferentialPair (k ≫ c.schemeMap)).1).val.map (homOfLE hTop).op
            (e_et.hom.app (k ⁻¹ᵁ U)
              (k.pullbackSections M U ((schemeDifferentialPair c.schemeMap).2.d x))) =
          e_et.hom.app ⊤
            (k.pullbackSectionsLE M U ⊤ hTop ((schemeDifferentialPair c.schemeMap).2.d x)) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply k M U ⊤ hTop
        ((schemeDifferentialPair c.schemeMap).2.d x)]
      exact (PresheafOfModules.naturality_apply e_et.hom.val (homOfLE hTop).op
        (k.pullbackSections M U ((schemeDifferentialPair c.schemeMap).2.d x))).symm
    have hd_map :
        ((schemeDifferentialPair (k ≫ c.schemeMap)).1).val.map (homOfLE hTop).op
            ((schemeDifferentialPair (k ≫ c.schemeMap)).2.d (k.c.app (op U) x)) =
          (schemeDifferentialPair (k ≫ c.schemeMap)).2.d (k.appLE U ⊤ hTop x) :=
      ((schemeDifferentialPair (k ≫ c.schemeMap)).2.d_map (homOfLE hTop).op _).symm
    rw [hnat_e, hd_map, ← ha'] at h2
    exact h2
  have heVal_d : (eChart.hom.val.app (op T) (d_et.d xEt)).down =
      k.pullbackSectionsLE M U ⊤ hTop ((schemeDifferentialPair c.schemeMap).2.d x) := by
    rw [hInter, ordinaryChartDerivationValue_def source.chart c.schemeMap T hkEt a]
    change (e_et.inv.app ⊤) ((schemeDifferentialPair (k ≫ c.schemeMap)).2.d a') = _
    rw [← hcomp_d]
    exact congrArg
      (fun f : (Scheme.Modules.pullback k).obj M ⟶ (Scheme.Modules.pullback k).obj M =>
        f.app ⊤ (k.pullbackSectionsLE M U ⊤ hTop ((schemeDifferentialPair c.schemeMap).2.d x)))
      e_et.hom_inv_id
  have hg₀_d : g₀.app (op U) (d_et.d xEt) =
      ULift.up ((schemeDifferentialPair c.schemeMap).2.d x) :=
    hg₀ U (d_et.d xEt) ((schemeDifferentialPair c.schemeMap).2.d x) ⟨hTop, heVal_d⟩
  change αUlift.app (op U) (g₀.app (op U) (d_et.d xEt)) =
    ULift.up ((X.universalDerivation R).d x)
  rw [hg₀_d]
  exact congrArg ULift.up (hα U x)

end HodgeAtoms.Stack

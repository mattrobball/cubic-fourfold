module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_scheme_conormal_diff
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.chart_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.base_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.evaluation_naturality
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The pullback to the source chart of the differential of a function on the target chart. -/
local notation "sec(" i "; " hX ", " hF "; " t "; " c ", " b ")" =>
  dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF (RelativeDifferentialChart.square c))
    (((dmModulePullbackAdj i hX hF).unit.app (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).1).val.app
        (op (SchemeChartEtaleObjectData.object (RelativeDifferentialChart.target c)))
      ((sheafDifferentialPair
        (inducedEtaleRingedToposMorphism t (schemeStack_isDeligneMumford _) hX).structureMap).2.d
          (dmChartFunction (RelativeDifferentialChart.target c) b)))

/-- A function on a chart, as an element of the ring over which sections of modules are a module. -/
local notation "fn[" Z ", " W ", " f "]" =>
  (show (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))).obj.obj
    (op (SchemeChartEtaleObjectData.object W)) from dmChartFunction W f)

/-- On a Cartesian chart with affine target over `Spec R`, the sections of the conormal module of
`i` and of the restricted differentials of `X` over the source chart are those of the conormal
module and of the restricted differentials of the closed immersion of chart schemes. The
identifications are linear over functions on the source chart and match the conormal differentials
and the differentials of functions on the target chart. -/
theorem exists_chart_sections_equiv {R : Type u} [CommRing R] {F X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack (Spec (CommRingCat.of R))))
    (i : StackInGroupoids.Hom F X) (hi : Stack.IsClosedImmersion i)
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc : IsDmCartesianChart c) [IsClosedImmersion c.schemeMap] [IsAffine c.target.U]
    [c.target.U.Over (Spec (CommRingCat.of R))]
    (hS : (c.target.U ↘ Spec (CommRingCat.of R)) = schemeChartToBase c.target toBaseX) :
    let d := (existsOrdinaryConormalDifferential (R := R) c.schemeMap).exists.choose
    let Ω := c.target.U.relativeDifferentials R
    ∃ (eC : (dmConormalModule i hX hF).val.obj (op c.source.object) ≃+
          Γ(c.schemeMap.conormal.obj, ⊤))
      (eM : ((dmModulePullback i hX hF).obj (dmBaseDifferentials hX toBaseX)).val.obj
          (op c.source.object) ≃+ Γ((Scheme.Modules.pullback c.schemeMap).obj Ω, ⊤)),
      (∀ (f : Γ(c.source.U, ⊤)) (s : (dmConormalModule i hX hF).val.obj (op c.source.object)),
        eC (fn[F, c.source, f] • s) = f • eC s) ∧
      (∀ (f : Γ(c.source.U, ⊤)) (t : ((dmModulePullback i hX hF).obj
          (dmBaseDifferentials hX toBaseX)).val.obj (op c.source.object)),
        eM (fn[F, c.source, f] • t) = f • eM t) ∧
      (∀ s, eM ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i
          toBaseX).val.app (op c.source.object) s) = Scheme.Modules.Hom.app d ⊤ (eC s)) ∧
      ∀ b : Γ(c.target.U, ⊤), eM sec(i; hX, hF; toBaseX; c, b) =
        c.schemeMap.pullbackSections Ω ⊤ ((c.target.U.universalDerivation R).d (X := op ⊤) b) := by
  -- The identity chart of the source, as an object of the chart site.
  let idV : c.source.object.V ⟶ c.source.object.V := 𝟙 c.source.object.V
  let hidEt : IsEtaleSpaceHom (𝟙 c.source.object.V) :=
    iso_isEtaleSpaceHom (Iso.refl c.source.object.V)
  let T0 : c.site :=
    { object := ⟨c.source.object.V, ofPresheafHom idV.hom,
        (isEtaleSpaceHom_iff idV).mp hidEt⟩
      U := c.source.U
      chart := c.source.chart }
  let φ : c.inStack T0 ⟶ c.source.object := sliceChartArrow hF c.source.object T0.object
  have hφφ : φ.φ = 𝟙 c.source.object.V := by
    ext S x
    rfl
  have : IsIso φ.φ := by
    rw [hφφ]
    exact ⟨⟨𝟙 _, Category.comp_id _, Category.id_comp _⟩⟩
  have : IsIso φ := etaleSiteHom_isIso_of_underlying_isIso φ
  have hdm : dmChartMap c T0 = 𝟙 c.source.U := by
    have h1 := dmEtaleChartMap_sliceChartArrow hF c.source T0
    have h2 : dmEtaleChartMap (W' := ⟨c.inStack T0, T0.U, T0.chart⟩) (W := c.source) φ =
        𝟙 c.source.U := by
      rw [dmEtaleChartMap_def]
      apply AlgSpace.ofScheme.map_injective
      rw [AlgSpace.ofScheme.map_preimage]
      calc T0.chart.inv ≫ φ.φ ≫ c.source.chart.hom
          = c.source.chart.inv ≫ c.source.chart.hom := by
            rw [hφφ]
            show c.source.chart.inv ≫ 𝟙 c.source.object.V ≫ c.source.chart.hom =
              c.source.chart.inv ≫ c.source.chart.hom
            rw [Category.id_comp]
        _ = AlgSpace.ofScheme.map (𝟙 c.source.U) := by
            rw [c.source.chart.inv_hom_id]
            exact (CategoryTheory.Functor.map_id AlgSpace.ofScheme c.source.U).symm
    show schemeChartToBase T0 (ofPresheafHom c.source.chart.hom.hom) = 𝟙 c.source.U
    rw [← h1]
    exact h2
  obtain ⟨eCiso, heCiso, -⟩ := existsUnique_isDmConormalChartComparison hi c hc
  obtain ⟨eMiso, ⟨hb, hdiff⟩, -⟩ := dmConormalDifferential_chart toBaseX hi c hc
    (jS := 𝟙 (Spec (CommRingCat.of R))) (by simpa using hS) eCiso heCiso
  -- Properties of the inverse pullback along `dmChartMap c T0 = 𝟙`.
  have pinv_pb : ∀ {Y : Scheme.{u}} {g : Y ⟶ Y} (hg : g = 𝟙 Y) (N : Y.Modules)
      (s : Γ(N, ⊤)), ((Scheme.Modules.pullbackId Y).hom.app N).app ⊤
        (((Scheme.Modules.pullbackCongr hg).hom.app N).app ⊤ (g.pullbackSections N ⊤ s)) = s := by
    intro Y g hg N s
    subst hg
    exact Scheme.Hom.pullbackSections_id (M := N) (U := ⊤) s
  have pinv_map : ∀ {Y : Scheme.{u}} {g : Y ⟶ Y} (hg : g = 𝟙 Y)
      {A B : Y.Modules} (d : A ⟶ B) (x : Γ((Scheme.Modules.pullback g).obj A, ⊤)),
      ((Scheme.Modules.pullbackId Y).hom.app B).app ⊤
          (((Scheme.Modules.pullbackCongr hg).hom.app B).app ⊤
            (((Scheme.Modules.pullback g).map d).app ⊤ x)) =
        d.app ⊤ (((Scheme.Modules.pullbackId Y).hom.app A).app ⊤
          (((Scheme.Modules.pullbackCongr hg).hom.app A).app ⊤ x)) := by
    intro Y g hg A B d x
    subst hg
    have h := congrArg (fun ψ : (Scheme.Modules.pullback (𝟙 Y)).obj A ⟶ B => ψ.app ⊤ x)
      ((Scheme.Modules.pullbackId Y).hom.naturality d)
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have pinv_smul : ∀ {Y : Scheme.{u}} {g : Y ⟶ Y} (hg : g = 𝟙 Y) (N : Y.Modules)
      (a : Γ(Y, ⊤)) (x : Γ((Scheme.Modules.pullback g).obj N, ⊤)),
      ((Scheme.Modules.pullbackId Y).hom.app N).app ⊤
          (((Scheme.Modules.pullbackCongr hg).hom.app N).app ⊤ (a • x)) =
        a • (((Scheme.Modules.pullbackId Y).hom.app N).app ⊤
          (((Scheme.Modules.pullbackCongr hg).hom.app N).app ⊤ x)) := by
    intro Y g hg N a x
    subst hg
    exact ((Scheme.Modules.pullbackId Y).hom.app N).app_smul a x
  have pinv_left : ∀ {Y : Scheme.{u}} {g : Y ⟶ Y} (hg : g = 𝟙 Y) (N : Y.Modules)
      (x : Γ((Scheme.Modules.pullback g).obj N, ⊤)),
      ((Scheme.Modules.pullbackCongr hg).inv.app N).app ⊤
          (((Scheme.Modules.pullbackId Y).inv.app N).app ⊤
            (((Scheme.Modules.pullbackId Y).hom.app N).app ⊤
              (((Scheme.Modules.pullbackCongr hg).hom.app N).app ⊤ x))) = x := by
    intro Y g hg N x
    subst hg
    have hmor : (Scheme.Modules.pullbackId Y).hom.app N ≫
        (Scheme.Modules.pullbackId Y).inv.app N = 𝟙 _ := by
      rw [← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
    have h := congrArg (fun ψ : (Scheme.Modules.pullback (𝟙 Y)).obj N ⟶
        (Scheme.Modules.pullback (𝟙 Y)).obj N => ψ.app ⊤ x) hmor
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have pinv_right : ∀ {Y : Scheme.{u}} {g : Y ⟶ Y} (hg : g = 𝟙 Y) (N : Y.Modules)
      (y : Γ(N, ⊤)),
      ((Scheme.Modules.pullbackId Y).hom.app N).app ⊤
          (((Scheme.Modules.pullbackCongr hg).hom.app N).app ⊤
            (((Scheme.Modules.pullbackCongr hg).inv.app N).app ⊤
              (((Scheme.Modules.pullbackId Y).inv.app N).app ⊤ y))) = y := by
    intro Y g hg N y
    subst hg
    have hmor : (Scheme.Modules.pullbackId Y).inv.app N ≫
        (Scheme.Modules.pullbackId Y).hom.app N = 𝟙 _ := by
      rw [← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app]
    have h := congrArg (fun ψ : N ⟶ N => ψ.app ⊤ y) hmor
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have map_inv_cancel : ∀ {H : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))}
      (z : H.val.obj (op c.source.object)),
      H.val.map (inv φ).op (H.val.map φ.op z) = z := by
    intro H z
    rw [← PresheafOfModules.map_comp_apply]
    show H.val.map ((inv φ ≫ φ).op) z = z
    rw [IsIso.inv_hom_id]
    exact Stacks.PresheafOfModules.map_id_apply H.val (op c.source.object) z
  have map_cancel_inv : ∀ {H : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))}
      (z : H.val.obj (op (c.inStack T0))),
      H.val.map φ.op (H.val.map (inv φ).op z) = z := by
    intro H z
    rw [← PresheafOfModules.map_comp_apply]
    show H.val.map ((φ ≫ inv φ).op) z = z
    rw [IsIso.hom_inv_id]
    exact Stacks.PresheafOfModules.map_id_apply H.val (op (c.inStack T0)) z
  have hdmEt : dmEtaleChartMap (W' := ⟨c.inStack T0, T0.U, T0.chart⟩) (W := c.source) φ =
      dmChartMap c T0 :=
    dmEtaleChartMap_sliceChartArrow hF c.source T0
  have lin_gen : ∀ {H : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor))}
      {N : c.source.U.Modules} {hN : N.IsQuasicoherent}
      (eiso : (relativeChartRestriction c.source.object).obj H ≅
        etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom N hN)
      (f : Γ(c.source.U, ⊤)) (s : H.val.obj (op c.source.object)),
      ((Scheme.Modules.pullbackId c.source.U).hom.app N).app ⊤
          (((Scheme.Modules.pullbackCongr hdm).hom.app N).app ⊤
            ((eiso.hom.val.app (op T0)
              (show ((relativeChartRestriction c.source.object).obj H).val.obj (op T0) from
                H.val.map φ.op (fn[F, c.source, f] • s))).down)) =
        f • (((Scheme.Modules.pullbackId c.source.U).hom.app N).app ⊤
          (((Scheme.Modules.pullbackCongr hdm).hom.app N).app ⊤
            ((eiso.hom.val.app (op T0)
              (show ((relativeChartRestriction c.source.object).obj H).val.obj (op T0) from
                H.val.map φ.op s)).down))) := by
    intro H N hN eiso f s
    let a_chart : ((chartRealizationStructureRingPresheaf
        (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).obj (op T0)) :=
      globalFunctionsMap T0.chart.hom.hom ((representedGlobalSectionsEvaluation T0.U).symm f)
    have ha_down : representedGlobalSectionsEvaluation T0.U
        (globalFunctionsMap T0.chart.inv.hom a_chart) = f := by
      show representedGlobalSectionsEvaluation T0.U
        (globalFunctionsMap T0.chart.inv.hom
          (globalFunctionsMap T0.chart.hom.hom
            ((representedGlobalSectionsEvaluation T0.U).symm f))) = f
      rw [globalFunctionsMap_comp_apply,
        show T0.chart.inv.hom ≫ T0.chart.hom.hom = 𝟙 _ from
          congrArg InducedCategory.Hom.hom T0.chart.inv_hom_id,
        globalFunctionsMap_id_apply, RingEquiv.apply_symm_apply]
    have ha_sheaf : ((forget₂ CommRingCat RingCat).map
        ((toSheafify (etaleTopology F.toSchPseudofunctor)
          (structurePresheaf F.toSchPseudofunctor)).app (op (c.inStack T0)))).hom a_chart =
        dmChartFunction ⟨c.inStack T0, T0.U, T0.chart⟩ f := by
      rw [dmChartFunction_def]
      rfl
    have ht_smul : H.val.map φ.op (fn[F, c.source, f] • s) =
        (show (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)).obj.obj
            (op (c.inStack T0)) from
          dmChartFunction ⟨c.inStack T0, T0.U, T0.chart⟩ f) • H.val.map φ.op s := by
      have h1 := (H.val.map φ.op).hom.map_smulₛₗ (dmChartFunction c.source f) s
      have hσ : (show (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)).obj.obj
            (op (c.inStack T0)) from
          (structureSheafCommRing F.toSchPseudofunctor).obj.map φ.op
            (dmChartFunction c.source f)) =
          (show (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)).obj.obj
            (op (c.inStack T0)) from
          dmChartFunction ⟨c.inStack T0, T0.U, T0.chart⟩ f) := by
        rw [dmChartFunction_map (W' := ⟨c.inStack T0, T0.U, T0.chart⟩) (W := c.source) φ f,
          hdmEt, hdm]
        congr 1
      refine h1.trans ?_
      exact congrArg (fun a : (ringCatSheaf
          (structureSheafCommRing F.toSchPseudofunctor)).obj.obj (op (c.inStack T0)) =>
        a • H.val.map φ.op s) hσ
    have hdown : ((eiso.hom.val.app (op T0)
          (show ((relativeChartRestriction c.source.object).obj H).val.obj (op T0) from
            H.val.map φ.op (fn[F, c.source, f] • s))).down) =
        (show Γ(T0.U, ⊤) from f) •
          (show Γ((Scheme.Modules.pullback (dmChartMap c T0)).obj N, ⊤) from
            ((eiso.hom.val.app (op T0)
              (show ((relativeChartRestriction c.source.object).obj H).val.obj (op T0) from
                H.val.map φ.op s)).down)) := by
      conv_rhs => rw [← ha_down]
      rw [← etaleModuleRealization_smul_down c.source.object.V c.source.U c.source.chart.hom
        N hN T0 a_chart _]
      congr 1
      rw [← (eiso.hom.val.app (op T0)).hom.map_smul a_chart _]
      congr 1
      rw [ht_smul, relativeChartRestriction_smul, ha_sheaf]
    rw [hdown]
    exact pinv_smul hdm N f _
  refine ⟨{ toFun := fun s =>
              ((Scheme.Modules.pullbackId c.source.U).hom.app
                  c.schemeMap.conormal.obj).app ⊤
                (((Scheme.Modules.pullbackCongr hdm).hom.app
                    c.schemeMap.conormal.obj).app ⊤
                  ((eCiso.hom.val.app (op T0)
                    (show ((relativeChartRestriction c.source.object).obj
                        (dmConormalModule i hX hF)).val.obj (op T0) from
                      (dmConormalModule i hX hF).val.map φ.op s)).down))
            invFun := fun y =>
              (dmConormalModule i hX hF).val.map (inv φ).op
                (show (dmConormalModule i hX hF).val.obj (op (c.inStack T0)) from
                  eCiso.inv.val.app (op T0) (ULift.up
                    (((Scheme.Modules.pullbackCongr hdm).inv.app
                        c.schemeMap.conormal.obj).app ⊤
                      (((Scheme.Modules.pullbackId c.source.U).inv.app
                          c.schemeMap.conormal.obj).app ⊤ y))))
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_ },
          { toFun := fun t =>
              ((Scheme.Modules.pullbackId c.source.U).hom.app
                  ((Scheme.Modules.pullback c.schemeMap).obj
                    (c.target.U.relativeDifferentials R))).app ⊤
                (((Scheme.Modules.pullbackCongr hdm).hom.app
                    ((Scheme.Modules.pullback c.schemeMap).obj
                      (c.target.U.relativeDifferentials R))).app ⊤
                  ((eMiso.hom.val.app (op T0)
                    (show ((relativeChartRestriction c.source.object).obj
                        ((dmModulePullback i hX hF).obj
                          (dmBaseDifferentials hX toBaseX))).val.obj (op T0) from
                      ((dmModulePullback i hX hF).obj
                        (dmBaseDifferentials hX toBaseX)).val.map φ.op t)).down))
            invFun := fun y =>
              ((dmModulePullback i hX hF).obj
                  (dmBaseDifferentials hX toBaseX)).val.map (inv φ).op
                (show ((dmModulePullback i hX hF).obj
                    (dmBaseDifferentials hX toBaseX)).val.obj (op (c.inStack T0)) from
                  eMiso.inv.val.app (op T0) (ULift.up
                    (((Scheme.Modules.pullbackCongr hdm).inv.app
                        ((Scheme.Modules.pullback c.schemeMap).obj
                          (c.target.U.relativeDifferentials R))).app ⊤
                      (((Scheme.Modules.pullbackId c.source.U).inv.app
                          ((Scheme.Modules.pullback c.schemeMap).obj
                            (c.target.U.relativeDifferentials R))).app ⊤ y))))
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_ }, ?_, ?_, ?_, ?_⟩
  · intro s
    show (dmConormalModule i hX hF).val.map (inv φ).op
        (show (dmConormalModule i hX hF).val.obj (op (c.inStack T0)) from
          eCiso.inv.val.app (op T0) (ULift.up
            (((Scheme.Modules.pullbackCongr hdm).inv.app
                c.schemeMap.conormal.obj).app ⊤
              (((Scheme.Modules.pullbackId c.source.U).inv.app
                  c.schemeMap.conormal.obj).app ⊤
                (((Scheme.Modules.pullbackId c.source.U).hom.app
                    c.schemeMap.conormal.obj).app ⊤
                  (((Scheme.Modules.pullbackCongr hdm).hom.app
                      c.schemeMap.conormal.obj).app ⊤
                    ((eCiso.hom.val.app (op T0)
                      (show ((relativeChartRestriction c.source.object).obj
                          (dmConormalModule i hX hF)).val.obj (op T0) from
                        (dmConormalModule i hX hF).val.map φ.op s)).down))))))) = s
    rw [pinv_left hdm]
    simp only [ULift.up_down]
    rw [Stacks.SheafOfModules.iso_inv_hom_app_apply eCiso (op T0), map_inv_cancel]
  · intro y
    show ((Scheme.Modules.pullbackId c.source.U).hom.app
          c.schemeMap.conormal.obj).app ⊤
        (((Scheme.Modules.pullbackCongr hdm).hom.app
            c.schemeMap.conormal.obj).app ⊤
          (ULift.down (eCiso.hom.val.app (op T0)
            (show ((relativeChartRestriction c.source.object).obj
                (dmConormalModule i hX hF)).val.obj (op T0) from
              (dmConormalModule i hX hF).val.map φ.op
                ((dmConormalModule i hX hF).val.map (inv φ).op
                  (show (dmConormalModule i hX hF).val.obj (op (c.inStack T0)) from
                    eCiso.inv.val.app (op T0) (ULift.up
                      (((Scheme.Modules.pullbackCongr hdm).inv.app
                          c.schemeMap.conormal.obj).app ⊤
                        (((Scheme.Modules.pullbackId c.source.U).inv.app
                            c.schemeMap.conormal.obj).app ⊤ y))))))))) = y
    rw [map_cancel_inv, Stacks.SheafOfModules.iso_hom_app_apply_inv eCiso (op T0)]
    rw [pinv_right hdm]
  · intro s t
    show (((Scheme.Modules.pullbackId c.source.U).hom.app
          c.schemeMap.conormal.obj).app ⊤).hom
        ((((Scheme.Modules.pullbackCongr hdm).hom.app
            c.schemeMap.conormal.obj).app ⊤).hom
          (ULift.down (((eCiso.hom.val.app (op T0)).hom
            (((dmConormalModule i hX hF).val.map φ.op).hom (s + t)))))) =
      (((Scheme.Modules.pullbackId c.source.U).hom.app
          c.schemeMap.conormal.obj).app ⊤).hom
        ((((Scheme.Modules.pullbackCongr hdm).hom.app
            c.schemeMap.conormal.obj).app ⊤).hom
          (ULift.down (((eCiso.hom.val.app (op T0)).hom
            (((dmConormalModule i hX hF).val.map φ.op).hom s))))) +
      (((Scheme.Modules.pullbackId c.source.U).hom.app
          c.schemeMap.conormal.obj).app ⊤).hom
        ((((Scheme.Modules.pullbackCongr hdm).hom.app
            c.schemeMap.conormal.obj).app ⊤).hom
          (ULift.down (((eCiso.hom.val.app (op T0)).hom
            (((dmConormalModule i hX hF).val.map φ.op).hom t)))))
    rw [map_add, map_add]
    exact (congrArg (((Scheme.Modules.pullbackId c.source.U).hom.app
        c.schemeMap.conormal.obj).app ⊤).hom
      (map_add (((Scheme.Modules.pullbackCongr hdm).hom.app
        c.schemeMap.conormal.obj).app ⊤).hom _ _)).trans
      (map_add (((Scheme.Modules.pullbackId c.source.U).hom.app
        c.schemeMap.conormal.obj).app ⊤).hom _ _)
  · intro t
    show ((dmModulePullback i hX hF).obj
          (dmBaseDifferentials hX toBaseX)).val.map (inv φ).op
        (show ((dmModulePullback i hX hF).obj
            (dmBaseDifferentials hX toBaseX)).val.obj (op (c.inStack T0)) from
          eMiso.inv.val.app (op T0) (ULift.up
            (((Scheme.Modules.pullbackCongr hdm).inv.app
                ((Scheme.Modules.pullback c.schemeMap).obj
                  (c.target.U.relativeDifferentials R))).app ⊤
              (((Scheme.Modules.pullbackId c.source.U).inv.app
                  ((Scheme.Modules.pullback c.schemeMap).obj
                    (c.target.U.relativeDifferentials R))).app ⊤
                (((Scheme.Modules.pullbackId c.source.U).hom.app
                    ((Scheme.Modules.pullback c.schemeMap).obj
                      (c.target.U.relativeDifferentials R))).app ⊤
                  (((Scheme.Modules.pullbackCongr hdm).hom.app
                      ((Scheme.Modules.pullback c.schemeMap).obj
                        (c.target.U.relativeDifferentials R))).app ⊤
                    ((eMiso.hom.val.app (op T0)
                      (show ((relativeChartRestriction c.source.object).obj
                          ((dmModulePullback i hX hF).obj
                            (dmBaseDifferentials hX toBaseX))).val.obj (op T0) from
                        ((dmModulePullback i hX hF).obj
                          (dmBaseDifferentials hX toBaseX)).val.map φ.op t)).down))))))) = t
    rw [pinv_left hdm]
    simp only [ULift.up_down]
    rw [Stacks.SheafOfModules.iso_inv_hom_app_apply eMiso (op T0), map_inv_cancel]
  · intro y
    show ((Scheme.Modules.pullbackId c.source.U).hom.app
          ((Scheme.Modules.pullback c.schemeMap).obj
            (c.target.U.relativeDifferentials R))).app ⊤
        (((Scheme.Modules.pullbackCongr hdm).hom.app
            ((Scheme.Modules.pullback c.schemeMap).obj
              (c.target.U.relativeDifferentials R))).app ⊤
          (ULift.down (eMiso.hom.val.app (op T0)
            (show ((relativeChartRestriction c.source.object).obj
                ((dmModulePullback i hX hF).obj
                  (dmBaseDifferentials hX toBaseX))).val.obj (op T0) from
              ((dmModulePullback i hX hF).obj
                  (dmBaseDifferentials hX toBaseX)).val.map φ.op
                (((dmModulePullback i hX hF).obj
                    (dmBaseDifferentials hX toBaseX)).val.map (inv φ).op
                  (show ((dmModulePullback i hX hF).obj
                      (dmBaseDifferentials hX toBaseX)).val.obj
                        (op (c.inStack T0)) from
                    eMiso.inv.val.app (op T0) (ULift.up
                      (((Scheme.Modules.pullbackCongr hdm).inv.app
                          ((Scheme.Modules.pullback c.schemeMap).obj
                            (c.target.U.relativeDifferentials R))).app ⊤
                        (((Scheme.Modules.pullbackId c.source.U).inv.app
                            ((Scheme.Modules.pullback c.schemeMap).obj
                              (c.target.U.relativeDifferentials R))).app ⊤
                          y))))))))) = y
    rw [map_cancel_inv, Stacks.SheafOfModules.iso_hom_app_apply_inv eMiso (op T0)]
    rw [pinv_right hdm]
  · intro s t
    show (((Scheme.Modules.pullbackId c.source.U).hom.app
          ((Scheme.Modules.pullback c.schemeMap).obj
            (c.target.U.relativeDifferentials R))).app ⊤).hom
        ((((Scheme.Modules.pullbackCongr hdm).hom.app
            ((Scheme.Modules.pullback c.schemeMap).obj
              (c.target.U.relativeDifferentials R))).app ⊤).hom
          (ULift.down (((eMiso.hom.val.app (op T0)).hom
            ((((dmModulePullback i hX hF).obj
                (dmBaseDifferentials hX toBaseX)).val.map φ.op).hom (s + t)))))) =
      (((Scheme.Modules.pullbackId c.source.U).hom.app
          ((Scheme.Modules.pullback c.schemeMap).obj
            (c.target.U.relativeDifferentials R))).app ⊤).hom
        ((((Scheme.Modules.pullbackCongr hdm).hom.app
            ((Scheme.Modules.pullback c.schemeMap).obj
              (c.target.U.relativeDifferentials R))).app ⊤).hom
          (ULift.down (((eMiso.hom.val.app (op T0)).hom
            ((((dmModulePullback i hX hF).obj
                (dmBaseDifferentials hX toBaseX)).val.map φ.op).hom s))))) +
      (((Scheme.Modules.pullbackId c.source.U).hom.app
          ((Scheme.Modules.pullback c.schemeMap).obj
            (c.target.U.relativeDifferentials R))).app ⊤).hom
        ((((Scheme.Modules.pullbackCongr hdm).hom.app
            ((Scheme.Modules.pullback c.schemeMap).obj
              (c.target.U.relativeDifferentials R))).app ⊤).hom
          (ULift.down (((eMiso.hom.val.app (op T0)).hom
            ((((dmModulePullback i hX hF).obj
                (dmBaseDifferentials hX toBaseX)).val.map φ.op).hom t)))))
    rw [map_add, map_add]
    exact (congrArg (((Scheme.Modules.pullbackId c.source.U).hom.app
        ((Scheme.Modules.pullback c.schemeMap).obj
          (c.target.U.relativeDifferentials R))).app ⊤).hom
      (map_add (((Scheme.Modules.pullbackCongr hdm).hom.app
        ((Scheme.Modules.pullback c.schemeMap).obj
          (c.target.U.relativeDifferentials R))).app ⊤).hom _ _)).trans
      (map_add (((Scheme.Modules.pullbackId c.source.U).hom.app
        ((Scheme.Modules.pullback c.schemeMap).obj
          (c.target.U.relativeDifferentials R))).app ⊤).hom _ _)
  · intro f s
    exact lin_gen eCiso f s
  · intro f t
    exact lin_gen eMiso f t
  · intro s
    show ((Scheme.Modules.pullbackId c.source.U).hom.app
          ((Scheme.Modules.pullback c.schemeMap).obj
            (c.target.U.relativeDifferentials R))).app ⊤
        (((Scheme.Modules.pullbackCongr hdm).hom.app
            ((Scheme.Modules.pullback c.schemeMap).obj
              (c.target.U.relativeDifferentials R))).app ⊤
          (ULift.down (eMiso.hom.val.app (op T0)
            (show ((relativeChartRestriction c.source.object).obj
                ((dmModulePullback i hX hF).obj
                  (dmBaseDifferentials hX toBaseX))).val.obj (op T0) from
              ((dmModulePullback i hX hF).obj
                  (dmBaseDifferentials hX toBaseX)).val.map φ.op
                ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i
                  toBaseX).val.app (op c.source.object) s))))) =
      Scheme.Modules.Hom.app
          (existsOrdinaryConormalDifferential (R := R) c.schemeMap).exists.choose ⊤
        (((Scheme.Modules.pullbackId c.source.U).hom.app
            c.schemeMap.conormal.obj).app ⊤
          (((Scheme.Modules.pullbackCongr hdm).hom.app
              c.schemeMap.conormal.obj).app ⊤
            ((eCiso.hom.val.app (op T0)
              (show ((relativeChartRestriction c.source.object).obj
                  (dmConormalModule i hX hF)).val.obj (op T0) from
                (dmConormalModule i hX hF).val.map φ.op s)).down)))
    have hrestr : ((relativeChartRestriction c.source.object).map
          (dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i toBaseX)).val.app
          (op T0)
          (show ((relativeChartRestriction c.source.object).obj
              (dmConormalModule i hX hF)).val.obj (op T0) from
            (dmConormalModule i hX hF).val.map φ.op s) =
        show ((relativeChartRestriction c.source.object).obj
            ((dmModulePullback i hX hF).obj
              (dmBaseDifferentials hX toBaseX))).val.obj (op T0) from
          ((dmModulePullback i hX hF).obj
              (dmBaseDifferentials hX toBaseX)).val.map φ.op
            ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i
              toBaseX).val.app (op c.source.object) s) :=
      ConcreteCategory.congr_hom
        ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i
          toBaseX).val.naturality φ.op) s
    have h2 : (ULift.down (eMiso.hom.val.app (op T0)
          (show ((relativeChartRestriction c.source.object).obj
              ((dmModulePullback i hX hF).obj
                (dmBaseDifferentials hX toBaseX))).val.obj (op T0) from
            ((dmModulePullback i hX hF).obj
                (dmBaseDifferentials hX toBaseX)).val.map φ.op
              ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford _) i
                toBaseX).val.app (op c.source.object) s)))) =
        (((Scheme.Modules.pullback (dmChartMap c T0)).map
            (existsOrdinaryConormalDifferential (R := R) c.schemeMap).exists.choose).app ⊤
          ((eCiso.hom.val.app (op T0)
            (show ((relativeChartRestriction c.source.object).obj
                (dmConormalModule i hX hF)).val.obj (op T0) from
              (dmConormalModule i hX hF).val.map φ.op s)).down)) := by
      rw [← hrestr]
      exact congrArg ULift.down (hdiff T0 _)
    rw [h2, pinv_map hdm]
  · intro b
    show ((Scheme.Modules.pullbackId c.source.U).hom.app
          ((Scheme.Modules.pullback c.schemeMap).obj
            (c.target.U.relativeDifferentials R))).app ⊤
        (((Scheme.Modules.pullbackCongr hdm).hom.app
            ((Scheme.Modules.pullback c.schemeMap).obj
              (c.target.U.relativeDifferentials R))).app ⊤
          ((eMiso.hom.val.app (op T0)
            (show ((relativeChartRestriction c.source.object).obj
                ((dmModulePullback i hX hF).obj
                  (dmBaseDifferentials hX toBaseX))).val.obj (op T0) from
              ((dmModulePullback i hX hF).obj
                  (dmBaseDifferentials hX toBaseX)).val.map φ.op
                sec(i; hX, hF; toBaseX; c, b))).down)) =
      c.schemeMap.pullbackSections (c.target.U.relativeDifferentials R) ⊤
        ((c.target.U.universalDerivation R).d (X := op ⊤) b)
    have hpoint : ((dmModulePullback i hX hF).obj
          (dmBaseDifferentials hX toBaseX)).val.map φ.op
          sec(i; hX, hF; toBaseX; c, b) =
        dmEvaluateDirectImage i hX hF _
          (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T0))
          (((dmModulePullbackAdj i hX hF).unit.app (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism toBaseX
              (schemeStack_isDeligneMumford _) hX).structureMap).1).val.app
              (op c.target.object)
            ((sheafDifferentialPair (inducedEtaleRingedToposMorphism toBaseX
              (schemeStack_isDeligneMumford _) hX).structureMap).2.d
                (dmChartFunction c.target b))) := by
      refine (dmEvaluateDirectImage_point_map i hX hF _ φ _ _).symm.trans ?_
      congr 1
      exact (dmSectionPairPoint_res i hX hF φ c.square).trans
        (congrArg _ (dmChartRestrictedSquare_def c T0).symm)
    rw [hpoint, hb T0 b]
    exact pinv_pb hdm _ _

end HodgeAtoms

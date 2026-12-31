module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_realization_scheme_hom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactness
import StacksFrontier.AlgebraicGeometry.ClosedImmersion.ClosedSubtopos.Sets
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.cocontinuous

import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.geometric_chain_left_chart_section
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization_finite_type
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.GeneratingFamily

public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- The realization of a morphism of quasi-coherent modules. -/
def etaleModuleRealizationMap {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (g : X ⟶ AlgSpace.ofScheme.obj Z) {M N : Z.Modules} (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent) (ψ : M ⟶ N) :
    etaleModuleRealization X Z g M hM ⟶ etaleModuleRealization X Z g N hN := by
  letI : ∀ T : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ,
      Module (((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).obj T))
        (((chartRealization X Z g M hM).presheaf ⋙ AddCommGrpCat.uliftFunctor).obj T) :=
    fun T => inferInstanceAs (Module _
      (ULift ((chartRealization X Z g M hM).obj T)))
  letI : ∀ T : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ,
      Module (((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).obj T))
        (((chartRealization X Z g N hN).presheaf ⋙ AddCommGrpCat.uliftFunctor).obj T) :=
    fun T => inferInstanceAs (Module _
      (ULift ((chartRealization X Z g N hN).obj T)))
  refine ⟨{ app := fun T => ModuleCat.ofHom { toFun := fun y => ULift.up (((Scheme.Modules.pullback (schemeChartToBase T.unop (HodgeAtoms.Stack.ofPresheafHom g.hom))).map ψ).app ⊤ y.down), map_add' := ?_, map_smul' := ?_ }, naturality := ?_ }⟩
  · intro x y
    apply ULift.ext
    show _ = _
    exact map_add _ _ _
  · intro a y
    apply ULift.ext
    show (((Scheme.Modules.pullback (schemeChartToBase T.unop (HodgeAtoms.Stack.ofPresheafHom g.hom))).map ψ).app ⊤ (a • y).down) = _
    have h1 := etaleModuleRealization_smul_down X Z g M hM T.unop a y
    have h2 := etaleModuleRealization_smul_down X Z g N hN T.unop a
      (ULift.up (((Scheme.Modules.pullback (schemeChartToBase T.unop (HodgeAtoms.Stack.ofPresheafHom g.hom))).map ψ).app ⊤ y.down))
    rw [h1]
    simp only [RingHom.id_apply]
    rw [h2]
    exact (((Scheme.Modules.pullback (schemeChartToBase T.unop (HodgeAtoms.Stack.ofPresheafHom g.hom))).map ψ).val.app (op ⊤)).hom.map_smul _ _
  · intro T' T f
    obtain ⟨T'⟩ := T'
    obtain ⟨T⟩ := T
    let j := f.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply ULift.ext
    change (((Scheme.Modules.pullback (schemeChartToBase T (ofPresheafHom g.hom))).map ψ).app ⊤
        (((etaleModuleRealization X Z g M hM).val.map j.op y).down)) =
      ((etaleModuleRealization X Z g N hN).val.map j.op
        (ULift.up (((Scheme.Modules.pullback (schemeChartToBase T' (ofPresheafHom g.hom))).map ψ).app ⊤ y.down))).down
    rw [etaleModuleRealization_map_down_eq X Z g M hM j,
      etaleModuleRealization_map_down_eq X Z g N hN j]
    exact (Scheme.Modules.bigSectionsRestrict_naturality ψ (Over.homMk
      (U := Over.mk (schemeChartToBase T (ofPresheafHom g.hom)))
      (V := Over.mk (schemeChartToBase T' (ofPresheafHom g.hom)))
      (dmEtaleChartMap (Z := ofAlgSpace X) (W := T') (W' := T) j.hom)
      (dmEtaleChartMap_comp_schemeChartToBase j _)) y.down).symm

/-- Extracting a scheme morphism from the realization of a scheme morphism recovers it. -/
theorem etaleRealizationToSchemeHom_etaleModuleRealizationMap {X : AlgSpace.{u}}
    {Z : Scheme.{u}} (e : X ≅ AlgSpace.ofScheme.obj Z) {M N : Z.Modules}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) (ψ : M ⟶ N) :
    etaleRealizationToSchemeHom X Z e M N hM hN
        (etaleModuleRealizationMap e.hom hM hN ψ) = ψ := by
  apply Scheme.Modules.hom_ext
  intro O
  ext s
  have hg0 : schemeChartToBase (openChartObj X Z e O)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom) = O.ι :=
    schemeChartToBase_openChartObj X Z e O
  have htop : (⊤ : (openChartObj X Z e O).U.Opens) ≤
      (schemeChartToBase (openChartObj X Z e O)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) ⁻¹ᵁ O := by
    rw [hg0]
    exact fun x _ => x.2
  have gen : ∀ (g : (openChartObj X Z e O).U ⟶ Z) (hg : g = O.ι)
      (h : (⊤ : (openChartObj X Z e O).U.Opens) ≤ g ⁻¹ᵁ O),
      Function.Injective (g.pullbackSectionsLE N O ⊤ h) := by
    intro g hg h
    subst hg
    exact (Scheme.Modules.bijective_pullbackSectionsLE_ι N O ⊤ rfl).1
  have hinj : Function.Injective
      ((schemeChartToBase (openChartObj X Z e O)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE N O ⊤ htop) :=
    gen _ hg0 htop
  apply hinj
  rw [etaleRealizationToSchemeHom_app_spec X Z e M N hM hN
    (etaleModuleRealizationMap e.hom hM hN ψ) (openChartObj X Z e O) O htop s]
  simp only [etaleModuleRealizationMap]
  exact Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ ψ s

/-- Restriction to a chart preserves epimorphisms. -/
theorem epi_relativeChartRestriction_map {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {M N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (p : M ⟶ N) [Epi p] :
    Epi ((relativeChartRestriction V).map p) := by
  have : (relativeChartSiteFunctor V).IsContinuous
      (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) :=
    relativeChartSiteFunctor_continuous V
  have : (relativeChartSiteFunctor V).IsCocontinuous
      (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) :=
    relativeChartSiteFunctor_isCocontinuous hX V
  have : (relativeChartRestriction V).PreservesEpimorphisms :=
    Stacks.SheafOfModules.pushforward_preservesEpimorphisms (φ := _)
  infer_instance

/-- On an affine chart pullbacks of sections from an affine open generate. -/
theorem etaleModuleRealization_affine_ext {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (g : X ⟶ AlgSpace.ofScheme.obj Z) {M : Z.Modules} (hM : M.IsQuasicoherent)
    {N : Z.Modules} (hN : N.IsQuasicoherent)
    (f f' : etaleModuleRealization X Z g M hM ⟶ etaleModuleRealization X Z g N hN)
    (h : ∀ (Tc : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
      (O : Z.Opens)
      (hO : (⊤ : Tc.U.Opens) ≤
        (schemeChartToBase Tc (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⁻¹ᵁ O)
      (s : Γ(M, O)),
      f.val.app (op Tc) (ULift.up
        ((schemeChartToBase Tc (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
          M O ⊤ hO s)) =
      f'.val.app (op Tc) (ULift.up
        ((schemeChartToBase Tc (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
          M O ⊤ hO s)))
    (W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hV : IsAffine W.U) (O : Z.Opens) (hO : IsAffineOpen O)
    (htop : (⊤ : W.U.Opens) ≤ (schemeChartToBase W (ofPresheafHom g.hom)) ⁻¹ᵁ O)
    (v : (etaleModuleRealization X Z g M hM).val.obj (op W)) :
    f.val.app (op W) v = f'.val.app (op W) v := by
  let l := schemeChartToBase W (ofPresheafHom g.hom)
  have : M.IsQuasicoherent := hM
  let P := (Scheme.Modules.pullback l).obj M
  suffices ∀ t : Γ(P, ⊤), f.val.app (op W) (ULift.up t) = f'.val.app (op W) (ULift.up t) from
    this v.down
  intro t
  have hv : t ∈ Submodule.span Γ(W.U, ⊤)
      (Set.range fun s : Γ(M, O) => l.pullbackSectionsLE M O ⊤ htop s) := by
    have he := Stacks.AlgebraicGeometry.span_pullbackSection_eq_top l M hO
      (isAffineOpen_top W.U) htop
    have hfun : (fun s : Γ(M,O) => l.pullbackSectionsLE M O ⊤ htop s) =
        (fun s : Γ(M,O) => Stacks.AlgebraicGeometry.pullbackSectionHom l M O ⊤ htop s) := by
      funext s
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
      rfl
    rw [hfun, he]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,rfl⟩ := hx
    exact h W O htop s
  | zero => exact (f.val.app (op W)).hom.map_zero.trans (f'.val.app (op W)).hom.map_zero.symm
  | add x y _ _ hx hy =>
    exact ((f.val.app (op W)).hom.map_add (ULift.up x) (ULift.up y)).trans
      ((congrArg₂ (· + ·) hx hy).trans
        ((f'.val.app (op W)).hom.map_add (ULift.up x) (ULift.up y)).symm)
  | smul r x _ hx =>
    let d : (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).obj (op W) := globalFunctionsMap W.chart.hom.hom
      ((representedGlobalSectionsEvaluation W.U).symm r)
    have hd : representedGlobalSectionsEvaluation W.U (globalFunctionsMap W.chart.inv.hom d) = r := by
      have hid : W.chart.inv.hom ≫ W.chart.hom.hom = 𝟙 _ :=
        congrArg (fun φ => φ.hom) W.chart.inv_hom_id
      exact (congrArg (representedGlobalSectionsEvaluation W.U)
        ((globalFunctionsMap_comp_apply _ _ _).trans
          ((congrArg (fun φ => globalFunctionsMap φ
            ((representedGlobalSectionsEvaluation W.U).symm r)) hid).trans
            (globalFunctionsMap_id_apply _)))).trans (RingEquiv.apply_symm_apply _ _)
    have hd' : (ULift.up (r • x) : (etaleModuleRealization X Z g M hM).val.obj (op W)) =
        d • (ULift.up x : (etaleModuleRealization X Z g M hM).val.obj (op W)) := by
      apply ULift.ext
      rw [etaleModuleRealization_smul_down, hd]
    rw [hd']
    exact ((f.val.app (op W)).hom.map_smul d (ULift.up x)).trans
      ((congrArg (d • ·) hx).trans ((f'.val.app (op W)).hom.map_smul d (ULift.up x)).symm)

/-- Restricting to the open subscheme detects equality on the open. -/
theorem bigSectionsRestrict_ι_injective {Y Z : Scheme.{u}} (N : Z.Modules)
    (k : Y ⟶ Z) (V : Y.Opens) (l : V.toScheme ⟶ Z)
    (j : V.toScheme ⟶ Y) (hj : j = V.ι) (hw : j ≫ k = l)
    (x y : Γ((Scheme.Modules.pullback k).obj N, ⊤))
    (he : Scheme.Modules.bigSectionsRestrict N (Over.homMk j hw : Over.mk l ⟶ Over.mk k) x =
        Scheme.Modules.bigSectionsRestrict N (Over.homMk j hw : Over.mk l ⟶ Over.mk k) y) :
    ((Scheme.Modules.pullback k).obj N).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op x =
      ((Scheme.Modules.pullback k).obj N).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op y := by
  subst j l
  exact (Scheme.Modules.bijective_bigSectionsRestrictLE_ι N k V rfl).1
    ((Scheme.Modules.bigSectionsRestrict_homMk_ι N (Over.mk k) V x).symm.trans
      (he.trans (Scheme.Modules.bigSectionsRestrict_homMk_ι N (Over.mk k) V y)))

/-- The open immersion into a chart is induced by an arrow of the étale site. -/
theorem exists_etaleRealization_open_arrow {X : AlgSpace.{u}}
    (Tc : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (V : Tc.U.Opens) :
  let Vc := openChartObj Tc.object.V Tc.U Tc.chart V
  let W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) :=
    ⟨(relativeChartSiteFunctor Tc.object).obj Vc, V.toScheme, Iso.refl _⟩
  ∃ a : W ⟶ Tc, dmEtaleChartMap (Z := ofAlgSpace X) (W := Tc) (W' := W) a.hom = V.ι := by
  intro Vc W
  let a : W ⟶ Tc := InducedCategory.homMk
    (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map V.ι ≫ Tc.chart.inv)
      (fun _ _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _))
  have ha : dmEtaleChartMap (Z := ofAlgSpace X) (W := Tc) (W' := W) a.hom = V.ι := by
    rw [dmEtaleChartMap_def]
    apply AlgSpace.ofScheme.map_injective
    rw [AlgSpace.ofScheme.map_preimage]
    change 𝟙 _ ≫ (AlgSpace.ofScheme.map V.ι ≫ Tc.chart.inv) ≫ Tc.chart.hom = _
    simp
  exact ⟨a,ha⟩

/-- A morphism out of an étale realization is determined by its values on pulled-back sections
over opens. -/
theorem etaleModuleRealization_hom_ext {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (g : X ⟶ AlgSpace.ofScheme.obj Z) {M : Z.Modules} (hM : M.IsQuasicoherent)
    {N : Z.Modules} (hN : N.IsQuasicoherent)
    (f f' : etaleModuleRealization X Z g M hM ⟶ etaleModuleRealization X Z g N hN)
    (h : ∀ (Tc : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
      (O : Z.Opens)
      (hO : (⊤ : Tc.U.Opens) ≤
        (schemeChartToBase Tc (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⁻¹ᵁ O)
      (s : Γ(M, O)),
      f.val.app (op Tc) (ULift.up
        ((schemeChartToBase Tc (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
          M O ⊤ hO s)) =
      f'.val.app (op Tc) (ULift.up
        ((schemeChartToBase Tc (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
          M O ⊤ hO s))) :
    f = f' := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro T
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨Tc⟩ := T
  refine ULift.down_injective (α := Γ((Scheme.Modules.pullback
    (schemeChartToBase Tc (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)) ?_
  let k := schemeChartToBase Tc (ofPresheafHom g.hom)
  let R := (Scheme.Modules.pullback k).obj N
  refine TopCat.Presheaf.IsSheaf.section_ext (F := R.val.presheaf) (U := op ⊤) R.isSheaf ?_
  intro x _
  obtain ⟨O,hO,hxO,_⟩ := exists_isAffineOpen_mem_and_subset
    (show k x ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨V,hV,hxV,hVO⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ k ⁻¹ᵁ O from hxO)
  refine ⟨V, le_top, hxV, ?_⟩
  let Vc := openChartObj Tc.object.V Tc.U Tc.chart V
  let W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) :=
    ⟨(relativeChartSiteFunctor Tc.object).obj Vc, V.toScheme, Iso.refl _⟩
  obtain ⟨a, ha⟩ := exists_etaleRealization_open_arrow Tc V
  let l := schemeChartToBase W (ofPresheafHom g.hom)
  have hl : V.ι ≫ k = l := by
    rw [← ha]
    exact dmEtaleChartMap_comp_schemeChartToBase a _
  have htop : (⊤ : W.U.Opens) ≤ l ⁻¹ᵁ O := by
    rw [← hl]
    intro t _
    exact hVO t.2
  have hh := etaleModuleRealization_affine_ext g hM hN f f' h W hV O hO htop
  have heq := (PresheafOfModules.naturality_apply f.val a.op y).symm.trans
    ((hh _).trans (PresheafOfModules.naturality_apply f'.val a.op y))
  have hd := congrArg ULift.down heq
  rw [etaleModuleRealization_map_down_eq, etaleModuleRealization_map_down_eq] at hd
  exact bigSectionsRestrict_ι_injective N k V l _ ha
    (dmEtaleChartMap_comp_schemeChartToBase a _) _ _ hd

/-- Extracting a scheme morphism from a morphism of étale realizations preserves epimorphisms. -/
theorem etaleRealizationToSchemeHom_epi_of_epi {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (e : X ≅ AlgSpace.ofScheme.obj Z) {M N : Z.Modules} (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X Z e.hom M hM ⟶ etaleModuleRealization X Z e.hom N hN)
    [Epi φ] :
    Epi (etaleRealizationToSchemeHom X Z e M N hM hN φ) := by
  let f := etaleRealizationToSchemeHom X Z e M N hM hN φ
  have : M.IsQuasicoherent := hM
  have : N.IsQuasicoherent := hN
  have hW : (Limits.cokernel f).IsQuasicoherent := inferInstance
  have key : φ ≫ etaleModuleRealizationMap e.hom hN hW (Limits.cokernel.π f) =
      φ ≫ etaleModuleRealizationMap e.hom hN hW (0 : N ⟶ Limits.cokernel f) := by
    apply etaleModuleRealization_hom_ext e.hom hM
    intro T O hO s
    have hφapp : φ.val.app (op T) (ULift.up
        ((schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE
          M O ⊤ hO s)) =
        ULift.up ((schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE
          N O ⊤ hO (f.app O s)) := by
      apply ULift.ext
      exact (etaleRealizationToSchemeHom_app_spec X Z e M N hM hN φ T O hO s).symm
    have hπ0 : (Limits.cokernel.π f).app O (f.app O s) = 0 := by
      show (f ≫ Limits.cokernel.π f).app O s = 0
      rw [Limits.cokernel.condition]
      simp
    show (etaleModuleRealizationMap e.hom hN hW (Limits.cokernel.π f)).val.app (op T)
        (φ.val.app (op T) _) =
      (etaleModuleRealizationMap e.hom hN hW (0 : N ⟶ Limits.cokernel f)).val.app (op T)
        (φ.val.app (op T) _)
    rw [hφapp]
    have hleft : (etaleModuleRealizationMap e.hom hN hW (Limits.cokernel.π f)).val.app (op T)
        (ULift.up ((schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE
          N O ⊤ hO (f.app O s))) =
        ULift.up ((schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE
          (Limits.cokernel f) O ⊤ hO ((Limits.cokernel.π f).app O (f.app O s))) := by
      apply ULift.ext
      simp only [etaleModuleRealizationMap]
      exact Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ (Limits.cokernel.π f) (f.app O s)
    rw [hleft, hπ0]
    simp [etaleModuleRealizationMap]; rfl
  have hR : etaleModuleRealizationMap e.hom hN hW (Limits.cokernel.π f) =
      etaleModuleRealizationMap e.hom hN hW (0 : N ⟶ Limits.cokernel f) :=
    (cancel_epi φ).mp key
  have hπ : Limits.cokernel.π f = 0 := by
    rw [← etaleRealizationToSchemeHom_etaleModuleRealizationMap e hN hW (Limits.cokernel.π f),
      ← etaleRealizationToSchemeHom_etaleModuleRealizationMap e hN hW
        (0 : N ⟶ Limits.cokernel f), hR]
  apply Preadditive.epi_of_cokernel_zero
  exact hπ

end HodgeAtoms.Stack

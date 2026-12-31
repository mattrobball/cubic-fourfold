module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».chow.principal_length_etale_base_change
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
import Hironaka.Scheme.Smooth.Origin
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import HodgeAtoms.Nodes.«def».chow.api.rationalFunction_apply
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open AlgebraicGeometry.Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u u₁ v₁ w₁ w₂ w₃

/- The ring map from regular functions on an open of a scheme chart to the
corresponding value of the sheafified structure presheaf on the chart site. -/
private def chartRingHom (S_pf : SchPseudofunctor.{u})
    (T : Scheme.{u}) (qT : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans S_pf)
    (hqT : IsRepresentableWith (HoldsViaSome @Etale) qT) (W : T.Opens) :
    Γ(T, W) →+*
      (structureSheaf S_pf).obj.obj
        (op (zariskiRestrictionObj S_pf T qT hqT W)) :=
  ((CategoryTheory.toSheafify (etaleTopology S_pf)
      (structurePresheaf S_pf ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app
      (op (zariskiRestrictionObj S_pf T qT hqT W))).hom.comp
    ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation W.toScheme).symm.toRingHom.comp
      (T.restrictFunctorΓ.inv.app (op W)).hom)

/- The canonical ring equivalence on an open of an étale scheme chart is the
composite of restriction, inverse represented global-sections evaluation, and
the structure-presheaf sheafification isomorphism. -/
private def chartRingEquiv (S_pf : SchPseudofunctor.{u})
    (T : Scheme.{u})
    (qT : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans S_pf)
    (hqT : IsRepresentableWith (HoldsViaSome @Etale) qT) (W : T.Opens) :
    Γ(T, W) ≃+*
      (structureSheaf S_pf).obj.obj
        (op (zariskiRestrictionObj S_pf T qT hqT W)) :=
  let hStructure : Presheaf.IsSheaf (etaleTopology S_pf)
      (structurePresheaf S_pf ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget
      (J := etaleTopology S_pf)
      (P' := structurePresheaf S_pf ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
      (s := forget RingCat)).2
    rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
    rw [etaleTopology, Precoverage.isSheaf_toGrothendieck_iff]
    intro V W f R hR
    exact HodgeAtoms.Stack.structurePresheaf_etaleCoverDescent S_pf f R hR
  let ir := CategoryTheory.isoSheafify (etaleTopology S_pf) hStructure
  (((T.restrictFunctorΓ.symm.app (op W)).commRingCatIsoToRingEquiv).trans
    (HodgeAtoms.Stack.representedGlobalSectionsEvaluation W.toScheme).symm).trans
    ((ir.app (op (zariskiRestrictionObj S_pf T qT hqT W))).ringCatIsoToRingEquiv)

private theorem chartRingHom_bijective (X : StackInGroupoids.{u}) (_hX : IsDeligneMumford X)
    (T : Scheme.{u}) (qT : StackInGroupoids.Hom (schemeStack T) X)
    (hqT : IsRepresentableWith (HoldsViaSome @Etale) qT) (W : T.Opens) :
    Function.Bijective (chartRingHom X.toSchPseudofunctor T qT hqT W) :=
  (chartRingEquiv X.toSchPseudofunctor T qT hqT W).bijective

private theorem chartRingHom_res (S_pf : SchPseudofunctor.{u})
    (T : Scheme.{u}) (qT : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans S_pf)
    (hqT : IsRepresentableWith (HoldsViaSome @Etale) qT)
    {W₁ W₂ : T.Opens} (i : W₁ ⟶ W₂) (r : Γ(T, W₂)) :
    (structureSheaf S_pf).obj.map (zariskiRestrictionMap S_pf T qT hqT i).op
        (chartRingHom S_pf T qT hqT W₂ r) =
      chartRingHom S_pf T qT hqT W₁ (T.presheaf.map i.op r) :=
  HodgeAtoms.Stack.openRestriction_ringNaturality S_pf T
    (zariskiRestrictionSiteFunctor S_pf T qT hqT) (fun _ => rfl) (fun _ => HEq.rfl)
    (fun W => (HodgeAtoms.Stack.representedGlobalSectionsEvaluation W.toScheme).symm.toRingHom.comp
      (T.restrictFunctorΓ.inv.app (op W)).hom)
    (fun _ _ _ _ => rfl) i r

private theorem zariskiRestriction_hom_map_smul
    {S_pf : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans S_pf}
    {hp : IsRepresentableWith (HoldsViaSome @Etale) p}
    {M : SheafOfModules.{u + 1} (structureSheaf S_pf)}
    {Mchart : U.Modules}
    (hMchart : uliftModulePresheaf.{u + 1} _ Mchart.val ≅
      ((zariskiRestriction S_pf U p hp).obj M).val)
    (W : U.Opens) (r : Γ(U, W)) (m : Mchart.val.obj (op W)) :
    (show M.val.obj (op (zariskiRestrictionObj S_pf U p hp W)) from
        hMchart.hom.app (op W) (ULift.up (r • m))) =
      chartRingHom S_pf U p hp W r •
        (show M.val.obj (op (zariskiRestrictionObj S_pf U p hp W)) from
          hMchart.hom.app (op W) (ULift.up m)) :=
  (hMchart.hom.app (op W)).hom.map_smul r (ULift.up m)

/- The chart comparison isomorphism commutes with restriction to smaller opens. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_chart_data_independent.0.HodgeAtoms.Stack.IntegralSubstack.zariskiRestriction_hom_naturality"]
theorem zariskiRestriction_hom_naturality
    {S_pf : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans S_pf}
    {hp : IsRepresentableWith (HoldsViaSome @Etale) p}
    {M : SheafOfModules.{u + 1} (structureSheaf S_pf)}
    {Mchart : U.Modules}
    (hMchart : uliftModulePresheaf.{u + 1} _ Mchart.val ≅
      ((zariskiRestriction S_pf U p hp).obj M).val)
    {W₁ W₂ : U.Opens} (i : W₁ ⟶ W₂) (m : Mchart.val.obj (op W₂)) :
    (hMchart.hom.app (op W₁) (ULift.up (Mchart.val.map i.op m)) :
        M.val.obj (op (zariskiRestrictionObj S_pf U p hp W₁))) =
      M.val.map (zariskiRestrictionMap S_pf U p hp i).op (hMchart.hom.app (op W₂) (ULift.up m)) :=
  ConcreteCategory.congr_hom (hMchart.hom.naturality i.op) (ULift.up m)

/- Applying the inverse chart comparison and then the comparison recovers the
given section of the restricted module. -/
private theorem zariskiRestriction_hom_inv_apply
    {S_pf : SchPseudofunctor.{u}} {U : Scheme.{u}}
    {p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans S_pf}
    {hp : IsRepresentableWith (HoldsViaSome @Etale) p}
    {M : SheafOfModules.{u + 1} (structureSheaf S_pf)}
    {Mchart : U.Modules}
    (hMchart : uliftModulePresheaf.{u + 1} _ Mchart.val ≅
      ((zariskiRestriction S_pf U p hp).obj M).val)
    (W : U.Opens) (τ : M.val.obj (op (zariskiRestrictionObj S_pf U p hp W))) :
    (hMchart.hom.app (op W) (ULift.up (hMchart.inv.app (op W) τ).down) :
        M.val.obj (op (zariskiRestrictionObj S_pf U p hp W))) = τ :=
  congr($(hMchart.inv_hom_id).app (op W) τ)

@[blueprint "_private.HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_chart_data_independent.0.HodgeAtoms.Stack.IntegralSubstack.zariskiRestriction_hom_injective"]
theorem zariskiRestriction_hom_injective
    {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{w₁}}
    {Mchart : PresheafOfModules.{w₂} R} {N : PresheafOfModules.{max w₂ w₃} R}
    (hMchart : uliftModulePresheaf.{w₃} R Mchart ≅ N)
    (W : Cᵒᵖ) {m₁ m₂ : Mchart.obj W}
    (h : (hMchart.hom.app W (ULift.up m₁) : N.obj W) =
      (hMchart.hom.app W (ULift.up m₂) : N.obj W)) :
    m₁ = m₂ := by
  apply ULift.up_injective
  have hinv := congrArg (hMchart.inv.app W) h
  have h1 : hMchart.inv.app W (hMchart.hom.app W (ULift.up m₁)) = ULift.up m₁ :=
    congr($(hMchart.hom_inv_id).app W (ULift.up m₁))
  have h2 : hMchart.inv.app W (hMchart.hom.app W (ULift.up m₂)) = ULift.up m₂ :=
    congr($(hMchart.hom_inv_id).app W (ULift.up m₂))
  exact h1.symm.trans (hinv.trans h2)

private theorem unitIso_map_one
    {S_pf : SchPseudofunctor.{u}} {M : SheafOfModules.{u + 1} (structureSheaf S_pf)}
    {R'_et A B : AlgebraicSpaceEtaleObject S_pf}
    {iA : A ⟶ R'_et} {iB : B ⟶ R'_et} (g : A ⟶ B) (hg : g ≫ iB = iA)
    (eM : _root_.SheafOfModules.unit ((structureSheaf S_pf).over R'_et) ≅ M.over R'_et) :
    (M.val.map g.op
        (show M.val.obj (op B) from
          eM.hom.val.app (op (Over.mk iB)) (1 : (structureSheaf S_pf).obj.obj (op B))) :
        M.val.obj (op A)) =
      eM.hom.val.app (op (Over.mk iA)) (1 : (structureSheaf S_pf).obj.obj (op A)) := by
  let i_over : Over.mk iA ⟶ Over.mk iB := Over.homMk g hg
  have hnat := ConcreteCategory.congr_hom (eM.hom.val.naturality i_over.op)
    (1 : ((structureSheaf S_pf).over R'_et).obj.obj (op (Over.mk iB)))
  change eM.hom.val.app (op (Over.mk iA)) ((structureSheaf S_pf).obj.map g.op 1) =
    M.val.map g.op (eM.hom.val.app (op (Over.mk iB)) (1 : (structureSheaf S_pf).obj.obj (op B))) at hnat
  rw [map_one] at hnat
  exact hnat.symm

private theorem unitIso_smul_one
    {S_pf : SchPseudofunctor.{u}} {M : SheafOfModules.{u + 1} (structureSheaf S_pf)}
    {R'_et A : AlgebraicSpaceEtaleObject S_pf} {iA : A ⟶ R'_et}
    (eM : _root_.SheafOfModules.unit ((structureSheaf S_pf).over R'_et) ≅ M.over R'_et)
    (x : M.val.obj (op A)) :
    x = (show (structureSheaf S_pf).obj.obj (op A) from eM.inv.val.app (op (Over.mk iA)) x) •
      (show M.val.obj (op A) from
        eM.hom.val.app (op (Over.mk iA)) (1 : (structureSheaf S_pf).obj.obj (op A))) := by
  let r : (structureSheaf S_pf).obj.obj (op A) := eM.inv.val.app (op (Over.mk iA)) x
  have h2 : (eM.hom.val.app (op (Over.mk iA)) r : M.val.obj (op A)) = x :=
    congr($(eM.inv_hom_id).val.app (op (Over.mk iA)) x)
  have h3 := (eM.hom.val.app (op (Over.mk iA))).hom.map_smul
    (r : ((structureSheaf S_pf).over R'_et).obj.obj (op (Over.mk iA)))
    (1 : ((structureSheaf S_pf).over R'_et).obj.obj (op (Over.mk iA)))
  change (eM.hom.val.app (op (Over.mk iA)) (r * (1 : (structureSheaf S_pf).obj.obj (op A))) :
      M.val.obj (op A)) =
    r • (show M.val.obj (op A) from
      eM.hom.val.app (op (Over.mk iA)) (1 : (structureSheaf S_pf).obj.obj (op A))) at h3
  rw [mul_one] at h3
  exact h2.symm.trans h3

private theorem unitIso_inv_smul_one
    {S_pf : SchPseudofunctor.{u}} {M : SheafOfModules.{u + 1} (structureSheaf S_pf)}
    {R'_et A : AlgebraicSpaceEtaleObject S_pf} {iA : A ⟶ R'_et}
    (eM : _root_.SheafOfModules.unit ((structureSheaf S_pf).over R'_et) ≅ M.over R'_et)
    (r : (structureSheaf S_pf).obj.obj (op A)) :
    (eM.inv.val.app (op (Over.mk iA))
      (r • (show M.val.obj (op A) from
        eM.hom.val.app (op (Over.mk iA)) (1 : (structureSheaf S_pf).obj.obj (op A)))) :
      (structureSheaf S_pf).obj.obj (op A)) = r := by
  have hsm := (eM.inv.val.app (op (Over.mk iA))).hom.map_smul
    (r : ((structureSheaf S_pf).over R'_et).obj.obj (op (Over.mk iA)))
    (eM.hom.val.app (op (Over.mk iA)) (1 : (structureSheaf S_pf).obj.obj (op A)))
  have hinv1 : (eM.inv.val.app (op (Over.mk iA))).hom
      (eM.hom.val.app (op (Over.mk iA)) (1 : (structureSheaf S_pf).obj.obj (op A))) =
      (1 : ((structureSheaf S_pf).over R'_et).obj.obj (op (Over.mk iA))) :=
    congr($(eM.hom_inv_id).val.app (op (Over.mk iA))
      (1 : ((structureSheaf S_pf).over R'_et).obj.obj (op (Over.mk iA))))
  rw [hinv1] at hsm
  exact hsm.trans (mul_one r)

private theorem module_map_comp_eq
    {S_pf : SchPseudofunctor.{u}} {M : SheafOfModules.{u + 1} (structureSheaf S_pf)}
    {A B₁ B₂ C : AlgebraicSpaceEtaleObject S_pf}
    {g₁ : A ⟶ B₁} {f₁ : B₁ ⟶ C} {g₂ : A ⟶ B₂} {f₂ : B₂ ⟶ C}
    (h : g₁ ≫ f₁ = g₂ ≫ f₂) (x : M.val.obj (op C)) :
    (M.val.map g₁.op (M.val.map f₁.op x) : M.val.obj (op A)) =
      M.val.map g₂.op (M.val.map f₂.op x) := by
  have h1 : (M.val.map g₁.op (M.val.map f₁.op x) : M.val.obj (op A)) = M.val.map (g₁ ≫ f₁).op x :=
    (M.val.map_comp_apply f₁.op g₁.op x).symm
  have h2 : (M.val.map g₂.op (M.val.map f₂.op x) : M.val.obj (op A)) = M.val.map (g₂ ≫ f₂).op x :=
    (M.val.map_comp_apply f₂.op g₂.op x).symm
  rw [h1, h2, h]

/- The arrow from a chart restricted to an open to the original chart, given by
the open immersion and the identity comparison of the restricted chart. -/
private def chartInclSite (S_pf : SchPseudofunctor.{u}) (T : Scheme.{u})
    (qT : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans S_pf)
    (hqT : IsRepresentableWith (HoldsViaSome @Etale) qT) (W : T.Opens) :
    zariskiRestrictionObj S_pf T qT hqT W ⟶
      (⟨AlgSpace.ofScheme.obj T, qT, hqT⟩ : AlgebraicSpaceEtaleObject S_pf) :=
  ⟨AlgSpace.ofScheme.map W.ι,
    @Iso.refl ((ofAlgSpace (AlgSpace.ofScheme.obj W.toScheme)).toSchPseudofunctor ⟶ S_pf)
      Pseudofunctor.StrongTrans.homCategory
      (zariskiRestrictionObj S_pf T qT hqT W).v⟩

private theorem chartInclSite_α (S_pf : SchPseudofunctor.{u}) (T : Scheme.{u})
    (qT : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans S_pf)
    (hqT : IsRepresentableWith (HoldsViaSome @Etale) qT) (W : T.Opens)
    (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ W.toScheme) :
    (EtaleSiteHom.α (chartInclSite S_pf T qT hqT W) B x).hom = 𝟙 _ := by
  have h1 : (EtaleSiteHom.α (chartInclSite S_pf T qT hqT W) B x).hom =
      ((chartInclSite S_pf T qT hqT W).iso.hom.as.app ⟨B⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) :=
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom (chartInclSite S_pf T qT hqT W).iso ⟨B⟩)
  exact h1

private theorem chartInclSite_mono (S_pf : SchPseudofunctor.{u}) (T : Scheme.{u})
    (qT : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans S_pf)
    (hqT : IsRepresentableWith (HoldsViaSome @Etale) qT) (W : T.Opens) :
    Mono (chartInclSite S_pf T qT hqT W) := by
  refine ⟨fun {A} g₁ g₂ hg => ?_⟩
  have hφ : EtaleSiteHom.φ g₁ = EtaleSiteHom.φ g₂ := by
    have hφ_comp : EtaleSiteHom.φ g₁ ≫ AlgSpace.ofScheme.map W.ι =
        EtaleSiteHom.φ g₂ ≫ AlgSpace.ofScheme.map W.ι := congrArg EtaleSiteHom.φ hg
    apply ObjectProperty.hom_ext
    have h1 : (EtaleSiteHom.φ g₁).hom ≫ yoneda.map W.ι =
        (EtaleSiteHom.φ g₂).hom ≫ yoneda.map W.ι := congrArg (fun m => m.hom) hφ_comp
    have : Mono (yoneda.map W.ι) := inferInstance
    exact (cancel_mono (yoneda.map W.ι)).mp h1
  cases g₁ with | mk φ₁ iso₁ =>
  cases g₂ with | mk φ₂ iso₂ =>
  dsimp at hφ
  subst hφ
  refine EtaleSiteHom.ext_α rfl fun B x => ?_
  have hα_eq : (EtaleSiteHom.α (({ φ := φ₁, iso := iso₁ } : A ⟶ _) ≫
      chartInclSite S_pf T qT hqT W) B x).hom =
      (EtaleSiteHom.α (({ φ := φ₁, iso := iso₂ } : A ⟶ _) ≫
      chartInclSite S_pf T qT hqT W) B x).hom := by
    have h : ∀ (f₁ f₂ : A ⟶ ⟨AlgSpace.ofScheme.obj T, qT, hqT⟩), f₁ = f₂ →
        (EtaleSiteHom.α f₁ B x).hom ≍ (EtaleSiteHom.α f₂ B x).hom := by
      rintro f₁ _ rfl; exact HEq.rfl
    exact eq_of_heq (h _ _ hg)
  rw [EtaleSiteHom.comp_α_hom, EtaleSiteHom.comp_α_hom] at hα_eq
  have h1 := chartInclSite_α S_pf T qT hqT W B (φ₁.hom.app B x)
  change (({ φ := φ₁, iso := iso₁ } : A ⟶ _).α B x).hom ≫
      (EtaleSiteHom.α (chartInclSite S_pf T qT hqT W) B (φ₁.hom.app B x)).hom =
      (({ φ := φ₁, iso := iso₂ } : A ⟶ _).α B x).hom ≫
      (EtaleSiteHom.α (chartInclSite S_pf T qT hqT W) B (φ₁.hom.app B x)).hom at hα_eq
  rw [h1] at hα_eq
  erw [Category.comp_id, Category.comp_id] at hα_eq
  exact heq_of_eq hα_eq

private theorem zariskiMap_comp_chartInclSite (S_pf : SchPseudofunctor.{u}) (T : Scheme.{u})
    (qT : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).StrongTrans S_pf)
    (hqT : IsRepresentableWith (HoldsViaSome @Etale) qT) {W₁ W₂ : T.Opens} (i : W₁ ⟶ W₂) :
    zariskiRestrictionMap S_pf T qT hqT i ≫ chartInclSite S_pf T qT hqT W₂ =
      chartInclSite S_pf T qT hqT W₁ := by
  have hφ : EtaleSiteHom.φ (zariskiRestrictionMap S_pf T qT hqT i ≫
      chartInclSite S_pf T qT hqT W₂) = EtaleSiteHom.φ (chartInclSite S_pf T qT hqT W₁) := by
    apply ObjectProperty.hom_ext
    change yoneda.map (T.restrictFunctor.map i).left ≫ yoneda.map (T.restrictFunctor.obj W₂).hom =
      yoneda.map (T.restrictFunctor.obj W₁).hom
    rw [← Functor.map_comp, Over.w]
  refine EtaleSiteHom.ext_α hφ fun B x => ?_
  rw [EtaleSiteHom.comp_α_hom]
  have h1 := chartInclSite_α S_pf T qT hqT W₂ B
    ((EtaleSiteHom.φ (zariskiRestrictionMap S_pf T qT hqT i)).hom.app B x)
  have h2 := chartInclSite_α S_pf T qT hqT W₁ B x
  rw [h1, h2]
  have h3 : (EtaleSiteHom.α (zariskiRestrictionMap S_pf T qT hqT i) B x).hom =
      (qT.app ⟨B⟩).toFunctor.map (eqToHom (congrArg (fun y => ULift.up.{u + 1} (Discrete.mk y))
        (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq T (T.restrictFunctor ⋙ Over.forget T)
          (fun W => W.ι) (fun j => Over.w (T.restrictFunctor.map j)) i B.unop x))) := by
    have ha := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom (zariskiRestrictionMap S_pf T qT hqT i).iso ⟨B⟩)
    exact ha
  change (EtaleSiteHom.α (zariskiRestrictionMap S_pf T qT hqT i) B x).hom ≫ 𝟙 _ ≍ 𝟙 _
  rw [Category.comp_id, h3]
  have hmap_id : ∀ {a b : _} (h : a = b),
      (qT.app ⟨B⟩).toFunctor.map (eqToHom h) ≍ 𝟙 ((qT.app ⟨B⟩).toFunctor.obj a) := by
    rintro a _ rfl; simp
  exact hmap_id _

private def chartSitePull {S_pf : SchPseudofunctor.{u}} {T₁ T₂ : Scheme.{u}}
    {q₁ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₁)).StrongTrans S_pf}
    {hq₁ : IsRepresentableWith (HoldsViaSome @Etale) q₁}
    {q₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).StrongTrans S_pf}
    {hq₂ : IsRepresentableWith (HoldsViaSome @Etale) q₂}
    (k : (⟨AlgSpace.ofScheme.obj T₁, q₁, hq₁⟩ : AlgebraicSpaceEtaleObject S_pf) ⟶
      ⟨AlgSpace.ofScheme.obj T₂, q₂, hq₂⟩)
    (f : T₁ ⟶ T₂) (hk_φ : EtaleSiteHom.φ k = AlgSpace.ofScheme.map f)
    (W : T₁.Opens) (V : T₂.Opens) (hWV : W ≤ f ⁻¹ᵁ V) :
    zariskiRestrictionObj S_pf T₁ q₁ hq₁ W ⟶ zariskiRestrictionObj S_pf T₂ q₂ hq₂ V :=
  let g := chartInclSite S_pf T₁ q₁ hq₁ W ≫ k
  have h_eq : ∀ (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ W.toScheme),
      (EtaleSiteHom.φ g).hom.app B x = (x ≫ f.resLE V W hWV) ≫ V.ι := fun B x => by
    have hφg : (EtaleSiteHom.φ g).hom = yoneda.map (W.ι ≫ f) := by
      change yoneda.map W.ι ≫ (EtaleSiteHom.φ k).hom = _
      rw [hk_φ]
      exact (Functor.map_comp yoneda W.ι f).symm
    rw [hφg]
    change x ≫ W.ι ≫ f = (x ≫ f.resLE V W hWV) ≫ V.ι
    rw [Category.assoc, f.resLE_comp_ι hWV]
  EtaleSiteHom.ofComponents
    (AlgSpace.ofScheme.map (f.resLE V W hWV))
    (fun B x =>
      g.α B x ≪≫ (q₂.app ⟨B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun h => ULift.up.{u + 1} (Discrete.mk h)) (h_eq B x))))
    (fun {B B'} u x => by
      have hgnat := g.α_naturality u x
      change (((zariskiRestrictionObj S_pf T₁ q₁ hq₁ W).v.naturality u.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk x))) ≫
          (S_pf.map u.toLoc).toFunctor.map ((g.α B x).hom ≫
            (q₂.app ⟨B⟩).toFunctor.map
              (eqToHom (congrArg (fun h => ULift.up.{u + 1} (Discrete.mk h)) (h_eq B x)))) = _
      rw [Functor.map_comp, ← Category.assoc, hgnat]
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((g.α B' (u.unop ≫ x)).hom ≫ ·) (Category.assoc _ _ _)).trans ?_
      refine Eq.trans ?_ (Category.assoc (g.α B' (u.unop ≫ x)).hom _ _).symm
      refine congrArg ((g.α B' (u.unop ≫ x)).hom ≫ ·) ?_
      have hnat_gen : ∀ {z₁ z₂ : B.unop ⟶ T₂} (hz : z₁ = z₂),
          ((q₂.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk z₁))) ≫
            (S_pf.map u.toLoc).toFunctor.map ((q₂.app ⟨B⟩).toFunctor.map
              (eqToHom (congrArg (fun h => ULift.up.{u + 1} (Discrete.mk h)) hz))) =
          (q₂.app ⟨B'⟩).toFunctor.map (eqToHom (congrArg
            (fun h => ULift.up.{u + 1} (Discrete.mk h))
            (congrArg (fun h => u.unop ≫ h) hz))) ≫
          (q₂.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk z₂)) := by
        rintro z _ rfl
        erw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.comp_id, Category.id_comp]
      let : Category (ULift.{u + 1} (Discrete ((yoneda.obj T₂).obj B'))) :=
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩).str
      have hnat_V : ((zariskiRestrictionObj S_pf T₂ q₂ hq₂ V).v.naturality u.toLoc).hom.toNatTrans.app
          (ULift.up.{u + 1} (Discrete.mk ((AlgSpace.ofScheme.map (f.resLE V W hWV)).hom.app B x))) =
          (q₂.app ⟨B'⟩).toFunctor.map
            (⟨by simp only [Category.assoc]⟩ :
              (ULift.up.{u + 1} (Discrete.mk ((u.unop ≫ (x ≫ f.resLE V W hWV)) ≫ V.ι)) :
                (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩) ⟶
              (ULift.up.{u + 1} (Discrete.mk (u.unop ≫ ((x ≫ f.resLE V W hWV) ≫ V.ι))) :
                (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩)) ≫
          (q₂.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up.{u + 1} (Discrete.mk ((x ≫ f.resLE V W hWV) ≫ V.ι))) := by
        erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        erw [Category.id_comp, Category.id_comp, Category.comp_id]
        rfl
      have hmid : (q₂.app ⟨B'⟩).toFunctor.map
          (⟨by exact NatTrans.naturality_apply (EtaleSiteHom.φ g).hom u x⟩ :
            (ULift.up.{u + 1} (Discrete.mk ((EtaleSiteHom.φ g).hom.app B' (u.unop ≫ x))) :
              (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩) ⟶
            (ULift.up.{u + 1} (Discrete.mk (u.unop ≫ (EtaleSiteHom.φ g).hom.app B x)) :
              (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩)) ≫
          (q₂.app ⟨B'⟩).toFunctor.map
            (eqToHom (congrArg (fun h => ULift.up.{u + 1} (Discrete.mk h))
              (congrArg (fun h => u.unop ≫ h) (h_eq B x)))) =
          (q₂.app ⟨B'⟩).toFunctor.map
            (eqToHom (congrArg (fun h => ULift.up.{u + 1} (Discrete.mk h))
              (h_eq B' (u.unop ≫ x)))) ≫
          (q₂.app ⟨B'⟩).toFunctor.map
            (⟨congrArg (· ≫ V.ι) (Category.assoc (u.unop : B'.unop ⟶ B.unop)
                (x : B.unop ⟶ W.toScheme) (f.resLE V W hWV))⟩ :
              (ULift.up.{u + 1} (Discrete.mk (((u.unop ≫ x) ≫ f.resLE V W hWV) ≫ V.ι)) :
                (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩) ⟶
              (ULift.up.{u + 1} (Discrete.mk ((u.unop ≫ (x ≫ f.resLE V W hWV)) ≫ V.ι)) :
                (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩)) ≫
          (q₂.app ⟨B'⟩).toFunctor.map
            (⟨by simp only [Category.assoc]⟩ :
              (ULift.up.{u + 1} (Discrete.mk ((u.unop ≫ (x ≫ f.resLE V W hWV)) ≫ V.ι)) :
                (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩) ⟶
              (ULift.up.{u + 1} (Discrete.mk (u.unop ≫ ((x ≫ f.resLE V W hWV) ≫ V.ι))) :
                (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩)) := by
        refine (Functor.map_comp (q₂.app ⟨B'⟩).toFunctor _ _).symm.trans ?_
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (Functor.map_comp (q₂.app ⟨B'⟩).toFunctor _ _))
        refine Eq.trans ?_ (Functor.map_comp (q₂.app ⟨B'⟩).toFunctor _ _)
        apply congrArg (q₂.app ⟨B'⟩).toFunctor.map
        have hsub : ∀ {a b : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).obj ⟨B'⟩}
            (m₁ m₂ : a ⟶ b), m₁ = m₂ := by
          intro a b ⟨_⟩ ⟨_⟩; rfl
        exact hsub _ _
      refine (congrArg (_ ≫ ·) (hnat_gen (h_eq B x))).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) hmid).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine congrArg (_ ≫ ·) ?_
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg (_ ≫ ·) hnat_V.symm)

private theorem chartSitePull_comp_incl {S_pf : SchPseudofunctor.{u}} {T₁ T₂ : Scheme.{u}}
    {q₁ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₁)).StrongTrans S_pf}
    {hq₁ : IsRepresentableWith (HoldsViaSome @Etale) q₁}
    {q₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).StrongTrans S_pf}
    {hq₂ : IsRepresentableWith (HoldsViaSome @Etale) q₂}
    (k : (⟨AlgSpace.ofScheme.obj T₁, q₁, hq₁⟩ : AlgebraicSpaceEtaleObject S_pf) ⟶
      ⟨AlgSpace.ofScheme.obj T₂, q₂, hq₂⟩)
    (f : T₁ ⟶ T₂) (hk_φ : EtaleSiteHom.φ k = AlgSpace.ofScheme.map f)
    (W : T₁.Opens) (V : T₂.Opens) (hWV : W ≤ f ⁻¹ᵁ V) :
    chartSitePull k f hk_φ W V hWV ≫ chartInclSite S_pf T₂ q₂ hq₂ V =
      chartInclSite S_pf T₁ q₁ hq₁ W ≫ k := by
  have hφ : EtaleSiteHom.φ (chartSitePull k f hk_φ W V hWV ≫ chartInclSite S_pf T₂ q₂ hq₂ V) =
      EtaleSiteHom.φ (chartInclSite S_pf T₁ q₁ hq₁ W ≫ k) := by
    apply ObjectProperty.hom_ext
    change yoneda.map (f.resLE V W hWV) ≫ yoneda.map V.ι = yoneda.map W.ι ≫ (EtaleSiteHom.φ k).hom
    rw [hk_φ]
    change yoneda.map (f.resLE V W hWV) ≫ yoneda.map V.ι = yoneda.map W.ι ≫ yoneda.map f
    rw [← Functor.map_comp, ← Functor.map_comp, f.resLE_comp_ι hWV]
  refine EtaleSiteHom.ext_α hφ fun B x => ?_
  rw [EtaleSiteHom.comp_α_hom]
  have h1 := chartInclSite_α S_pf T₂ q₂ hq₂ V B
    ((EtaleSiteHom.φ (chartSitePull k f hk_φ W V hWV)).hom.app B x)
  rw [h1]
  change (EtaleSiteHom.α (chartSitePull k f hk_φ W V hWV) B x).hom ≫ 𝟙 _ ≍ _
  rw [Category.comp_id]
  have h2 : (EtaleSiteHom.α (chartSitePull k f hk_φ W V hWV) B x).hom =
      ((chartInclSite S_pf T₁ q₁ hq₁ W ≫ k).α B x).hom ≫
        (q₂.app ⟨B⟩).toFunctor.map (eqToHom (congrArg (fun h => ULift.up.{u + 1} (Discrete.mk h))
          (by
            have hφg : (EtaleSiteHom.φ (chartInclSite S_pf T₁ q₁ hq₁ W ≫ k)).hom =
                yoneda.map (W.ι ≫ f) := by
              change yoneda.map W.ι ≫ (EtaleSiteHom.φ k).hom = _
              rw [hk_φ]
              exact (Functor.map_comp yoneda W.ι f).symm
            rw [hφg]
            change x ≫ W.ι ≫ f = (x ≫ f.resLE V W hWV) ≫ V.ι
            erw [Category.assoc, f.resLE_comp_ι hWV]; rfl))) :=
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom (chartSitePull k f hk_φ W V hWV).iso ⟨B⟩)
  rw [h2]
  have hcomp_eq : ∀ {a b : _} (h : a = b)
      (m : ((zariskiRestrictionObj S_pf T₁ q₁ hq₁ W).v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
        (q₂.app ⟨B⟩).toFunctor.obj a),
      m ≫ (q₂.app ⟨B⟩).toFunctor.map (eqToHom h) ≍ m := by
    rintro a _ rfl m; simp
  exact hcomp_eq _ _

private theorem chartSitePull_nat {S_pf : SchPseudofunctor.{u}} {T₁ T₂ : Scheme.{u}}
    {q₁ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₁)).StrongTrans S_pf}
    {hq₁ : IsRepresentableWith (HoldsViaSome @Etale) q₁}
    {q₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).StrongTrans S_pf}
    {hq₂ : IsRepresentableWith (HoldsViaSome @Etale) q₂}
    (k : (⟨AlgSpace.ofScheme.obj T₁, q₁, hq₁⟩ : AlgebraicSpaceEtaleObject S_pf) ⟶
      ⟨AlgSpace.ofScheme.obj T₂, q₂, hq₂⟩)
    (f : T₁ ⟶ T₂) (hk_φ : EtaleSiteHom.φ k = AlgSpace.ofScheme.map f)
    {W' W : T₁.Opens} {V' V : T₂.Opens} (hW'W : W' ≤ W) (hV'V : V' ≤ V)
    (hWV : W ≤ f ⁻¹ᵁ V) (hW'V' : W' ≤ f ⁻¹ᵁ V') :
    zariskiRestrictionMap S_pf T₁ q₁ hq₁ (homOfLE hW'W) ≫ chartSitePull k f hk_φ W V hWV =
      chartSitePull k f hk_φ W' V' hW'V' ≫ zariskiRestrictionMap S_pf T₂ q₂ hq₂ (homOfLE hV'V) := by
  have := chartInclSite_mono S_pf T₂ q₂ hq₂ V
  apply (cancel_mono (chartInclSite S_pf T₂ q₂ hq₂ V)).mp
  rw [Category.assoc, chartSitePull_comp_incl k f hk_φ, ← Category.assoc,
    zariskiMap_comp_chartInclSite, Category.assoc, zariskiMap_comp_chartInclSite,
    chartSitePull_comp_incl k f hk_φ]

private theorem chartRingHom_nat {S_pf : SchPseudofunctor.{u}}
    {T₁ T₂ : Scheme.{u}}
    {q₁ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₁)).StrongTrans S_pf}
    {hq₁ : IsRepresentableWith (HoldsViaSome @Etale) q₁}
    {q₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T₂)).StrongTrans S_pf}
    {hq₂ : IsRepresentableWith (HoldsViaSome @Etale) q₂}
    (k : (⟨AlgSpace.ofScheme.obj T₁, q₁, hq₁⟩ : AlgebraicSpaceEtaleObject S_pf) ⟶
      ⟨AlgSpace.ofScheme.obj T₂, q₂, hq₂⟩)
    (f : T₁ ⟶ T₂) (hk_φ : EtaleSiteHom.φ k = AlgSpace.ofScheme.map f)
    (W : T₁.Opens) (V : T₂.Opens) (hWV : W ≤ f ⁻¹ᵁ V) (t : Γ(T₂, V)) :
    (structureSheaf S_pf).obj.map (chartSitePull k f hk_φ W V hWV).op
        (chartRingHom S_pf T₂ q₂ hq₂ V t) =
      chartRingHom S_pf T₁ q₁ hq₁ W (f.appLE V W hWV t) := by
  let η := CategoryTheory.toSheafify (etaleTopology S_pf)
    (structurePresheaf S_pf ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
  have hnat := ConcreteCategory.congr_hom (η.naturality (chartSitePull k f hk_φ W V hWV).op)
    ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation V.toScheme).symm
      ((T₂.restrictFunctorΓ.symm.app (op V)).hom t))
  change (η.app (op (zariskiRestrictionObj S_pf T₂ q₂ hq₂ V)) ≫
        (sheafify (etaleTopology S_pf)
          (structurePresheaf S_pf ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (chartSitePull k f hk_φ W V hWV).op)
      ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation V.toScheme).symm
        ((T₂.restrictFunctorΓ.symm.app (op V)).hom t)) =
    η.app (op (zariskiRestrictionObj S_pf T₁ q₁ hq₁ W))
      ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation W.toScheme).symm
        ((T₁.restrictFunctorΓ.symm.app (op W)).hom (f.appLE V W hWV t)))
  rw [← hnat]
  change η.app (op (zariskiRestrictionObj S_pf T₁ q₁ hq₁ W))
      ((structurePresheaf S_pf).map (chartSitePull k f hk_φ W V hWV).op
        ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation V.toScheme).symm
          ((T₂.restrictFunctorΓ.symm.app (op V)).hom t))) =
    η.app (op (zariskiRestrictionObj S_pf T₁ q₁ hq₁ W))
      ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation W.toScheme).symm
        ((T₁.restrictFunctorΓ.symm.app (op W)).hom (f.appLE V W hWV t)))
  congr 1
  apply Subtype.ext
  funext j
  erw [globalFunctionsMap_apply_val]
  change Scheme.Γ.map ((f.resLE V W hWV).op ≫ j.val.op) ((T₂.restrictFunctorΓ.symm.app (op V)).hom t) =
    Scheme.Γ.map j.val.op ((T₁.restrictFunctorΓ.symm.app (op W)).hom (f.appLE V W hWV t))
  have hmc : Scheme.Γ.map ((f.resLE V W hWV).op ≫ j.val.op) =
      Scheme.Γ.map (f.resLE V W hWV).op ≫ Scheme.Γ.map j.val.op := Scheme.Γ.map_comp _ _
  rw [hmc]
  change Scheme.Γ.map j.2.op ((f.resLE V W hWV).appTop
    ((T₂.restrictFunctorΓ.symm.app (op V)).hom t)) = _
  congr 1
  have hres := f.resLE_app_top (U := V) (V := W) hWV
  have hres_t := ConcreteCategory.congr_hom hres ((T₂.restrictFunctorΓ.symm.app (op V)).hom t)
  change (f.resLE V W hWV).app ⊤ ((T₂.restrictFunctorΓ.symm.app (op V)).hom t) = _
  rw [hres_t]
  have hV_cancel : V.topIso.hom ((T₂.restrictFunctorΓ.symm.app (op V)).hom t) = t := by
    change (T₂.restrictFunctorΓ.inv.app (op V) ≫ T₂.restrictFunctorΓ.hom.app (op V)) t = t
    rw [Iso.inv_hom_id_app]; rfl
  change W.topIso.inv (f.appLE V W hWV (V.topIso.hom ((T₂.restrictFunctorΓ.symm.app (op V)).hom t))) = _
  rw [hV_cancel]
  rfl

private theorem flat_appTop_nzd {T₁ T₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral T₂] (h : T₁ ⟶ T₂) [AlgebraicGeometry.Flat h]
    (a₀ : Γ(T₂, ⊤)) (ha₀ : a₀ ≠ 0) (z : Γ(T₁, ⊤)) (hmul : h.appTop a₀ * z = 0) :
    z = 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext T₁.sheaf.property fun x _ => ?_
  have hg_zero : T₁.presheaf.germ ⊤ x trivial z = 0 := by
    have hga_ne : T₂.presheaf.germ ⊤ (h x) trivial a₀ ≠ 0 := by
      intro h0
      apply ha₀
      apply T₂.germToFunctionField_injective ⊤
      rw [← T₂.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := h x) trivial a₀,
        h0, map_zero, map_zero]
    have hmul_stalk : (h.stalkMap x).hom (T₂.presheaf.germ ⊤ (h x) trivial a₀) *
        T₁.presheaf.germ ⊤ x trivial z = 0 := by
      have hsg := ConcreteCategory.congr_hom
        (AlgebraicGeometry.PresheafedSpace.stalkMap_germ h.toLRSHom.toPshHom ⊤ x trivial) a₀
      change (h.stalkMap x).hom (T₂.presheaf.germ ⊤ (h x) trivial a₀) =
        T₁.presheaf.germ ⊤ x trivial (h.appTop a₀) at hsg
      rw [hsg, ← map_mul, hmul, map_zero]
    let : Algebra (T₂.presheaf.stalk (h x)) (T₁.presheaf.stalk x) := (h.stalkMap x).hom.toAlgebra
    have : Module.Flat (T₂.presheaf.stalk (h x)) (T₁.presheaf.stalk x) := Flat.stalkMap h x
    have hinj_base : Function.Injective
        (LinearMap.mulLeft (T₂.presheaf.stalk (h x)) (T₂.presheaf.germ ⊤ (h x) trivial a₀)) := by
      intro u₁ u₂ hu
      exact mul_left_cancel₀ hga_ne hu
    have hinj_flat := Module.Flat.lTensor_preserves_injective_linearMap (M := T₁.presheaf.stalk x)
      (LinearMap.mulLeft (T₂.presheaf.stalk (h x)) (T₂.presheaf.germ ⊤ (h x) trivial a₀)) hinj_base
    have h1 : (LinearMap.mulLeft (T₂.presheaf.stalk (h x))
        (T₂.presheaf.germ ⊤ (h x) trivial a₀)).lTensor (T₁.presheaf.stalk x)
        (T₁.presheaf.germ ⊤ x trivial z ⊗ₜ[T₂.presheaf.stalk (h x)] 1) =
        (LinearMap.mulLeft (T₂.presheaf.stalk (h x))
          (T₂.presheaf.germ ⊤ (h x) trivial a₀)).lTensor (T₁.presheaf.stalk x) 0 := by
      rw [map_zero, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mul_one]
      have hsm : (T₁.presheaf.germ ⊤ x trivial z) ⊗ₜ[T₂.presheaf.stalk (h x)]
          (T₂.presheaf.germ ⊤ (h x) trivial a₀) =
          ((T₂.presheaf.germ ⊤ (h x) trivial a₀) • (T₁.presheaf.germ ⊤ x trivial z))
            ⊗ₜ[T₂.presheaf.stalk (h x)] (1 : T₂.presheaf.stalk (h x)) := by
        rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      rw [hsm, Algebra.smul_def]
      change ((h.stalkMap x).hom (T₂.presheaf.germ ⊤ (h x) trivial a₀) *
          T₁.presheaf.germ ⊤ x trivial z) ⊗ₜ[T₂.presheaf.stalk (h x)] 1 = 0
      rw [hmul_stalk, TensorProduct.zero_tmul]
    have h2 := hinj_flat h1
    have h3 := congrArg (TensorProduct.rid (T₂.presheaf.stalk (h x)) (T₁.presheaf.stalk x)) h2
    simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using h3
  obtain ⟨U_x, hxU, i₁, i₂, hzU⟩ :=
    T₁.presheaf.germ_eq x (U := ⊤) (V := ⊤) trivial trivial z 0
      (by simpa only [map_zero] using hg_zero)
  have h12 : i₁ = i₂ := Subsingleton.elim _ _
  rw [← h12] at hzU
  exact ⟨U_x, i₁.le, hxU, hzU⟩

private theorem etale_site_mul_eq_zero
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (W'' : U.Opens) [AlgebraicGeometry.IsIntegral W''.toScheme]
    (ϖ'' : Γ(U, W'')) (hϖ''_ne : ϖ'' ≠ 0)
    (T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (q : T ⟶ zariskiRestrictionObj X.toSchPseudofunctor U p hp W'')
    (d_T : (structureSheaf X.toSchPseudofunctor).obj.obj (op T))
    (hcd_T : (structureSheaf X.toSchPseudofunctor).obj.map q.op
        (chartRingHom X.toSchPseudofunctor U p hp W'' ϖ'') * d_T = 0) :
    d_T = 0 := by
  let S_pf := X.toSchPseudofunctor
  let OS := structureSheaf S_pf
  let ir : structurePresheaf S_pf ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1} ≅ OS.obj :=
    CategoryTheory.isoSheafify (etaleTopology S_pf)
      (HodgeAtoms.Stack.structurePresheaf_isSheaf X)
  obtain ⟨U_T, a_T, ha_T⟩ := T.V.property.exists_etaleAtlas
  let πT : EtalePresentation T.V.obj := ⟨U_T, a_T, ha_T⟩
  let qT_sch : StackInGroupoids.Hom (schemeStack πT.U) X :=
    (HodgeAtoms.Stack.ofPresheafHom πT.a).vcomp T.v
  have hqT_sch : IsRepresentableWith (HoldsViaSome @Etale) qT_sch :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ T.v
      ((isEtaleSpaceHom_iff _).1 (HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πT.isEtaleAtlas)) T.isEtale
  let T_sch_et : AlgebraicSpaceEtaleObject S_pf :=
    ⟨AlgSpace.ofScheme.obj πT.U, qT_sch, hqT_sch⟩
  let πT_site : T_sch_et ⟶ T :=
    ⟨ObjectProperty.homMk πT.a,
      @Iso.refl ((ofAlgSpace T_sch_et.V).toSchPseudofunctor ⟶ S_pf)
        Pseudofunctor.StrongTrans.homCategory T_sch_et.v⟩
  have hπT_cov : Presieve.singleton πT_site ∈ etalePrecoverage S_pf T := by
    refine ⟨?_, ?_⟩
    · intro A g hg
      cases hg
      exact HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πT.isEtaleAtlas
    · intro x
      refine ⟨T_sch_et, πT_site, Presieve.singleton_self πT_site, ?_⟩
      obtain ⟨r₁, hr₁⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective πT.a πT.isEtaleAtlas x
      exact ⟨schemePoint πT.U r₁, hr₁⟩
  have hπT_inj : Function.Injective (OS.obj.map πT_site.op) := by
    have hOS_type : Presieve.IsSheaf (etaleTopology S_pf) (OS.obj ⋙ forget RingCat) :=
      (isSheaf_iff_isSheaf_of_type (etaleTopology S_pf) (OS.obj ⋙ forget RingCat)).mp
        ((Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology S_pf) OS.obj (forget RingCat)).mp
          OS.property)
    have hsh_sieve := hOS_type (Sieve.generate (Presieve.singleton πT_site))
      (Precoverage.generate_mem_toGrothendieck hπT_cov)
    have hsh_sing := (Presieve.isSheafFor_iff_generate (Presieve.singleton πT_site)).mpr hsh_sieve
    have huniq := (Presieve.isSheafFor_singleton.mp hsh_sing)
    intro x₁ x₂ hx
    have hcompat : ∀ (A : AlgebraicSpaceEtaleObject S_pf) (g₁ g₂ : A ⟶ T_sch_et),
        g₁ ≫ πT_site = g₂ ≫ πT_site →
        OS.obj.map g₁.op (OS.obj.map πT_site.op x₁) =
          OS.obj.map g₂.op (OS.obj.map πT_site.op x₁) := by
      intro A g₁ g₂ hg
      change (OS.obj.map πT_site.op ≫ OS.obj.map g₁.op) x₁ =
        (OS.obj.map πT_site.op ≫ OS.obj.map g₂.op) x₁
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hg]
    obtain ⟨y, _, hy_uniq⟩ := huniq (OS.obj.map πT_site.op x₁) (fun {A} g₁ g₂ hg => hcompat A g₁ g₂ hg)
    exact (hy_uniq x₁ rfl).trans (hy_uniq x₂ hx.symm).symm
  apply hπT_inj
  rw [map_zero]
  let h_T : πT.U ⟶ W''.toScheme :=
    yoneda.preimage (πT.a ≫ (EtaleSiteHom.φ q).hom)
  have hh_T_eq : yoneda.map h_T = πT.a ≫ (EtaleSiteHom.φ q).hom :=
    yoneda.map_preimage _
  have hh_T_etale : Etale h_T := by
    rw [HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff W''.toScheme πT.U h_T]
    have h1 : IsEtaleSpaceHom (ObjectProperty.homMk πT.a : AlgSpace.ofScheme.obj πT.U ⟶ T.V) :=
      HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πT.isEtaleAtlas
    have h2 : IsEtaleSpaceHom (EtaleSiteHom.φ q) :=
      HodgeAtoms.Stack.etaleSiteHom_isEtale X hX q
    have heq : AlgSpace.ofScheme.map h_T =
        (ObjectProperty.homMk πT.a : AlgSpace.ofScheme.obj πT.U ⟶ T.V) ≫
          EtaleSiteHom.φ q := by
      apply ObjectProperty.hom_ext
      exact hh_T_eq
    rw [heq]
    exact HodgeAtoms.Stack.isEtaleSpaceHom_comp _ _ h1 h2
  have : AlgebraicGeometry.Flat h_T := inferInstance
  let eT_sch : OS.obj.obj (op T_sch_et) ≃+* Γ(πT.U, ⊤) :=
    ((ir.app (op T_sch_et)).ringCatIsoToRingEquiv).symm.trans
      (HodgeAtoms.Stack.representedGlobalSectionsEvaluation πT.U)
  apply eT_sch.injective
  rw [map_zero]
  let ϖ''_top : Γ(W''.toScheme, ⊤) := (U.restrictFunctorΓ.symm.app (op W'')).hom ϖ''
  have hϖ''_top_ne : ϖ''_top ≠ 0 := by
    intro h0
    apply hϖ''_ne
    have h1 := congrArg (U.restrictFunctorΓ.hom.app (op W'')) h0
    change (U.restrictFunctorΓ.inv.app (op W'') ≫ U.restrictFunctorΓ.hom.app (op W'')) ϖ'' =
      U.restrictFunctorΓ.hom.app (op W'') 0 at h1
    rw [Iso.inv_hom_id_app, map_zero] at h1
    exact h1
  have hc_T_eq : eT_sch (OS.obj.map πT_site.op (OS.obj.map q.op
      (chartRingHom S_pf U p hp W'' ϖ''))) = h_T.appTop ϖ''_top := by
    change (HodgeAtoms.Stack.representedGlobalSectionsEvaluation πT.U)
      ((ir.inv.app (op T_sch_et)) ((OS.obj.map q.op ≫ OS.obj.map πT_site.op)
        ((ir.hom.app _) ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation W''.toScheme).symm
          ϖ''_top)))) = _
    rw [← Functor.map_comp, ← op_comp]
    have hnat := ConcreteCategory.congr_hom (ir.hom.naturality (πT_site ≫ q).op)
      ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation W''.toScheme).symm ϖ''_top)
    change (HodgeAtoms.Stack.representedGlobalSectionsEvaluation πT.U)
      ((ir.inv.app (op T_sch_et)) ((ir.hom.app _ ≫ OS.obj.map (πT_site ≫ q).op) _)) = _
    rw [← hnat]
    change (HodgeAtoms.Stack.representedGlobalSectionsEvaluation πT.U)
      ((ir.inv.app (op T_sch_et)) ((ir.hom.app (op T_sch_et))
        ((structurePresheaf S_pf).map (πT_site ≫ q).op
          ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation W''.toScheme).symm ϖ''_top)))) = _
    have hcancel : (ir.inv.app (op T_sch_et)) ((ir.hom.app (op T_sch_et))
        ((structurePresheaf S_pf).map (πT_site ≫ q).op
          ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation W''.toScheme).symm ϖ''_top))) =
        (structurePresheaf S_pf).map (πT_site ≫ q).op
          ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation W''.toScheme).symm ϖ''_top) :=
      congr($(ir.hom_inv_id).app (op T_sch_et) _)
    rw [hcancel]
    change (globalFunctionsMap (EtaleSiteHom.φ (πT_site ≫ q)).hom
      ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation W''.toScheme).symm ϖ''_top)).1
        (Functor.elementsMk (yoneda.obj πT.U) (op πT.U) (𝟙 πT.U)) = _
    erw [globalFunctionsMap_apply_val]
    change Scheme.Γ.map (((EtaleSiteHom.φ (πT_site ≫ q)).hom.app (op πT.U) (𝟙 πT.U))).op
      ϖ''_top = _
    have hφ_hT : (EtaleSiteHom.φ (πT_site ≫ q)).hom = yoneda.map h_T := hh_T_eq.symm
    rw [hφ_hT]
    change Scheme.Γ.map (𝟙 πT.U ≫ h_T).op ϖ''_top = h_T.appTop ϖ''_top
    rw [Category.id_comp]
    rfl
  apply flat_appTop_nzd h_T ϖ''_top hϖ''_top_ne
  rw [← hc_T_eq, ← map_mul, ← map_mul, hcd_T, map_zero, map_zero]

private theorem exists_uniformizer_dividing_nonunit_pullback
    {R' U : Scheme.{u}} [AlgebraicGeometry.IsIntegral R'] [IsLocallyNoetherian R']
    [AlgebraicGeometry.IsIntegral U] [IsLocallyNoetherian U]
    (hnorm_U : IsNormalScheme U)
    (f : R' ⟶ U) [Etale f] (r' : R') (u : U) (hfr' : f r' = u)
    (hco_u : Order.coheight u = 1)
    (V : U.Opens) (huV : u ∈ V)
    (w : Γ(R', f ⁻¹ᵁ V))
    (hnotunit : ¬ IsUnit (R'.presheaf.germ (f ⁻¹ᵁ V) r' (by simpa [hfr'] using huV) w)) :
    ∃ (U₀ : R'.Opens) (hU₀_W₀ : U₀ ≤ f ⁻¹ᵁ V)
      (W'' : U.Opens) (huW'' : u ∈ W'')
      (hU₀_W'' : U₀ ≤ f ⁻¹ᵁ W'')
      (ϖ'' : Γ(U, W'')) (h₀ : Γ(R', U₀)),
      r' ∈ U₀ ∧
      W'' ≤ V ∧
      (W'' : Set U) = f '' (U₀ : Set R') ∧
      AlgebraicGeometry.IsIntegral W''.toScheme ∧
      ¬ IsUnit (U.presheaf.germ W'' u huW'' ϖ'') ∧
      ϖ'' ≠ 0 ∧
      R'.presheaf.map (homOfLE hU₀_W₀).op w = f.appLE W'' U₀ hU₀_W'' ϖ'' * h₀ := by
  let W₀ : R'.Opens := f ⁻¹ᵁ V
  have hr'₀ : r' ∈ W₀ := by simpa [W₀, hfr'] using huV
  have hw_max : R'.presheaf.germ W₀ r' hr'₀ w ∈ IsLocalRing.maximalIdeal (R'.presheaf.stalk r') :=
    (IsLocalRing.mem_maximalIdeal (R'.presheaf.germ W₀ r' hr'₀ w)).mpr hnotunit
  have : IsIntegrallyClosed (U.presheaf.stalk u) := hnorm_U.isIntegrallyClosed_stalk u
  have hdim_u : ringKrullDim (U.presheaf.stalk u) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hco_u]; rfl
  have hnf_u : ¬ IsField (U.presheaf.stalk u) := by
    intro hf
    have : Ring.KrullDimLE 0 (U.presheaf.stalk u) := by let := hf.toField; infer_instance
    have h0 := Ring.krullDimLE_iff.mp this
    rw [hdim_u] at h0
    exact absurd h0 (by decide)
  have : Ring.KrullDimLE 1 (U.presheaf.stalk u) := Ring.krullDimLE_iff.mpr hdim_u.le
  have huniq_u : ∃! P : Ideal (U.presheaf.stalk u), P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨IsLocalRing.maximalIdeal _, ⟨?_, inferInstance⟩, fun P hP => ?_⟩
    · exact fun h => hnf_u (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    · exact IsLocalRing.eq_maximalIdeal
        (Ring.krullDimLE_one_iff_of_isPrime_bot.mp this P hP.1 hP.2)
  have hDVR_u : IsDiscreteValuationRing (U.presheaf.stalk u) :=
    ((IsDiscreteValuationRing.TFAE (U.presheaf.stalk u) hnf_u).out 4 1).mp
      (And.intro (hnorm_U.isIntegrallyClosed_stalk u) huniq_u)
  obtain ⟨ϖ_s, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible (U.presheaf.stalk u)
  have hϖ_max : IsLocalRing.maximalIdeal (U.presheaf.stalk u) = Ideal.span {ϖ_s} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ_s).mp hϖ_irr
  obtain ⟨V₀, huV₀, ϖ₀, hϖ₀⟩ := TopCat.Presheaf.exists_germ_eq U.presheaf ϖ_s
  let V' : U.Opens := V ⊓ V₀
  have huV' : u ∈ V' := ⟨huV, huV₀⟩
  let ϖ : Γ(U, V') := U.presheaf.map (homOfLE inf_le_right).op ϖ₀
  have hϖ_germ : U.presheaf.germ V' u huV' ϖ = ϖ_s := by
    change (U.presheaf.map (homOfLE inf_le_right).op ≫ U.presheaf.germ V' u huV') ϖ₀ = ϖ_s
    rw [U.presheaf.germ_res]
    exact hϖ₀
  have hmax_et : (IsLocalRing.maximalIdeal (U.presheaf.stalk (f r'))).map (f.stalkMap r').hom =
      IsLocalRing.maximalIdeal (R'.presheaf.stalk r') := AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale f r'
  have hspan_et : Ideal.span {(f.stalkMap r').hom (hfr'.symm ▸ ϖ_s)} =
      IsLocalRing.maximalIdeal (R'.presheaf.stalk r') := by
    rw [← hmax_et, ← Set.image_singleton, ← Ideal.map_span]
    congr 1
    subst hfr'
    exact hϖ_max.symm
  rw [← hspan_et, Ideal.mem_span_singleton] at hw_max
  obtain ⟨h_s, hh_s⟩ := hw_max
  obtain ⟨U₁, hr'U₁, h₁_sec, hh₁_germ⟩ := TopCat.Presheaf.exists_germ_eq R'.presheaf h_s
  let U₂ : R'.Opens := W₀ ⊓ (f ⁻¹ᵁ V') ⊓ U₁
  have hr'U₂ : r' ∈ U₂ := ⟨⟨hr'₀, by simpa [hfr'] using huV'⟩, hr'U₁⟩
  have hU₂_W₀ : U₂ ≤ W₀ := le_trans inf_le_left inf_le_left
  have hU₂_V' : U₂ ≤ f ⁻¹ᵁ V' := le_trans inf_le_left inf_le_right
  have hU₂_U₁ : U₂ ≤ U₁ := inf_le_right
  let lhs₂ : Γ(R', U₂) := R'.presheaf.map (homOfLE hU₂_W₀).op w
  let rhs₂ : Γ(R', U₂) := f.appLE V' U₂ hU₂_V' ϖ * R'.presheaf.map (homOfLE hU₂_U₁).op h₁_sec
  have hgerm_eq : R'.presheaf.germ U₂ r' hr'U₂ lhs₂ = R'.presheaf.germ U₂ r' hr'U₂ rhs₂ := by
    have hl : R'.presheaf.germ U₂ r' hr'U₂ lhs₂ = R'.presheaf.germ W₀ r' hr'₀ w := by
      change (R'.presheaf.map (homOfLE hU₂_W₀).op ≫ R'.presheaf.germ U₂ r' hr'U₂) w = _
      rw [R'.presheaf.germ_res]
    have hr1 : R'.presheaf.germ U₂ r' hr'U₂ (f.appLE V' U₂ hU₂_V' ϖ) =
        (f.stalkMap r').hom (hfr'.symm ▸ ϖ_s) := by
      have hcomp := ConcreteCategory.congr_hom
        (AlgebraicGeometry.PresheafedSpace.stalkMap_germ f.toLRSHom.toPshHom V' r' (hU₂_V' hr'U₂)) ϖ
      change (f.stalkMap r').hom (U.presheaf.germ V' (f r') (hU₂_V' hr'U₂) ϖ) =
          R'.presheaf.germ (f ⁻¹ᵁ V') r' (hU₂_V' hr'U₂) (f.app V' ϖ) at hcomp
      have hcomp2 : R'.presheaf.germ U₂ r' hr'U₂ (f.appLE V' U₂ hU₂_V' ϖ) =
          R'.presheaf.germ (f ⁻¹ᵁ V') r' (hU₂_V' hr'U₂) (f.app V' ϖ) := by
        change (R'.presheaf.map (homOfLE hU₂_V').op ≫ R'.presheaf.germ U₂ r' hr'U₂) (f.app V' ϖ) = _
        rw [R'.presheaf.germ_res]
      rw [hcomp2, ← hcomp]
      congr 1
      subst hfr'
      exact hϖ_germ
    have hr2 : R'.presheaf.germ U₂ r' hr'U₂ (R'.presheaf.map (homOfLE hU₂_U₁).op h₁_sec) = h_s := by
      change (R'.presheaf.map (homOfLE hU₂_U₁).op ≫ R'.presheaf.germ U₂ r' hr'U₂) h₁_sec = _
      rw [R'.presheaf.germ_res]
      exact hh₁_germ
    rw [hl, map_mul, hr1, hr2]
    exact hh_s
  obtain ⟨U₀_top, hr'U₀, iU₀, iU₀', hU₀_eq⟩ :=
    R'.presheaf.germ_eq r' (U := U₂) (V := U₂) hr'U₂ hr'U₂ lhs₂ rhs₂ hgerm_eq
  let U₀ : R'.Opens := U₀_top
  have hiU₀_eq : iU₀ = iU₀' := Subsingleton.elim _ _
  rw [← hiU₀_eq] at hU₀_eq
  have hU₀_U₂ : U₀ ≤ U₂ := iU₀.le
  have hU₀_W₀ : U₀ ≤ W₀ := le_trans hU₀_U₂ hU₂_W₀
  have hU₀_V' : U₀ ≤ f ⁻¹ᵁ V' := le_trans hU₀_U₂ hU₂_V'
  let h₀ : Γ(R', U₀) := R'.presheaf.map (homOfLE (le_trans hU₀_U₂ hU₂_U₁)).op h₁_sec
  have hw_div : R'.presheaf.map (homOfLE hU₀_W₀).op w = f.appLE V' U₀ hU₀_V' ϖ * h₀ := by
    have hl : R'.presheaf.map (homOfLE hU₀_U₂).op lhs₂ =
        R'.presheaf.map (homOfLE hU₀_W₀).op w := by
      change (R'.presheaf.map (homOfLE hU₂_W₀).op ≫ R'.presheaf.map (homOfLE hU₀_U₂).op) w = _
      rw [← Functor.map_comp]; rfl
    have hr : R'.presheaf.map (homOfLE hU₀_U₂).op rhs₂ = f.appLE V' U₀ hU₀_V' ϖ * h₀ := by
      dsimp only [rhs₂]
      rw [map_mul]
      congr 1
      · exact ConcreteCategory.congr_hom (f.appLE_map hU₂_V' (homOfLE hU₀_U₂).op) ϖ
      · change (R'.presheaf.map (homOfLE hU₂_U₁).op ≫ R'.presheaf.map (homOfLE hU₀_U₂).op) h₁_sec = _
        rw [← Functor.map_comp]; rfl
    rw [← hl, ← hr]
    exact hU₀_eq
  have : UniversallyOpen f := UniversallyOpen.of_flat f
  have hf_open : IsOpenMap f := f.isOpenMap
  let W'' : U.Opens := ⟨f '' (U₀ : Set R'), hf_open U₀ U₀.isOpen⟩
  have huW'' : u ∈ W'' := ⟨r', hr'U₀, hfr'⟩
  have hW''_V' : W'' ≤ V' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hU₀_V' hx
  have hW''_V : W'' ≤ V := le_trans hW''_V' inf_le_left
  have hU₀_W'' : U₀ ≤ f ⁻¹ᵁ W'' := fun x hx => ⟨x, hx, rfl⟩
  let ϖ'' : Γ(U, W'') := U.presheaf.map (homOfLE hW''_V').op ϖ
  have hw_div'' : R'.presheaf.map (homOfLE hU₀_W₀).op w = f.appLE W'' U₀ hU₀_W'' ϖ'' * h₀ := by
    rw [hw_div]
    congr 1
    exact (ConcreteCategory.congr_hom (f.map_appLE hU₀_W'' (homOfLE hW''_V').op) ϖ).symm
  have hϖ''_germ : U.presheaf.germ W'' u huW'' ϖ'' = ϖ_s := by
    rw [← hϖ_germ]
    change (U.presheaf.map (homOfLE hW''_V').op ≫ U.presheaf.germ W'' u huW'') ϖ = _
    rw [U.presheaf.germ_res]
  have hϖ''_ne : ϖ'' ≠ 0 := by
    intro h0
    have : ϖ_s = 0 := by rw [← hϖ''_germ, h0, map_zero]
    exact hϖ_irr.ne_zero this
  have hW''_int : AlgebraicGeometry.IsIntegral W''.toScheme := by
    have hne : Nonempty W''.toScheme := ⟨⟨u, huW''⟩⟩
    have hred : AlgebraicGeometry.IsReduced W''.toScheme := by
      have : ∀ x : W''.toScheme, _root_.IsReduced (W''.toScheme.presheaf.stalk x) := fun x => by
        have := (IsNormalScheme.opens W'').isDomain_stalk x; infer_instance
      exact isReduced_of_isReduced_stalk W''.toScheme
    have hirr : IrreducibleSpace W''.toScheme := by
      have hemb : Topology.IsOpenEmbedding (W''.ι : W''.toScheme → U) :=
        W''.isOpen.isOpenEmbedding_subtypeVal
      refine { toPreirreducibleSpace := ⟨fun A₁ A₂ hA₁ hA₂ hne₁ hne₂ => ?_⟩, toNonempty := hne }
      have h1 : IsOpen (W''.ι '' A₁) := hemb.isOpenMap A₁ hA₁
      have h2 : IsOpen (W''.ι '' A₂) := hemb.isOpenMap A₂ hA₂
      obtain ⟨x₁, -, hx₁⟩ := hne₁
      obtain ⟨x₂, -, hx₂⟩ := hne₂
      obtain ⟨y, -, ⟨a₁, ha₁, hy₁⟩, ⟨a₂, ha₂, hy₂⟩⟩ :=
        PreirreducibleSpace.isPreirreducible_univ (W''.ι '' A₁) (W''.ι '' A₂) h1 h2
          ⟨W''.ι x₁, trivial, ⟨x₁, hx₁, rfl⟩⟩ ⟨W''.ι x₂, trivial, ⟨x₂, hx₂, rfl⟩⟩
      have ha12 : a₁ = a₂ := hemb.injective (hy₁.trans hy₂.symm)
      exact ⟨a₁, trivial, ha₁, ha12 ▸ ha₂⟩
    exact isIntegral_of_irreducibleSpace_of_isReduced W''.toScheme
  exact ⟨U₀, hU₀_W₀, W'', huW'', hU₀_W'', ϖ'', h₀, hr'U₀, hW''_V, rfl,
    hW''_int, by rw [hϖ''_germ]; exact hϖ_irr.not_isUnit, hϖ''_ne, hw_div''⟩

private theorem chartSitePull_singleton_mem_etalePrecoverage
    {S_pf : SchPseudofunctor.{u}} {R' U : Scheme.{u}}
    {q_R' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).StrongTrans S_pf}
    {hq_R' : IsRepresentableWith (HoldsViaSome @Etale) q_R'}
    {p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans S_pf}
    {hp : IsRepresentableWith (HoldsViaSome @Etale) p}
    (f : R' ⟶ U) [Etale f]
    (k : (⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩ : AlgebraicSpaceEtaleObject S_pf) ⟶
      ⟨AlgSpace.ofScheme.obj U, p, hp⟩)
    (hk_φ : EtaleSiteHom.φ k = AlgSpace.ofScheme.map f)
    (U₀ : R'.Opens) (W'' : U.Opens) (hU₀_W'' : U₀ ≤ f ⁻¹ᵁ W'')
    (hW''_img : (W'' : Set U) = f '' (U₀ : Set R')) :
    Presieve.singleton (chartSitePull k f hk_φ U₀ W'' hU₀_W'') ∈ etalePrecoverage S_pf
      (zariskiRestrictionObj S_pf U p hp W'') := by
  let α'' := chartSitePull k f hk_φ U₀ W'' hU₀_W''
  let f'' : U₀.toScheme ⟶ W''.toScheme := f.resLE W'' U₀ hU₀_W''
  have hf''_etale : Etale f'' := inferInstance
  have hf''_surj : Surjective f'' := ⟨fun y => by
    have hy : y.1 ∈ f '' (U₀ : Set R') := hW''_img ▸ y.2
    obtain ⟨x, hx, hfx⟩ := hy
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    rw [Scheme.Hom.coe_resLE_apply]
    exact hfx⟩
  refine ⟨?_, ?_⟩
  · intro A g hg
    cases hg
    change IsEtaleSpaceHom (AlgSpace.ofScheme.map f'')
    exact (HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff W''.toScheme U₀.toScheme f'').mp
      hf''_etale
  · intro x
    refine ⟨zariskiRestrictionObj S_pf R' q_R' hq_R' U₀, α'', Presieve.singleton_self α'', ?_⟩
    refine Points.ind (fun b => ?_) x
    obtain ⟨K, hK, ⟨eS⟩⟩ := b.isSpecOfField
    let : Field K := hK.toField
    let eS' : b.S ≅ Spec (CommRingCat.of K) := eS
    let fW : Spec (CommRingCat.of K) ⟶ W''.toScheme := eS'.inv ≫ b.x
    let w_pt : W''.toScheme := fW (IsLocalRing.closedPoint K)
    have hxb : Points.mk b = schemePoint W''.toScheme w_pt := by
      have hres := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K W''.toScheme fW
      refine Points.sound ⟨Spec (CommRingCat.of K), ⟨K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
        eS'.inv, Spec.map (W''.toScheme.descResidueField (W''.toScheme.stalkClosedPointTo fW)), ?_⟩
      exact hres.symm
    obtain ⟨u_pt, hu_pt⟩ := hf''_surj.surj w_pt
    refine ⟨schemePoint U₀.toScheme u_pt, ?_⟩
    rw [hxb, ← hu_pt]
    change Points.map (yoneda.map f'') (schemePoint U₀.toScheme u_pt) =
      schemePoint W''.toScheme (f'' u_pt)
    simp only [schemePoint, Points.map_mk]
    refine Points.sound ⟨Spec (U₀.toScheme.residueField u_pt),
      ⟨U₀.toScheme.residueField u_pt, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f''.residueFieldMap u_pt), ?_⟩
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f'' u_pt).symm

private theorem etale_site_sheaf_descent_of_mul_eq
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    {R'_et Z_U₀ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (i_R' : Z_U₀ ⟶ R'_et)
    (eM : _root_.SheafOfModules.unit ((structureSheaf X.toSchPseudofunctor).over R'_et) ≅
      M.over R'_et)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (W'' : U.Opens) [AlgebraicGeometry.IsIntegral W''.toScheme]
    (ϖ'' : Γ(U, W'')) (hϖ''_ne : ϖ'' ≠ 0)
    (α'' : Z_U₀ ⟶ zariskiRestrictionObj X.toSchPseudofunctor U p hp W'')
    (hcov_α'' : Presieve.singleton α'' ∈ etalePrecoverage X.toSchPseudofunctor
      (zariskiRestrictionObj X.toSchPseudofunctor U p hp W''))
    (s₀ : M.val.obj (op Z_U₀))
    (τ'' : M.val.obj (op (zariskiRestrictionObj X.toSchPseudofunctor U p hp W'')))
    (hϖ_s₀ : ((structureSheaf X.toSchPseudofunctor).obj.map α''.op
        (chartRingHom X.toSchPseudofunctor U p hp W'' ϖ'')) • s₀ = M.val.map α''.op τ'') :
    ∃ τ' : M.val.obj (op (zariskiRestrictionObj X.toSchPseudofunctor U p hp W'')),
      (chartRingHom X.toSchPseudofunctor U p hp W'' ϖ'') • τ' = τ'' := by
  let S_pf := X.toSchPseudofunctor
  let OS := structureSheaf S_pf
  have hs₀_compat : ∀ (T : AlgebraicSpaceEtaleObject S_pf)
      (p₁ p₂ : T ⟶ Z_U₀),
      p₁ ≫ α'' = p₂ ≫ α'' → M.val.map p₁.op s₀ = M.val.map p₂.op s₀ := by
    intro T p₁ p₂ hp₁₂
    let c_T : OS.obj.obj (op T) := OS.obj.map (p₁ ≫ α'').op (chartRingHom S_pf U p hp W'' ϖ'')
    let s₁_T : M.val.obj (op T) := M.val.map p₁.op s₀
    let s₂_T : M.val.obj (op T) := M.val.map p₂.op s₀
    let m_diff : M.val.obj (op T) := s₁_T - s₂_T
    have hc_diff : c_T • m_diff = 0 := by
      dsimp only [m_diff, c_T]
      rw [smul_sub]
      let t_T : M.val.obj (op T) := M.val.map (p₁ ≫ α'').op τ''
      have h1 : OS.obj.map (p₁ ≫ α'').op (chartRingHom S_pf U p hp W'' ϖ'') • s₁_T = t_T := by
        rw [op_comp, Functor.map_comp]
        have hms1 := M.val.map_smul p₁.op
          (OS.obj.map α''.op (chartRingHom S_pf U p hp W'' ϖ'')) s₀
        change OS.obj.map p₁.op (OS.obj.map α''.op (chartRingHom S_pf U p hp W'' ϖ'')) • s₁_T = t_T
        refine hms1.symm.trans ?_
        rw [hϖ_s₀]
        exact (M.val.map_comp_apply α''.op p₁.op τ'').symm
      have h2 : OS.obj.map (p₁ ≫ α'').op (chartRingHom S_pf U p hp W'' ϖ'') • s₂_T = t_T := by
        have hms2 := M.val.map_smul p₂.op
          (OS.obj.map α''.op (chartRingHom S_pf U p hp W'' ϖ'')) s₀
        have h2a : OS.obj.map (p₁ ≫ α'').op (chartRingHom S_pf U p hp W'' ϖ'') =
            OS.obj.map p₂.op (OS.obj.map α''.op (chartRingHom S_pf U p hp W'' ϖ'')) := by
          rw [hp₁₂, op_comp, Functor.map_comp]; rfl
        rw [h2a]
        refine hms2.symm.trans ?_
        rw [hϖ_s₀]
        have h2b : M.val.map p₂.op (M.val.map α''.op τ'') = M.val.map (p₂ ≫ α'').op τ'' :=
          (M.val.map_comp_apply α''.op p₂.op τ'').symm
        exact h2b.trans (by rw [← hp₁₂])
      rw [h1, h2, sub_self]
    let t_over : Over R'_et := Over.mk (p₁ ≫ i_R')
    let d_T : OS.obj.obj (op T) := eM.inv.val.app (op t_over) m_diff
    have hcd_T : c_T * d_T = 0 := by
      have hsm := (eM.inv.val.app (op t_over)).hom.map_smul
        (c_T : (OS.over R'_et).obj.obj (op t_over)) m_diff
      have hmz := (eM.inv.val.app (op t_over)).hom.map_zero
      change (eM.inv.val.app (op t_over)).hom (c_T • m_diff) = c_T * d_T at hsm
      change (eM.inv.val.app (op t_over)).hom (0 : M.val.obj (op T)) = 0 at hmz
      rw [hc_diff, hmz] at hsm
      exact hsm.symm
    have hd_T : d_T = 0 :=
      etale_site_mul_eq_zero X hX U p hp W'' ϖ'' hϖ''_ne T (p₁ ≫ α'') d_T hcd_T
    have hm_zero : m_diff = 0 := by
      have h0 := congrArg (eM.hom.val.app (op t_over)).hom hd_T
      have hmz := (eM.hom.val.app (op t_over)).hom.map_zero
      change (eM.hom.val.app (op t_over)).hom (0 : OS.obj.obj (op T)) = (0 : M.val.obj (op T)) at hmz
      rw [hmz] at h0
      have hinv : (eM.hom.val.app (op t_over)).hom d_T = m_diff :=
        congr($(eM.inv_hom_id).val.app (op t_over) m_diff)
      exact hinv.symm.trans h0
    exact sub_eq_zero.mp hm_zero
  have hM_type : Presieve.IsSheaf (etaleTopology S_pf) (M.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type (etaleTopology S_pf) (M.val.presheaf ⋙ forget AddCommGrpCat)).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology S_pf) M.val.presheaf
        (forget AddCommGrpCat)).mp M.isSheaf)
  have hM_sieve := hM_type (Sieve.generate (Presieve.singleton α''))
    (Precoverage.generate_mem_toGrothendieck hcov_α'')
  have hM_sing := (Presieve.isSheafFor_iff_generate (Presieve.singleton α'')).mpr hM_sieve
  obtain ⟨τ'_raw, hτ'_map, _⟩ := (Presieve.isSheafFor_singleton.mp hM_sing) s₀
    (fun {T} p₁ p₂ hp => hs₀_compat T p₁ p₂ hp)
  let τ' : M.val.obj (op (zariskiRestrictionObj S_pf U p hp W'')) := τ'_raw
  have hτ'_map' : M.val.map α''.op τ' = s₀ := hτ'_map
  refine ⟨τ', ?_⟩
  have hcomp_τ'' : ∀ {T : AlgebraicSpaceEtaleObject S_pf}
      (p₁ p₂ : T ⟶ Z_U₀),
      p₁ ≫ α'' = p₂ ≫ α'' →
      (M.val.presheaf ⋙ forget AddCommGrpCat).map p₁.op (M.val.map α''.op τ'') =
        (M.val.presheaf ⋙ forget AddCommGrpCat).map p₂.op (M.val.map α''.op τ'') := by
    intro T p₁ p₂ hp₁₂
    change (M.val.map p₁.op (M.val.map α''.op τ'') : M.val.obj (op T)) =
      M.val.map p₂.op (M.val.map α''.op τ'')
    have hmap_eq : ∀ {f₁ f₂ : T ⟶ zariskiRestrictionObj S_pf U p hp W''}, f₁ = f₂ →
        (M.val.map f₁.op τ'' : M.val.obj (op T)) = M.val.map f₂.op τ'' := by
      rintro f _ rfl; rfl
    exact (M.val.map_comp_apply α''.op p₁.op τ'').symm.trans
      ((hmap_eq hp₁₂).trans (M.val.map_comp_apply α''.op p₂.op τ''))
  obtain ⟨_, _, hy_uniq⟩ := (Presieve.isSheafFor_singleton.mp hM_sing)
    (M.val.map α''.op τ'') hcomp_τ''
  have h1 : (M.val.presheaf ⋙ forget AddCommGrpCat).map α''.op
      ((chartRingHom S_pf U p hp W'' ϖ'') • τ') = M.val.map α''.op τ'' := by
    change M.val.map α''.op ((chartRingHom S_pf U p hp W'' ϖ'') • τ') = M.val.map α''.op τ''
    exact (M.val.map_smul α''.op (chartRingHom S_pf U p hp W'' ϖ'') τ').trans
      ((congrArg ((OS.obj.map α''.op (chartRingHom S_pf U p hp W'' ϖ'')) • ·) hτ'_map').trans hϖ_s₀)
  exact (hy_uniq ((chartRingHom S_pf U p hp W'' ϖ'') • τ') h1).trans (hy_uniq τ'' rfl).symm

private theorem etale_site_descent_divides
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (R' U : Scheme.{u})
    (q_R' : StackInGroupoids.Hom (schemeStack R') X)
    (hq_R' : IsRepresentableWith (HoldsViaSome @Etale) q_R')
    (eM : _root_.SheafOfModules.unit ((structureSheaf X.toSchPseudofunctor).over
        (⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)) ≅
      M.over ⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩)
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (f : R' ⟶ U) [Etale f]
    (k : (⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ⟶
      ⟨AlgSpace.ofScheme.obj U, p, hp⟩)
    (hk_φ : EtaleSiteHom.φ k = AlgSpace.ofScheme.map f)
    (V W'' : U.Opens) (hW''_V : W'' ≤ V) [AlgebraicGeometry.IsIntegral W''.toScheme]
    (U₀ : R'.Opens) (hU₀_W₀ : U₀ ≤ f ⁻¹ᵁ V) (hU₀_W'' : U₀ ≤ f ⁻¹ᵁ W'')
    (hW''_img : (W'' : Set U) = f '' (U₀ : Set R'))
    (w : Γ(R', f ⁻¹ᵁ V)) (ϖ'' : Γ(U, W'')) (hϖ''_ne : ϖ'' ≠ 0) (h₀ : Γ(R', U₀))
    (hw_div'' : R'.presheaf.map (homOfLE hU₀_W₀).op w = f.appLE W'' U₀ hU₀_W'' ϖ'' * h₀)
    (τ : M.val.obj (op (zariskiRestrictionObj X.toSchPseudofunctor U p hp V)))
    (hw_eq : M.val.map (chartSitePull k f hk_φ (f ⁻¹ᵁ V) V le_rfl).op τ =
      (chartRingHom X.toSchPseudofunctor R' q_R' hq_R' (f ⁻¹ᵁ V) w) •
        (show M.val.obj (op (zariskiRestrictionObj X.toSchPseudofunctor R' q_R' hq_R' (f ⁻¹ᵁ V))) from
          eM.hom.val.app (op (Over.mk (chartInclSite X.toSchPseudofunctor R' q_R' hq_R' (f ⁻¹ᵁ V))))
            (1 : (structureSheaf X.toSchPseudofunctor).obj.obj _))) :
    ∃ τ' : M.val.obj (op (zariskiRestrictionObj X.toSchPseudofunctor U p hp W'')),
      (chartRingHom X.toSchPseudofunctor U p hp W'' ϖ'') • τ' =
        M.val.map (zariskiRestrictionMap X.toSchPseudofunctor U p hp (homOfLE hW''_V)).op τ := by
  let S_pf := X.toSchPseudofunctor
  let OS := structureSheaf S_pf
  let R'_et : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩
  let W₀ : R'.Opens := f ⁻¹ᵁ V
  let α₀ := chartSitePull k f hk_φ W₀ V le_rfl
  let α'' := chartSitePull k f hk_φ U₀ W'' hU₀_W''
  let b₀ : M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' W₀)) :=
    eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W₀))) (1 : OS.obj.obj _)
  let b_U₀ : M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' U₀)) :=
    eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' U₀))) (1 : OS.obj.obj _)
  let s₀ : M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' U₀)) :=
    (chartRingHom S_pf R' q_R' hq_R' U₀ h₀) • b_U₀
  let τ'' : M.val.obj (op (zariskiRestrictionObj S_pf U p hp W'')) :=
    M.val.map (zariskiRestrictionMap S_pf U p hp (homOfLE hW''_V)).op τ
  have hb_res : M.val.map (zariskiRestrictionMap S_pf R' q_R' hq_R' (homOfLE hU₀_W₀)).op b₀ = b_U₀ :=
    unitIso_map_one (zariskiRestrictionMap S_pf R' q_R' hq_R' (homOfLE hU₀_W₀))
      (zariskiMap_comp_chartInclSite S_pf R' q_R' hq_R' (homOfLE hU₀_W₀)) eM
  have hϖ_s₀ : (OS.obj.map α''.op (chartRingHom S_pf U p hp W'' ϖ'')) • s₀ = M.val.map α''.op τ'' := by
    rw [chartRingHom_nat k f hk_φ U₀ W'' hU₀_W'' ϖ'']
    dsimp only [s₀]
    rw [smul_smul, ← map_mul, ← hw_div'']
    rw [← chartRingHom_res S_pf R' q_R' hq_R' (homOfLE hU₀_W₀) w, ← hb_res]
    have hms := M.val.map_smul (zariskiRestrictionMap S_pf R' q_R' hq_R' (homOfLE hU₀_W₀)).op
      (chartRingHom S_pf R' q_R' hq_R' W₀ w) b₀
    refine hms.symm.trans ?_
    rw [← hw_eq]
    exact module_map_comp_eq (chartSitePull_nat k f hk_φ hU₀_W₀ hW''_V le_rfl hU₀_W'') τ
  exact etale_site_sheaf_descent_of_mul_eq X hX M
    (chartInclSite S_pf R' q_R' hq_R' U₀) eM U p hp W'' ϖ'' hϖ''_ne α''
    (chartSitePull_singleton_mem_etalePrecoverage f k hk_φ U₀ W'' hU₀_W'' hW''_img)
    s₀ τ'' hϖ_s₀

private theorem chart_local_basis_pullback_isUnit
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (R' : Scheme.{u}) [AlgebraicGeometry.IsIntegral R'] [IsLocallyNoetherian R']
    (q_R' : StackInGroupoids.Hom (schemeStack R') X)
    (hq_R' : IsRepresentableWith (HoldsViaSome @Etale) q_R')
    (r' : R')
    (eM : _root_.SheafOfModules.unit ((structureSheaf X.toSchPseudofunctor).over
        (⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)) ≅
      M.over ⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩)
    (U : Scheme.{u}) [AlgebraicGeometry.IsIntegral U] [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hnorm_U : IsNormalScheme U)
    (Mchart : U.Modules)
    (hMchart : uliftModulePresheaf.{u + 1} _ Mchart.val ≅
      ((zariskiRestriction X.toSchPseudofunctor U p hp).obj M).val)
    (u : U) (hco_u : Order.coheight u = 1)
    (V : U.Opens) (huV : u ∈ V)
    (t : _root_.SheafOfModules.free (R := U.ringCatSheaf.over V) PUnit ≅ Mchart.over V)
    (f : R' ⟶ U) [Etale f] (hfr' : f r' = u)
    (k : (⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ⟶
      ⟨AlgSpace.ofScheme.obj U, p, hp⟩)
    (hk_φ : EtaleSiteHom.φ k = AlgSpace.ofScheme.map f) :
    ∃ w : Γ(R', f ⁻¹ᵁ V),
      IsUnit (R'.presheaf.germ (f ⁻¹ᵁ V) r' (by simpa [hfr'] using huV) w) ∧
      M.val.map (chartSitePull k f hk_φ (f ⁻¹ᵁ V) V le_rfl).op
        (hMchart.hom.app (op V) (ULift.up (Scheme.Modules.trivializationGenerator Mchart t))) =
        (chartRingHom X.toSchPseudofunctor R' q_R' hq_R' (f ⁻¹ᵁ V) w) •
          (show M.val.obj (op (zariskiRestrictionObj X.toSchPseudofunctor R' q_R' hq_R' (f ⁻¹ᵁ V))) from
            eM.hom.val.app (op (Over.mk (chartInclSite X.toSchPseudofunctor R' q_R' hq_R' (f ⁻¹ᵁ V))))
              (1 : (structureSheaf X.toSchPseudofunctor).obj.obj _)) := by
  let S_pf := X.toSchPseudofunctor
  let OS := structureSheaf S_pf
  let R'_et : AlgebraicSpaceEtaleObject S_pf := ⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩
  let W₀ : R'.Opens := f ⁻¹ᵁ V
  let τ : M.val.obj (op (zariskiRestrictionObj S_pf U p hp V)) :=
    hMchart.hom.app (op V) (ULift.up (Scheme.Modules.trivializationGenerator Mchart t))
  let b₀ : M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' W₀)) :=
    eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W₀))) (1 : OS.obj.obj _)
  let α₀ := chartSitePull k f hk_φ W₀ V le_rfl
  let w_OS : OS.obj.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' W₀)) :=
    eM.inv.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W₀))) (M.val.map α₀.op τ)
  obtain ⟨w, hw_OS⟩ := (chartRingHom_bijective X hX R' q_R' hq_R' W₀).2 w_OS
  have hw_eq : M.val.map α₀.op τ = (chartRingHom S_pf R' q_R' hq_R' W₀ w) • b₀ := by
    rw [hw_OS]
    have h2 : (eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W₀))) w_OS :
        M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' W₀))) = M.val.map α₀.op τ :=
      congr($(eM.inv_hom_id).val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W₀)))
        (M.val.map α₀.op τ))
    have h3 := (eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W₀)))).hom.map_smul
      (w_OS : (OS.over R'_et).obj.obj (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W₀))))
      (1 : (OS.over R'_et).obj.obj (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W₀))))
    change (eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W₀)))
        (w_OS * (1 : OS.obj.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' W₀)))) :
        M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' W₀))) = w_OS • b₀ at h3
    rw [mul_one] at h3
    exact h2.symm.trans h3
  refine ⟨w, ?_, hw_eq⟩
  by_contra hnotunit
  obtain ⟨U₀, hU₀_W₀, W'', huW'', hU₀_W'', ϖ'', h₀, _, hW''_V, hW''_img,
      hW''_int, hϖ''_notunit, hϖ''_ne, hw_div''⟩ :=
    exists_uniformizer_dividing_nonunit_pullback hnorm_U f r' u hfr' hco_u V huV w hnotunit
  obtain ⟨τ', hϖτ'⟩ := etale_site_descent_divides X hX M R' U q_R' hq_R' eM p hp f k hk_φ
    V W'' hW''_V U₀ hU₀_W₀ hU₀_W'' hW''_img w ϖ'' hϖ''_ne h₀ hw_div'' τ hw_eq
  let m' : Mchart.val.obj (op W'') := (hMchart.inv.app (op W'') τ').down
  have hm'_eq : ϖ'' • m' = Mchart.presheaf.map (homOfLE hW''_V).op
      (Scheme.Modules.trivializationGenerator Mchart t) := by
    apply zariskiRestriction_hom_injective hMchart (op W'')
    have hsmul : (hMchart.hom.app (op W'') (ULift.up (ϖ'' • m')) :
          M.val.obj (op (zariskiRestrictionObj S_pf U p hp W''))) =
        (chartRingHom S_pf U p hp W'' ϖ'') • τ' :=
      (zariskiRestriction_hom_map_smul hMchart W'' ϖ'' m').trans
        (congrArg ((chartRingHom S_pf U p hp W'' ϖ'') • ·)
          (zariskiRestriction_hom_inv_apply hMchart W'' τ'))
    have hnat := zariskiRestriction_hom_naturality hMchart (homOfLE hW''_V)
      (Scheme.Modules.trivializationGenerator Mchart t)
    exact hsmul.trans (hϖτ'.trans hnat.symm)
  obtain ⟨k_sec, hk_sec, -⟩ :=
    Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator Mchart t (homOfLE hW''_V) m'
  have h1_eq : (ϖ'' * k_sec) • Mchart.presheaf.map (homOfLE hW''_V).op
      (Scheme.Modules.trivializationGenerator Mchart t) =
      Mchart.presheaf.map (homOfLE hW''_V).op
        (Scheme.Modules.trivializationGenerator Mchart t) := by
    rw [mul_smul, ← hk_sec]
    exact hm'_eq
  have hϖk : ϖ'' * k_sec = 1 :=
    (Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator Mchart t (homOfLE hW''_V)
      (Mchart.presheaf.map (homOfLE hW''_V).op
        (Scheme.Modules.trivializationGenerator Mchart t))).unique h1_eq.symm (one_smul _ _).symm
  have hgerm_1 : U.presheaf.germ W'' u huW'' ϖ'' * U.presheaf.germ W'' u huW'' k_sec = 1 := by
    rw [← map_mul, hϖk, map_one]
  exact hϖ''_notunit ⟨⟨U.presheaf.germ W'' u huW'' ϖ'', U.presheaf.germ W'' u huW'' k_sec,
    hgerm_1, (mul_comm (U.presheaf.germ W'' u huW'' k_sec) (U.presheaf.germ W'' u huW'' ϖ'')).trans hgerm_1⟩, rfl⟩

private theorem rationalSectionGermRelation_of_eqvGen (X : StackInGroupoids.{u})
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    {r₁ r₂ : rationalSectionRepresentative X F}
    (h : Relation.EqvGen (rationalSectionGermRelation X F) r₁ r₂) :
    rationalSectionGermRelation X F r₁ r₂ := by
  induction h with
  | rel _ _ hrel => exact hrel
  | refl r =>
    refine ⟨r.1, Set.subset_inter subset_rfl subset_rfl, fun V => rfl⟩
  | symm x y _ ih =>
    obtain ⟨B, hBA, heq⟩ := ih
    refine ⟨B, hBA.trans (Set.inter_comm _ _).subset, fun V => (heq V).symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    let : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
      dmFiniteTypeProperStacks.pointsTopology X
    obtain ⟨B₁, hB₁, heq₁⟩ := ih₁
    obtain ⟨B₂, hB₂, heq₂⟩ := ih₂
    let B : {s : Set (dmFiniteTypeProperStacks.points X) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s} :=
      ⟨B₁.1 ∩ B₂.1, B₁.2.1.inter B₂.2.1, B₁.2.2.inter_of_isOpen_left B₂.2.2 B₁.2.1⟩
    refine ⟨B, fun p hp => ⟨(hB₁ hp.1).1, (hB₂ hp.2).2⟩, fun V => ?_⟩
    let V₁ : (denseOpenEtaleSubcategory X B₁)ᵒᵖ :=
      op ⟨V.unop.1, fun T g t => (V.unop.2 T g t).1⟩
    let V₂ : (denseOpenEtaleSubcategory X B₂)ᵒᵖ :=
      op ⟨V.unop.1, fun T g t => (V.unop.2 T g t).2⟩
    exact (heq₁ V₁).trans (heq₂ V₂)

private theorem ord_germToFunctionField_eq_zero_of_isUnit_germ
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U)
    (w : Γ(X, U)) (hw : IsUnit (X.presheaf.germ U x hx w)) :
    X.ord (X.germToFunctionField U w) x = 0 := by
  obtain ⟨u, hu⟩ := hw
  obtain ⟨V₀, hxV₀, inv₀, hinv₀⟩ :=
    TopCat.Presheaf.exists_germ_eq X.presheaf ((u⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x)
  let V₁ : X.Opens := U ⊓ V₀
  have hxV₁ : x ∈ V₁ := ⟨hx, hxV₀⟩
  let w₁ : Γ(X, V₁) := X.presheaf.map (homOfLE inf_le_left).op w
  let inv₁ : Γ(X, V₁) := X.presheaf.map (homOfLE inf_le_right).op inv₀
  have hgerm_mul : X.presheaf.germ V₁ x hxV₁ (w₁ * inv₁) = X.presheaf.germ V₁ x hxV₁ 1 := by
    rw [map_mul, map_one]
    have h1 : X.presheaf.germ V₁ x hxV₁ w₁ = (u : X.presheaf.stalk x) := by
      change (X.presheaf.map (homOfLE inf_le_left).op ≫ X.presheaf.germ V₁ x hxV₁) w = _
      rw [X.presheaf.germ_res, hu]
    have h2 : X.presheaf.germ V₁ x hxV₁ inv₁ = ((u⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x) := by
      change (X.presheaf.map (homOfLE inf_le_right).op ≫ X.presheaf.germ V₁ x hxV₁) inv₀ = _
      rw [X.presheaf.germ_res, hinv₀]
    rw [h1, h2, Units.mul_inv]
  obtain ⟨W_top, hxW, i₁, i₂, hW_eq⟩ :=
    X.presheaf.germ_eq x (U := V₁) (V := V₁) hxV₁ hxV₁ (w₁ * inv₁) 1 hgerm_mul
  let W : X.Opens := W_top
  have h12 : i₁ = i₂ := Subsingleton.elim _ _
  rw [← h12, map_mul, map_one] at hW_eq
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  have hWU : W ≤ U := le_trans i₁.le inf_le_left
  let wW : Γ(X, W) := X.presheaf.map (homOfLE hWU).op w
  have hwW_unit : IsUnit wW := by
    have hmul_eq : wW * X.presheaf.map i₁.op inv₁ = 1 := by
      have hcomp : wW = X.presheaf.map i₁.op w₁ := by
        change X.presheaf.map (homOfLE hWU).op w =
          (X.presheaf.map (homOfLE inf_le_left).op ≫ X.presheaf.map i₁.op) w
        rw [← Functor.map_comp]; rfl
      rw [hcomp]
      exact hW_eq
    exact ⟨⟨wW, X.presheaf.map i₁.op inv₁, hmul_eq,
      mul_comm (X.presheaf.map i₁.op inv₁) wW ▸ hmul_eq⟩, rfl⟩
  have hgerm_eq : X.germToFunctionField U w = X.germToFunctionField W wW :=
    (X.presheaf.germ_res_apply (homOfLE hWU) (genericPoint X) (Scheme.genericPoint_mem W) w).symm
  rw [hgerm_eq]
  exact Scheme.ord_of_isUnit hwW_unit hxW

private theorem chart_pullback_equation
    (S_pf : SchPseudofunctor.{u})
    (M : SheafOfModules.{u + 1} (structureSheaf S_pf))
    (R' : Scheme.{u})
    (q_R' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj R')).StrongTrans S_pf)
    (hq_R' : IsRepresentableWith (HoldsViaSome @Etale) q_R')
    (eM : _root_.SheafOfModules.unit ((structureSheaf S_pf).over
        (⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩ : AlgebraicSpaceEtaleObject S_pf)) ≅
      M.over ⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩)
    (U : Scheme.{u})
    (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans S_pf)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (Mchart : U.Modules)
    (hMchart : uliftModulePresheaf.{u + 1} _ Mchart.val ≅
      ((zariskiRestriction S_pf U p hp).obj M).val)
    (O V : U.Opens)
    (e : _root_.SheafOfModules.free (R := U.ringCatSheaf.over O) PUnit ≅ Mchart.over O)
    (t : _root_.SheafOfModules.free (R := U.ringCatSheaf.over V) PUnit ≅ Mchart.over V)
    (u_tr : Γ(U, V ⊓ O)ˣ)
    (hu_smul : Mchart.val.map (homOfLE (inf_le_left : V ⊓ O ≤ V)).op
        (Scheme.Modules.trivializationGenerator Mchart t) =
      (u_tr : Γ(U, V ⊓ O)) • Mchart.val.map (homOfLE (inf_le_right : V ⊓ O ≤ O)).op
        (Scheme.Modules.trivializationGenerator Mchart e))
    (f : R' ⟶ U)
    (k : (⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩ : AlgebraicSpaceEtaleObject S_pf) ⟶
      ⟨AlgSpace.ofScheme.obj U, p, hp⟩)
    (hk_φ : EtaleSiteHom.φ k = AlgSpace.ofScheme.map f)
    (w : Γ(R', f ⁻¹ᵁ V))
    (hw_eq : M.val.map (chartSitePull k f hk_φ (f ⁻¹ᵁ V) V le_rfl).op
        (hMchart.hom.app (op V) (ULift.up (Scheme.Modules.trivializationGenerator Mchart t))) =
      (chartRingHom S_pf R' q_R' hq_R' (f ⁻¹ᵁ V) w) •
        (show M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' (f ⁻¹ᵁ V))) from
          eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' (f ⁻¹ᵁ V))))
            (1 : (structureSheaf S_pf).obj.obj _)))
    (W_R' : R'.Opens) (hW_VO : W_R' ≤ f ⁻¹ᵁ (V ⊓ O))
    (σ_R' : M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' W_R')))
    (hσ_eq : M.val.map (chartSitePull k f hk_φ W_R' O (le_trans hW_VO (fun _ hx => hx.2))).op
        (hMchart.hom.app (op O) (ULift.up (Scheme.Modules.trivializationGenerator Mchart e))) = σ_R')
    (σ_sec : Γ(R', W_R'))
    (hσ_sec : chartRingHom S_pf R' q_R' hq_R' W_R' σ_sec =
      eM.inv.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W_R'))) σ_R') :
    f.appLE (V ⊓ O) W_R' hW_VO (u_tr : Γ(U, V ⊓ O)) * σ_sec =
      R'.presheaf.map (homOfLE (le_trans hW_VO (fun _ hx => hx.1))).op w := by
  let OS := structureSheaf S_pf
  let hW_V : W_R' ≤ f ⁻¹ᵁ V := le_trans hW_VO (fun _ hx => hx.1)
  let hW_O : W_R' ≤ f ⁻¹ᵁ O := le_trans hW_VO (fun _ hx => hx.2)
  let Z_WR' := zariskiRestrictionObj S_pf R' q_R' hq_R' W_R'
  let b_WR' : M.val.obj (op Z_WR') :=
    eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W_R'))) (1 : OS.obj.obj _)
  have hσ_b : σ_R' = (chartRingHom S_pf R' q_R' hq_R' W_R' σ_sec) • b_WR' := by
    rw [hσ_sec]
    exact unitIso_smul_one eM σ_R'
  have hb_res : M.val.map (zariskiRestrictionMap S_pf R' q_R' hq_R' (homOfLE hW_V)).op
      (show M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' (f ⁻¹ᵁ V))) from
        eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' (f ⁻¹ᵁ V))))
          (1 : OS.obj.obj _)) = b_WR' :=
    unitIso_map_one (zariskiRestrictionMap S_pf R' q_R' hq_R' (homOfLE hW_V))
      (zariskiMap_comp_chartInclSite S_pf R' q_R' hq_R' (homOfLE hW_V)) eM
  have hlhs : M.val.map (chartSitePull k f hk_φ W_R' (V ⊓ O) hW_VO).op
      (hMchart.hom.app (op (V ⊓ O)) (ULift.up (Mchart.val.map (homOfLE inf_le_left).op
        (Scheme.Modules.trivializationGenerator Mchart t)))) =
      (chartRingHom S_pf R' q_R' hq_R' W_R' (R'.presheaf.map (homOfLE hW_V).op w)) • b_WR' := by
    rw [zariskiRestriction_hom_naturality hMchart (homOfLE (inf_le_left : V ⊓ O ≤ V))
      (Scheme.Modules.trivializationGenerator Mchart t)]
    rw [module_map_comp_eq (chartSitePull_nat k f hk_φ hW_V inf_le_left le_rfl hW_VO).symm
      (hMchart.hom.app (op V) (ULift.up (Scheme.Modules.trivializationGenerator Mchart t))), hw_eq]
    have hms := M.val.map_smul (zariskiRestrictionMap S_pf R' q_R' hq_R' (homOfLE hW_V)).op
      (chartRingHom S_pf R' q_R' hq_R' (f ⁻¹ᵁ V) w)
      (show M.val.obj (op (zariskiRestrictionObj S_pf R' q_R' hq_R' (f ⁻¹ᵁ V))) from
        eM.hom.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' (f ⁻¹ᵁ V))))
          (1 : OS.obj.obj _))
    refine hms.trans ?_
    rw [hb_res]
    congr 1
    exact chartRingHom_res S_pf R' q_R' hq_R' (homOfLE hW_V) w
  have hrhs : M.val.map (chartSitePull k f hk_φ W_R' (V ⊓ O) hW_VO).op
      (hMchart.hom.app (op (V ⊓ O)) (ULift.up (Mchart.val.map (homOfLE inf_le_left).op
        (Scheme.Modules.trivializationGenerator Mchart t)))) =
      (chartRingHom S_pf R' q_R' hq_R' W_R'
        (f.appLE (V ⊓ O) W_R' hW_VO (u_tr : Γ(U, V ⊓ O)) * σ_sec)) • b_WR' := by
    rw [hu_smul]
    let m_VO : M.val.obj (op (zariskiRestrictionObj S_pf U p hp (V ⊓ O))) :=
      hMchart.hom.app (op (V ⊓ O)) (ULift.up (Mchart.val.map (homOfLE inf_le_right).op
        (Scheme.Modules.trivializationGenerator Mchart e)))
    have hsm' := zariskiRestriction_hom_map_smul hMchart (V ⊓ O) (u_tr : Γ(U, V ⊓ O))
      (Mchart.val.map (homOfLE inf_le_right).op (Scheme.Modules.trivializationGenerator Mchart e))
    refine (congrArg (M.val.map (chartSitePull k f hk_φ W_R' (V ⊓ O) hW_VO).op) hsm').trans ?_
    have hms := M.val.map_smul (chartSitePull k f hk_φ W_R' (V ⊓ O) hW_VO).op
      (chartRingHom S_pf U p hp (V ⊓ O) (u_tr : Γ(U, V ⊓ O))) m_VO
    refine hms.trans ?_
    rw [chartRingHom_nat k f hk_φ W_R' (V ⊓ O) hW_VO (u_tr : Γ(U, V ⊓ O))]
    have hnat_e := zariskiRestriction_hom_naturality hMchart (homOfLE (inf_le_right : V ⊓ O ≤ O))
      (Scheme.Modules.trivializationGenerator Mchart e)
    have he_eq : (M.val.map (chartSitePull k f hk_φ W_R' (V ⊓ O) hW_VO).op m_VO :
        M.val.obj (op Z_WR')) = σ_R' := by
      dsimp only [m_VO]
      rw [hnat_e]
      have hpull_comp : chartSitePull k f hk_φ W_R' (V ⊓ O) hW_VO ≫
          zariskiRestrictionMap S_pf U p hp (homOfLE inf_le_right) =
          chartSitePull k f hk_φ W_R' O hW_O := by
        have h := chartSitePull_nat k f hk_φ (le_refl W_R') inf_le_right hW_O hW_VO
        have hid : zariskiRestrictionMap S_pf R' q_R' hq_R' (homOfLE (le_refl W_R')) = 𝟙 _ :=
          (zariskiRestrictionSiteFunctor S_pf R' q_R' hq_R').map_id W_R'
        rw [hid, Category.id_comp] at h
        exact h.symm
      have h1 : (M.val.map (chartSitePull k f hk_φ W_R' (V ⊓ O) hW_VO).op
          (M.val.map (zariskiRestrictionMap S_pf U p hp (homOfLE inf_le_right)).op
            (hMchart.hom.app (op O) (ULift.up (Scheme.Modules.trivializationGenerator Mchart e)))) :
          M.val.obj (op Z_WR')) =
          M.val.map (chartSitePull k f hk_φ W_R' (V ⊓ O) hW_VO ≫
            zariskiRestrictionMap S_pf U p hp (homOfLE inf_le_right)).op
            (hMchart.hom.app (op O) (ULift.up (Scheme.Modules.trivializationGenerator Mchart e))) :=
        (M.val.map_comp_apply _ _ _).symm
      rw [h1, hpull_comp]
      exact hσ_eq
    change (chartRingHom S_pf R' q_R' hq_R' W_R' (f.appLE (V ⊓ O) W_R' hW_VO (u_tr : Γ(U, V ⊓ O)))) •
        (M.val.map (chartSitePull k f hk_φ W_R' (V ⊓ O) hW_VO).op m_VO : M.val.obj (op Z_WR')) = _
    rw [he_eq, hσ_b]
    exact (smul_smul
        (chartRingHom S_pf R' q_R' hq_R' W_R' (f.appLE (V ⊓ O) W_R' hW_VO (u_tr : Γ(U, V ⊓ O))))
        (chartRingHom S_pf R' q_R' hq_R' W_R' σ_sec) b_WR').trans
      (by rw [← map_mul])
  have hmod_eq : (chartRingHom S_pf R' q_R' hq_R' W_R'
        (f.appLE (V ⊓ O) W_R' hW_VO (u_tr : Γ(U, V ⊓ O)) * σ_sec)) • b_WR' =
      (chartRingHom S_pf R' q_R' hq_R' W_R' (R'.presheaf.map (homOfLE hW_V).op w)) • b_WR' :=
    hrhs.symm.trans hlhs
  apply (chartRingEquiv S_pf R' q_R' hq_R' W_R').bijective.1
  have h1 := congrArg (eM.inv.val.app (op (Over.mk (chartInclSite S_pf R' q_R' hq_R' W_R')))).hom hmod_eq
  rw [unitIso_inv_smul_one eM, unitIso_inv_smul_one eM] at h1
  exact h1

/-- For any two chart data `c₁` and `c₂` in `sectionOrderChartData` for the same nonzero rational
section `s` of an invertible `𝒪_S`-module `M` and the same integral closed substack `D` of the
normalization source `S`, the coefficients at `c₁.etale.u` and `c₂.etale.u` of their respective scheme section
divisors are equal. -/
@[blueprint "section_order_chart_data_independent"]
theorem sectionOrderChartData_independent
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c₁ c₂ : sectionOrderChartData Y W a M s hs D) :
    letI : AlgebraicGeometry.IsIntegral c₁.etale.U := c₁.etale.hIntegral
    letI : IsLocallyNoetherian c₁.etale.U := c₁.etale.hLocallyNoetherian
    letI : SheafOfModules.isInvertible c₁.etale.U c₁.triv.Mchart := c₁.triv.hInvertible
    letI : AlgebraicGeometry.IsIntegral c₂.etale.U := c₂.etale.hIntegral
    letI : IsLocallyNoetherian c₂.etale.U := c₂.etale.hLocallyNoetherian
    letI : SheafOfModules.isInvertible c₂.etale.U c₂.triv.Mchart := c₂.triv.hInvertible
    HodgeAtoms.Chow.rationalSectionDivisor c₁.triv.Mchart c₁.triv.e c₁.triv.hDense c₁.etale.u =
      HodgeAtoms.Chow.rationalSectionDivisor c₂.triv.Mchart c₂.triv.e c₂.triv.hDense c₂.etale.u := by
  have : AlgebraicGeometry.IsIntegral c₁.etale.U := c₁.etale.hIntegral
  have : IsLocallyNoetherian c₁.etale.U := c₁.etale.hLocallyNoetherian
  have : SheafOfModules.isInvertible c₁.etale.U c₁.triv.Mchart := c₁.triv.hInvertible
  have : AlgebraicGeometry.IsIntegral c₂.etale.U := c₂.etale.hIntegral
  have : IsLocallyNoetherian c₂.etale.U := c₂.etale.hLocallyNoetherian
  have : SheafOfModules.isInvertible c₂.etale.U c₂.triv.Mchart := c₂.triv.hInvertible
  -- Step 1: Both chart points have the same image in `|a.source.X|`.
  have hpt : StackPoints.ofScheme c₁.etale.p c₁.etale.u = StackPoints.ofScheme c₂.etale.p c₂.etale.u := by
    obtain ⟨T₁, t₁, x₁, hg₁, heq₁⟩ := c₁.etale.hGeneric
    obtain ⟨T₂, t₂, x₂, hg₂, heq₂⟩ := c₂.etale.hGeneric
    obtain ⟨fD, -, hfD_eq⟩ := HodgeAtoms.Stack.points_map_continuous
      (ClosedSubstack.inclusionOver a.source D.W).left
    change dmFiniteTypeProperStacks.pointOfScheme a.source.X c₁.etale.U c₁.etale.p c₁.etale.u =
      dmFiniteTypeProperStacks.pointOfScheme a.source.X c₂.etale.U c₂.etale.p c₂.etale.u
    rw [heq₁, heq₂]
    erw [← hfD_eq T₁ t₁ x₁, ← hfD_eq T₂ t₂ x₂]
    congr 1
    -- Show the two generic points of `|D.W.toStack|` coincide via its coarse moduli space.
    obtain ⟨hDM, hSep, hFT⟩ := HodgeAtoms.Stack.closedSubstack_inherits_stack_properties a.source D
    obtain ⟨M_c, π_c, -, -, hCoarse⟩ :=
      HodgeAtoms.Stack.coarseModuliSpace_exists (D.W.toStackOver a.source) hDM hSep hFT
    have hInt : HodgeAtoms.Stack.integralAlgebraicSpace M_c.left :=
      HodgeAtoms.Stack.integral_coarse_moduli_space a.source D M_c.left
        ⟨hDM, hSep, hFT, π_c.left, hCoarse⟩
    obtain ⟨V_c, -, hV_ne, hV_int, j_c, hj_open, -⟩ :=
      HodgeAtoms.Stack.integralCoarseSpace_exists_dense_affine_open a.source D M_c.left
        ⟨hDM, hSep, hFT, π_c.left, hCoarse⟩ hInt
    have discSub : ∀ (P : SchemePresheaf.{u}) (S : Scheme.{u})
        (z₁ z₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op S⟩) (f g : z₁ ⟶ z₂), f = g := by
      intro P S z₁ z₂ f g; cases f; cases g; congr
    let fπ : StackPoints D.W.toStack → Points M_c.left.obj :=
      Quot.lift
        (fun b => Points.mk ⟨b.S, b.isSpecOfField, pt M_c.left.obj ((π_c.left.app ⟨op b.S⟩).toFunctor.obj b.x)⟩)
        (by
          rintro b₁ b₂ ⟨L, hL, i, j, ⟨e⟩⟩
          refine Points.sound ⟨L, hL, i, j, ?_⟩
          have h1 : M_c.left.obj.map i.op (pt M_c.left.obj ((π_c.left.app ⟨op b₁.S⟩).toFunctor.obj b₁.x)) =
              pt M_c.left.obj (((ofAlgSpace M_c.left).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
                ((π_c.left.app ⟨op b₁.S⟩).toFunctor.obj b₁.x)) :=
            (pt_map M_c.left.obj i _).symm
          have h2 : M_c.left.obj.map j.op (pt M_c.left.obj ((π_c.left.app ⟨op b₂.S⟩).toFunctor.obj b₂.x)) =
              pt M_c.left.obj (((ofAlgSpace M_c.left).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
                ((π_c.left.app ⟨op b₂.S⟩).toFunctor.obj b₂.x)) :=
            (pt_map M_c.left.obj j _).symm
          rw [h1, h2]
          exact hom_eq M_c.left.obj
            ((Cat.Hom.toNatIso (π_c.left.naturality i.op.toLoc)).inv.app b₁.x ≫
              (π_c.left.app ⟨op L⟩).toFunctor.map e.hom ≫
              (Cat.Hom.toNatIso (π_c.left.naturality j.op.toLoc)).hom.app b₂.x))
    have hfπ_cont : @Continuous _ _ (StackPoints.instTopologicalSpace D.W.toStack)
        inferInstance fπ := by
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
      rw [continuous_coinduced_dom]
      let u : yoneda.obj U ⟶ M_c.left.obj := homOfStrongTrans (p.vcomp π_c.left)
      have hfun : fπ ∘ StackPoints.ofScheme p = fun y : U => Points.map u (schemePoint U y) := by
        funext y
        let c := U.fromSpecResidueField y
        simp only [Function.comp_apply, schemePoint, Points.map_mk]
        show Points.mk (FieldPoint.mk (Spec (U.residueField y)) _ _) =
          Points.mk (FieldPoint.mk (Spec (U.residueField y)) _ _)
        congr 1
        refine congrArg (FieldPoint.mk (Spec (U.residueField y)) _) ?_
        let idObj : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ :=
          ULift.up (Discrete.mk (𝟙 U))
        let cObj : (schemeStack U).toSchPseudofunctor.obj ⟨op (Spec (U.residueField y))⟩ :=
          ULift.up (Discrete.mk c)
        have hcomp_id : ((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj ≅
            cObj :=
          ⟨homOfEq (yoneda.obj U) (Category.comp_id c),
           homOfEq (yoneda.obj U) (Category.comp_id c).symm,
           discSub _ _ _ _ _ _, discSub _ _ _ _ _ _⟩
        have hnat := (Cat.Hom.toNatIso (p.naturality c.op.toLoc)).inv.app idObj
        exact hom_eq M_c.left.obj ((π_c.left.app ⟨op (Spec (U.residueField y))⟩).toFunctor.map
          (hnat ≫ (p.app ⟨op (Spec (U.residueField y))⟩).toFunctor.map hcomp_id.hom))
      rw [hfun]
      exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u) continuous_coinduced_rng)
    have hfπ_surj : Function.Surjective fπ := by
      intro z
      induction z using Points.ind with
      | mk b =>
        rcases b with ⟨S, ⟨K, hK, ⟨e⟩⟩, m⟩
        let : Field K := hK.toField
        let Ω := AlgebraicClosure K
        let i : Spec (.of Ω) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ e.inv
        let m' : M_c.left.obj.obj (op (Spec (.of Ω))) := M_c.left.obj.map i.op m
        obtain ⟨x_obj, hq'⟩ := hCoarse.2.exists_obj Ω m'
        refine ⟨Quot.mk _ ⟨Spec (.of Ω), ⟨.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, x_obj⟩, ?_⟩
        show Points.mk _ = Points.mk _
        refine Points.sound ⟨Spec (.of Ω), ⟨.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩, 𝟙 _, i, ?_⟩
        simpa [m'] using hq'
    have hgen_M : ∀ (z : StackPoints D.W.toStack),
        @IsGenericPoint _ (StackPoints.instTopologicalSpace D.W.toStack) z Set.univ →
        IsGenericPoint (fπ z) Set.univ := by
      intro z hz
      rw [isGenericPoint_def] at hz ⊢
      apply Set.Subset.antisymm (Set.subset_univ _)
      rw [← hfπ_surj.range_eq, ← Set.image_univ, ← hz]
      exact (image_closure_subset_closure_image hfπ_cont).trans (by simp)
    have hopen_sub : ∀ (O : V_c.Opens),
        IsOpen (Set.range (Points.map (yoneda.map O.ι ≫ j_c))) := by
      intro O
      have hOj : (@IsOpenImmersion).presheaf (yoneda.map O.ι ≫ j_c) := by
        have h1 : (@IsOpenImmersion).presheaf (yoneda.map O.ι) :=
          (MorphismProperty.relative_map_iff (P := @IsOpenImmersion) (F := yoneda)).mpr inferInstance
        exact MorphismProperty.comp_mem _ _ _ h1 hj_open
      rw [isOpen_iSup_iff]
      intro U
      rw [isOpen_iSup_iff]
      intro u
      rw [isOpen_coinduced]
      have hpre : (fun y : U => Points.map u (schemePoint U y)) ⁻¹'
          Set.range (Points.map (yoneda.map O.ι ≫ j_c)) = Set.range (hOj.rep.snd u) := by
        ext y
        constructor
        · rintro ⟨q', hq'⟩
          revert hq'
          refine Points.ind (fun b hq' => ?_) q'
          let xy : Spec (U.residueField y) ⟶ U := U.fromSpecResidueField y
          obtain ⟨L, hL, i, k, he⟩ := (HodgeAtoms.Stack.points_mk_eq_iff (X := M_c.left.obj)
            (a := ⟨b.S, b.isSpecOfField, (yoneda.map O.ι ≫ j_c).app _ b.x⟩)
            (b := ⟨Spec (U.residueField y), ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              u.app _ xy⟩)).1 (by simpa only [schemePoint, Points.map_mk, xy] using hq')
          have hEq : (yoneda.map O.ι ≫ j_c).app (op L) (i ≫ b.x) = u.app (op L) (k ≫ xy) := by
            calc (yoneda.map O.ι ≫ j_c).app (op L) (i ≫ b.x)
                = (yoneda.map O.ι ≫ j_c).app (op L) ((yoneda.obj O.toScheme).map i.op b.x) := by simp
              _ = M_c.left.obj.map i.op ((yoneda.map O.ι ≫ j_c).app (op b.S) b.x) := by
                  simpa using ((yoneda.map O.ι ≫ j_c).naturality_apply i.op b.x)
              _ = M_c.left.obj.map k.op (u.app _ xy) := he
              _ = u.app (op L) ((yoneda.obj U).map k.op xy) := by
                  simpa using (u.naturality_apply k.op xy).symm
              _ = u.app (op L) (k ≫ xy) := by simp
          have hnat : yoneda.map (i ≫ b.x) ≫ (yoneda.map O.ι ≫ j_c) = yoneda.map (k ≫ xy) ≫ u := by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
            exact hEq
          let ℓ : L ⟶ hOj.rep.pullback u := hOj.rep.lift' (i ≫ b.x) (k ≫ xy) hnat
          obtain ⟨K, hK, ⟨eL⟩⟩ := hL
          let : Field K := hK.toField
          let eL' : L ≅ Spec (CommRingCat.of K) := eL
          let l₀ : L := eL'.inv default
          refine ⟨ℓ l₀, ?_⟩
          rw [← Scheme.Hom.comp_apply ℓ (hOj.rep.snd u),
            hOj.rep.lift'_snd (i ≫ b.x) (k ≫ xy) hnat, Scheme.Hom.comp_apply]
          exact Scheme.fromSpecResidueField_apply y (k l₀)
        · rintro ⟨z, rfl⟩
          refine ⟨Points.map (yoneda.map (hOj.rep.fst' u)) (schemePoint (hOj.rep.pullback u) z), ?_⟩
          have hw : yoneda.map (hOj.rep.fst' u) ≫ (yoneda.map O.ι ≫ j_c) =
              yoneda.map (hOj.rep.snd u) ≫ u := by
            simpa [hOj.rep.map_fst' u] using hOj.rep.w u
          rw [← pointsMap_comp, hw, pointsMap_comp]
          simp only [schemePoint, Points.map_mk]
          refine Points.sound ⟨Spec ((hOj.rep.pullback u).residueField z),
            ⟨(hOj.rep.pullback u).residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, Spec.map ((hOj.rep.snd u).residueFieldMap z), ?_⟩
          have hnat := u.naturality_apply
            (Spec.map ((hOj.rep.snd u).residueFieldMap z)).op
            (U.fromSpecResidueField ((hOj.rep.snd u) z))
          have hspec := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (hOj.rep.snd u) z
          change M_c.left.obj.map (𝟙 _).op
              (u.app _ ((hOj.rep.pullback u).fromSpecResidueField z ≫ hOj.rep.snd u)) =
            M_c.left.obj.map (Spec.map ((hOj.rep.snd u).residueFieldMap z)).op
              (u.app _ (U.fromSpecResidueField ((hOj.rep.snd u) z)))
          rw [op_id, CategoryTheory.Functor.map_id]
          change u.app _ ((hOj.rep.pullback u).fromSpecResidueField z ≫ hOj.rep.snd u) = _
          exact (congrArg (u.app (op (Spec ((hOj.rep.pullback u).residueField z))))
            hspec.symm).trans hnat
      rw [hpre]
      exact (hOj.property_snd u).isOpen_range
    have hj_inj : Function.Injective (fun v : V_c => Points.map j_c (schemePoint V_c v)) := by
      intro v₁ v₂ hv
      obtain ⟨L, hL, i, k, he⟩ := (HodgeAtoms.Stack.points_mk_eq_iff (X := M_c.left.obj)
        (a := ⟨Spec (V_c.residueField v₁), ⟨V_c.residueField v₁, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          j_c.app _ (V_c.fromSpecResidueField v₁)⟩)
        (b := ⟨Spec (V_c.residueField v₂), ⟨V_c.residueField v₂, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          j_c.app _ (V_c.fromSpecResidueField v₂)⟩)).1 (by simpa [schemePoint, Points.map_mk] using hv)
      have hEq : j_c.app (op L) (i ≫ V_c.fromSpecResidueField v₁) =
          j_c.app (op L) (k ≫ V_c.fromSpecResidueField v₂) := by
        calc j_c.app (op L) (i ≫ V_c.fromSpecResidueField v₁)
            = j_c.app (op L) ((yoneda.obj V_c).map i.op (V_c.fromSpecResidueField v₁)) := by simp
          _ = M_c.left.obj.map i.op (j_c.app _ (V_c.fromSpecResidueField v₁)) := by
              simpa using j_c.naturality_apply i.op (V_c.fromSpecResidueField v₁)
          _ = M_c.left.obj.map k.op (j_c.app _ (V_c.fromSpecResidueField v₂)) := he
          _ = j_c.app (op L) ((yoneda.obj V_c).map k.op (V_c.fromSpecResidueField v₂)) := by
              simpa using (j_c.naturality_apply k.op (V_c.fromSpecResidueField v₂)).symm
          _ = j_c.app (op L) (k ≫ V_c.fromSpecResidueField v₂) := by simp
      have hj_app_inj : Function.Injective (j_c.app (op L)) := by
        intro f₁ f₂ hf
        have hnat : yoneda.map f₁ ≫ j_c = yoneda.map f₂ ≫ j_c := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
          exact hf
        have hfst_open : IsOpenImmersion (hj_open.rep.snd j_c) := hj_open.property_snd j_c
        let Δ : V_c ⟶ hj_open.rep.pullback j_c := hj_open.rep.lift' (𝟙 V_c) (𝟙 V_c) rfl
        have hΔ_fst : Δ ≫ hj_open.rep.fst' j_c = 𝟙 V_c := hj_open.rep.lift'_fst (𝟙 V_c) (𝟙 V_c) rfl
        have hΔ_snd : Δ ≫ hj_open.rep.snd j_c = 𝟙 V_c := hj_open.rep.lift'_snd _ _ rfl
        have hsndΔ : hj_open.rep.snd j_c ≫ Δ = 𝟙 (hj_open.rep.pullback j_c) := by
          apply (cancel_mono (hj_open.rep.snd j_c)).mp
          rw [Category.assoc, hΔ_snd, Category.comp_id, Category.id_comp]
        have hfst_eq_snd : hj_open.rep.fst' j_c = hj_open.rep.snd j_c := by
          calc hj_open.rep.fst' j_c
              = 𝟙 _ ≫ hj_open.rep.fst' j_c := (Category.id_comp _).symm
            _ = (hj_open.rep.snd j_c ≫ Δ) ≫ hj_open.rep.fst' j_c := by rw [hsndΔ]
            _ = hj_open.rep.snd j_c ≫ (Δ ≫ hj_open.rep.fst' j_c) := Category.assoc _ _ _
            _ = hj_open.rep.snd j_c := by rw [hΔ_fst, Category.comp_id]
        let ℓ : L ⟶ hj_open.rep.pullback j_c := hj_open.rep.lift' f₁ f₂ hnat
        have hℓ_fst : ℓ ≫ hj_open.rep.fst' j_c = f₁ := hj_open.rep.lift'_fst f₁ f₂ hnat
        calc f₁ = ℓ ≫ hj_open.rep.fst' j_c := hℓ_fst.symm
          _ = ℓ ≫ hj_open.rep.snd j_c := by rw [hfst_eq_snd]
          _ = f₂ := hj_open.rep.lift'_snd f₁ f₂ hnat
      have hmap_eq : i ≫ V_c.fromSpecResidueField v₁ = k ≫ V_c.fromSpecResidueField v₂ :=
        hj_app_inj hEq
      obtain ⟨K, hK, ⟨eL⟩⟩ := hL
      let : Field K := hK.toField
      let eL' : L ≅ Spec (CommRingCat.of K) := eL
      let l₀ : L := eL'.inv default
      have hpt' := congrArg (fun f : L ⟶ V_c => f l₀) hmap_eq
      simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using hpt'
    have hgen_eq_M : fπ (StackPoints.ofScheme t₁ x₁) = fπ (StackPoints.ofScheme t₂ x₂) := by
      have hgM₁ : IsGenericPoint (fπ (StackPoints.ofScheme t₁ x₁)) Set.univ := hgen_M _ hg₁
      have hgM₂ : IsGenericPoint (fπ (StackPoints.ofScheme t₂ x₂)) Set.univ := hgen_M _ hg₂
      have hhit : ∀ (y : Points M_c.left.obj), IsGenericPoint y Set.univ →
          y = Points.map j_c (schemePoint V_c (genericPoint V_c)) := by
        intro y hy
        have htop_open : IsOpen (Set.range (Points.map (yoneda.map (⊤ : V_c.Opens).ι ≫ j_c))) :=
          hopen_sub ⊤
        have htop_ne : (Set.range (Points.map (yoneda.map (⊤ : V_c.Opens).ι ≫ j_c))).Nonempty := by
          obtain ⟨v₀⟩ := hV_ne
          exact ⟨_, ⟨schemePoint (⊤ : V_c.Opens).toScheme ⟨v₀, trivial⟩, rfl⟩⟩
        have hy_mem : y ∈ Set.range (Points.map (yoneda.map (⊤ : V_c.Opens).ι ≫ j_c)) :=
          (hy.mem_open_set_iff htop_open).mpr (by simpa using htop_ne)
        obtain ⟨q', hq'⟩ := hy_mem
        have hv_ex : ∃ v : V_c, y = Points.map j_c (schemePoint V_c v) := by
          revert hq'
          refine Points.ind (fun b hq' => ?_) q'
          obtain ⟨K, hK, ⟨eS⟩⟩ := b.isSpecOfField
          let : Field K := hK.toField
          let eS' : b.S ≅ Spec (CommRingCat.of K) := eS
          let fV : Spec (CommRingCat.of K) ⟶ V_c := eS'.inv ≫ b.x ≫ (⊤ : V_c.Opens).ι
          let v : V_c := fV (IsLocalRing.closedPoint K)
          refine ⟨v, ?_⟩
          rw [← hq', pointsMap_comp]
          have hsch : Points.map (yoneda.map (⊤ : V_c.Opens).ι) (Points.mk b) = schemePoint V_c v := by
            have hres := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K V_c fV
            rw [Points.map_mk]
            refine Points.sound ⟨Spec (CommRingCat.of K), ⟨K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
              eS'.inv, Spec.map (V_c.descResidueField (V_c.stalkClosedPointTo fV)), ?_⟩
            exact hres.symm
          rw [hsch]
        obtain ⟨v, rfl⟩ := hv_ex
        congr 2
        apply IsGenericPoint.eq _ (genericPoint_spec V_c)
        rw [isGenericPoint_def]
        by_contra hne
        let O : V_c.Opens := ⟨(closure ({v} : Set V_c))ᶜ, isClosed_closure.isOpen_compl⟩
        have hO_ne : (O : Set V_c).Nonempty := Set.nonempty_compl.mpr hne
        have hO_open : IsOpen (Set.range (Points.map (yoneda.map O.ι ≫ j_c))) := hopen_sub O
        have hO_range_ne : (Set.range (Points.map (yoneda.map O.ι ≫ j_c))).Nonempty := by
          obtain ⟨w, hw⟩ := hO_ne
          exact ⟨_, ⟨schemePoint O.toScheme ⟨w, hw⟩, rfl⟩⟩
        have hv_in : Points.map j_c (schemePoint V_c v) ∈
            Set.range (Points.map (yoneda.map O.ι ≫ j_c)) :=
          (hy.mem_open_set_iff hO_open).mpr (by simpa using hO_range_ne)
        obtain ⟨q'', hq''⟩ := hv_in
        revert hq''
        refine Points.ind (fun b hq'' => ?_) q''
        obtain ⟨K, hK, ⟨eS⟩⟩ := b.isSpecOfField
        let : Field K := hK.toField
        let eS' : b.S ≅ Spec (CommRingCat.of K) := eS
        let fO : Spec (CommRingCat.of K) ⟶ O.toScheme := eS'.inv ≫ b.x
        let fOV : Spec (CommRingCat.of K) ⟶ V_c := fO ≫ O.ι
        let v' : V_c := fOV (IsLocalRing.closedPoint K)
        have hsch : Points.map (yoneda.map O.ι) (Points.mk b) = schemePoint V_c v' := by
          have hres := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K V_c fOV
          rw [Points.map_mk]
          refine Points.sound ⟨Spec (CommRingCat.of K), ⟨K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
            eS'.inv, Spec.map (V_c.descResidueField (V_c.stalkClosedPointTo fOV)), ?_⟩
          exact (Category.assoc _ _ _).symm.trans hres.symm
        rw [pointsMap_comp, hsch] at hq''
        have hvw : v' = v := hj_inj hq''
        have hvO : v ∈ (O : Set V_c) := hvw ▸ (fO (IsLocalRing.closedPoint K)).2
        exact hvO (subset_closure (Set.mem_singleton v))
      exact (hhit _ hgM₁).trans (hhit _ hgM₂).symm
    -- Now use `hCoarse.2` (injectivity on `Spec Ω`-points) to deduce `p₁ = p₂` from `fπ p₁ = fπ p₂`.
    have hgen_eq_D : StackPoints.ofScheme t₁ x₁ = StackPoints.ofScheme t₂ x₂ := by
      obtain ⟨L, hL, i, j, he⟩ := (HodgeAtoms.Stack.points_mk_eq_iff (X := M_c.left.obj)).1 hgen_eq_M
      obtain ⟨K, hK, ⟨eL⟩⟩ := hL
      let : Field K := hK.toField
      let Ω := AlgebraicClosure K
      let kΩ : Spec (.of Ω) ⟶ L := Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ eL.inv
      let g₁ : Spec (.of Ω) ⟶ T₁ := kΩ ≫ i ≫ T₁.fromSpecResidueField x₁
      let g₂ : Spec (.of Ω) ⟶ T₂ := kΩ ≫ j ≫ T₂.fromSpecResidueField x₂
      let φ₁ : StackInGroupoids.Hom (schemeStack (Spec (.of Ω))) D.W.toStack :=
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₁)).vcomp t₁
      let φ₂ : StackInGroupoids.Hom (schemeStack (Spec (.of Ω))) D.W.toStack :=
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g₂)).vcomp t₂
      let iso_pull : ∀ {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack)
          (x : T) (h : Spec (.of Ω) ⟶ Spec (T.residueField x)),
          (D.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
              ((D.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField x).op.toLoc).toFunctor.obj
                ((t.app ⟨op T⟩).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) ≅
            ((((HodgeAtoms.Stack.ofPresheafHom
                (yoneda.map (h ≫ T.fromSpecResidueField x))).vcomp t).app
              ⟨op (Spec (.of Ω))⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ Spec (.of Ω))) from ⟨⟨𝟙 _⟩⟩)) := by
        intro T t x h
        let f0 : Spec (.of Ω) ⟶ T := h ≫ T.fromSpecResidueField x
        have h1 := (Cat.Hom.toNatIso (D.W.toStack.toSchPseudofunctor.mapComp
          (T.fromSpecResidueField x).op.toLoc h.op.toLoc)).symm.app
          ((t.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
        have h1' : (D.W.toStack.toSchPseudofunctor.map
              ((T.fromSpecResidueField x).op.toLoc ≫ h.op.toLoc)).toFunctor.obj
              ((t.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ≅
            (D.W.toStack.toSchPseudofunctor.map f0.op.toLoc).toFunctor.obj
              ((t.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) :=
          eqToIso (by rfl)
        have h2 := (Cat.Hom.toNatIso (t.naturality f0.op.toLoc)).symm.app
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
        have h3 : (t.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
              (((schemeStack T).toSchPseudofunctor.map f0.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ≅
            (t.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ T)) from ⟨⟨𝟙 _ ≫ f0⟩⟩) :=
          (t.app ⟨op (Spec (.of Ω))⟩).toFunctor.mapIso (eqToIso (by
            change (⟨⟨f0 ≫ 𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ T))) = ⟨⟨𝟙 _ ≫ f0⟩⟩
            rw [Category.comp_id, Category.id_comp]))
        exact h1 ≪≫ h1' ≪≫ h2 ≪≫ h3
      have hpull_pt : ∀ {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack)
          (x : T) (h : Spec (.of Ω) ⟶ Spec (T.residueField x)),
          pt M_c.left.obj ((π_c.left.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
            ((((HodgeAtoms.Stack.ofPresheafHom
                (yoneda.map (h ≫ T.fromSpecResidueField x))).vcomp t).app
              ⟨op (Spec (.of Ω))⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ Spec (.of Ω))) from ⟨⟨𝟙 _⟩⟩))) =
          M_c.left.obj.map h.op (pt M_c.left.obj ((π_c.left.app ⟨op (Spec (T.residueField x))⟩).toFunctor.obj
            ((D.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField x).op.toLoc).toFunctor.obj
              ((t.app ⟨op T⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))))) := by
        intro T t x h
        let obj := (D.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField x).op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
        have h1 := hom_eq M_c.left.obj
          ((π_c.left.app ⟨op (Spec (.of Ω))⟩).toFunctor.map (iso_pull t x h).inv ≫
            (Cat.Hom.toNatIso (π_c.left.naturality h.op.toLoc)).hom.app obj)
        exact h1.trans (pt_map M_c.left.obj h _)
      have hφ_eq : pt M_c.left.obj ((π_c.left.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
            ((φ₁.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ Spec (.of Ω))) from ⟨⟨𝟙 _⟩⟩))) =
          pt M_c.left.obj ((π_c.left.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
            ((φ₂.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ Spec (.of Ω))) from ⟨⟨𝟙 _⟩⟩))) := by
        have h1 := hpull_pt t₁ x₁ (kΩ ≫ i)
        have h2 := hpull_pt t₂ x₂ (kΩ ≫ j)
        have he' := congrArg (M_c.left.obj.map kΩ.op) he
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at he'
        have hφ₁_eq : g₁ = (kΩ ≫ i) ≫ T₁.fromSpecResidueField x₁ := by simp [g₁, Category.assoc]
        have hφ₂_eq : g₂ = (kΩ ≫ j) ≫ T₂.fromSpecResidueField x₂ := by simp [g₂, Category.assoc]
        calc _ = M_c.left.obj.map (kΩ ≫ i).op _ := by
                simpa only [φ₁, hφ₁_eq] using h1
          _ = M_c.left.obj.map (kΩ ≫ j).op _ := he'
          _ = _ := by simpa only [φ₂, hφ₂_eq] using h2.symm
      obtain ⟨e_mid⟩ := hCoarse.2.nonempty_iso_obj Ω hφ_eq
      refine Quot.sound ⟨Spec (.of Ω), ⟨.of Ω, Field.toIsField Ω, ⟨Iso.refl _⟩⟩,
        kΩ ≫ i, kΩ ≫ j, ⟨?_⟩⟩
      have h1_eq : (φ₁.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ Spec (.of Ω))) from ⟨⟨𝟙 _⟩⟩) =
          (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map ((kΩ ≫ i) ≫ T₁.fromSpecResidueField x₁))).vcomp t₁).app
            ⟨op (Spec (.of Ω))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ := by
        simp only [φ₁, g₁, Category.assoc]
      have h2_eq : (φ₂.app ⟨op (Spec (.of Ω))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (.of Ω) ⟶ Spec (.of Ω))) from ⟨⟨𝟙 _⟩⟩) =
          (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map ((kΩ ≫ j) ≫ T₂.fromSpecResidueField x₂))).vcomp t₂).app
            ⟨op (Spec (.of Ω))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ := by
        simp only [φ₂, g₂, Category.assoc]
      exact iso_pull t₁ x₁ (kΩ ≫ i) ≪≫ (eqToIso h1_eq).symm ≪≫ e_mid ≪≫
        eqToIso h2_eq ≪≫ (iso_pull t₂ x₂ (kΩ ≫ j)).symm
    exact hgen_eq_D
  -- Step 2: Common pointed étale scheme refinement of `(c₁.etale.p, c₁.etale.u)` and `(c₂.etale.p, c₂.etale.u)`.
  obtain ⟨R, a₁, a₂, r, q, ha₁, ha₂, hr₁, hr₂, hm₁, hm₂⟩ :=
    HodgeAtoms.Stack.pointedEtaleChartRefinement
      c₁.etale.p c₂.etale.p c₁.etale.hp c₂.etale.hp c₁.etale.u c₂.etale.u hpt
  have : Etale a₁ := ha₁
  have : Etale a₂ := ha₂
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian a₁
  -- Step 3: Étale morphisms preserve coheight.
  have hco_etale : ∀ {U V : Scheme.{u}} [IsLocallyNoetherian U] [IsLocallyNoetherian V]
      (f : U ⟶ V) [Etale f] (x : U), Order.coheight (f x) = Order.coheight x := by
    intro U V _ _ f _ x
    let : Algebra (V.presheaf.stalk (f x)) (U.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    have : Module.Flat (V.presheaf.stalk (f x)) (U.presheaf.stalk x) := Flat.stalkMap f x
    have : Algebra.HasGoingDown (V.presheaf.stalk (f x)) (U.presheaf.stalk x) :=
      Algebra.HasGoingDown.of_flat
    have hmax : (IsLocalRing.maximalIdeal (V.presheaf.stalk (f x))).map
        (algebraMap (V.presheaf.stalk (f x)) (U.presheaf.stalk x)) =
        IsLocalRing.maximalIdeal (U.presheaf.stalk x) :=
      AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale f x
    have hdim : ringKrullDim (U.presheaf.stalk x) = ringKrullDim (V.presheaf.stalk (f x)) :=
      TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq hmax
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at hdim
    exact (WithBot.coe_inj.mp hdim).symm
  -- Step 3b: Étale morphisms between integral locally Noetherian schemes are dominant and preserve `Scheme.ord`.
  have hdom_etale : ∀ {U V : Scheme.{u}} [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral V]
      (f : U ⟶ V) [Etale f], IsDominant f := by
    intro U V _ _ f _
    have hgen : GeneralizingMap f := Flat.generalizingMap f
    obtain ⟨x0⟩ := (inferInstance : Nonempty U)
    obtain ⟨x, -, hfx⟩ := hgen (genericPoint_specializes (f x0))
    have h1 : f (genericPoint U) ⤳ genericPoint V :=
      hfx ▸ (genericPoint_specializes x).map f.continuous
    have h2 : genericPoint V ⤳ f (genericPoint U) := genericPoint_specializes _
    have hfgen : f (genericPoint U) = genericPoint V := (h1.antisymm h2).eq
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range]
    exact Set.eq_univ_of_subset
      (closure_mono (Set.singleton_subset_iff.mpr ⟨genericPoint U, hfgen⟩))
      (genericPoint_closure V)
  have hord_etale : ∀ {U V : Scheme.{u}} [AlgebraicGeometry.IsIntegral U] [IsLocallyNoetherian U]
      [AlgebraicGeometry.IsIntegral V] [IsLocallyNoetherian V] (f : U ⟶ V) [Etale f] [IsDominant f]
      (x : U) (g : V.functionFieldˣ),
      U.ord ((AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom g.val) x = V.ord g.val (f x) := by
    intro U V _ _ _ _ f _ _ x g
    by_cases hx : Order.coheight x = 1
    · have hfx : Order.coheight (f x) = 1 := (hco_etale f x).trans hx
      let A := V.presheaf.stalk (f x)
      let B := U.presheaf.stalk x
      let φ : A →+* B := (f.stalkMap x).hom
      let : Algebra A B := φ.toAlgebra
      have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
      have : Module.Flat A B := Flat.stalkMap f x
      have hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
          IsLocalRing.maximalIdeal B := AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale f x
      have : Ring.KrullDimLE 1 A := by
        rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hfx]; rfl
      have : Ring.KrullDimLE 1 B := by
        rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hx]; rfl
      obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) g.val
      dsimp only at hpq
      have hq0 : (q : A) ≠ 0 := nonZeroDivisors.ne_zero q.2
      have hp0 : p ≠ 0 := by
        intro hp
        apply g.ne_zero
        rw [← hpq, hp, IsLocalization.mk'_zero]
      have hmulA : algebraMap A V.functionField (q : A) * g.val =
          algebraMap A V.functionField p := by
        rw [← hpq, IsLocalization.mk'_spec']
      have hφ_ne_zero : ∀ t : A, t ≠ 0 → φ t ≠ 0 := by
        intro t ht hφt
        apply ht
        apply IsFractionRing.injective A V.functionField
        apply (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom.injective
        rw [f.functionFieldMap_algebraMap_stalk x, hφt, map_zero, map_zero, map_zero]
      have hφp0 : φ p ≠ 0 := hφ_ne_zero p hp0
      have hφq0 : φ (q : A) ≠ 0 := hφ_ne_zero (q : A) hq0
      have hmulB : algebraMap B U.functionField (φ (q : A)) * (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom g.val =
          algebraMap B U.functionField (φ p) := by
        have := congrArg (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom hmulA
        rw [map_mul, f.functionFieldMap_algebraMap_stalk x,
          f.functionFieldMap_algebraMap_stalk x] at this
        exact this
      have hord_alg : ∀ {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W]
          (z : W) (hz : Order.coheight z = 1) (t : W.presheaf.stalk z) (ht : t ≠ 0),
          W.ord (algebraMap (W.presheaf.stalk z) W.functionField t) z =
            ((Ring.ord (W.presheaf.stalk z) t).toNat : ℤ) := by
        intro W _ _ z hz t ht
        have : Ring.KrullDimLE 1 (W.presheaf.stalk z) := by
          rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
        have hnz : algebraMap (W.presheaf.stalk z) W.functionField t ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ht
        have ht_nz : t ∈ nonZeroDivisors (W.presheaf.stalk z) := mem_nonZeroDivisors_of_ne_zero ht
        rw [Scheme.ord_eq_iff hz hnz]
        change Ring.ordFrac (W.presheaf.stalk z) (algebraMap _ _ t) = _
        rw [Ring.ordFrac_eq_ord,
          Ring.ordMonoidWithZeroHom_eq_coe _ ht_nz (ENat.natCast_toNat (Ring.ord_ne_top ht_nz)).symm]
      have hA_eq : V.ord (algebraMap A V.functionField (q : A)) (f x) + V.ord g.val (f x) =
          V.ord (algebraMap A V.functionField p) (f x) := by
        rw [← Scheme.ord_mul ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq0) g.ne_zero,
          hmulA]
      have hB_eq : U.ord (algebraMap B U.functionField (φ (q : A))) x +
          U.ord ((AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom g.val) x =
          U.ord (algebraMap B U.functionField (φ p)) x := by
        rw [← Scheme.ord_mul ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hφq0)
          ((map_ne_zero_iff _ (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom.injective).mpr g.ne_zero), hmulB]
      rw [hord_alg (f x) hfx (q : A) hq0, hord_alg (f x) hfx p hp0] at hA_eq
      rw [hord_alg x hx (φ (q : A)) hφq0, hord_alg x hx (φ p) hφp0] at hB_eq
      change ((Ring.ord B (algebraMap A B (q : A))).toNat : ℤ) + _ =
        ((Ring.ord B (algebraMap A B p)).toNat : ℤ) at hB_eq
      rw [HodgeAtoms.Stack.principalLength_baseChange hmax (q : A),
        HodgeAtoms.Stack.principalLength_baseChange hmax p] at hB_eq
      dsimp only [A] at hB_eq
      omega
    · have hfx : Order.coheight (f x) ≠ 1 := by rw [hco_etale f x]; exact hx
      rw [Scheme.ord_eq_zero_of_coheight_neq_one hx, Scheme.ord_eq_zero_of_coheight_neq_one hfx]
  have hco₁ : Order.coheight c₁.etale.u = Order.coheight r := by
    rw [← hr₁]; exact hco_etale a₁ r
  have hco₂ : Order.coheight c₂.etale.u = Order.coheight r := by
    rw [← hr₂]; exact hco_etale a₂ r
  -- Step 4: Reduce to `Scheme.ord` of the generator rational units at local trivializations.
  obtain ⟨V₁, t₁, hu₁⟩ := exists_mem_trivialization c₁.triv.Mchart c₁.etale.u
  obtain ⟨V₂, t₂, hu₂⟩ := exists_mem_trivialization c₂.triv.Mchart c₂.etale.u
  have : Nonempty V₁ := ⟨⟨c₁.etale.u, hu₁⟩⟩
  have : Nonempty V₂ := ⟨⟨c₂.etale.u, hu₂⟩⟩
  rw [HodgeAtoms.Chow.rationalSectionDivisor_apply c₁.triv.Mchart c₁.triv.e c₁.triv.hDense t₁ hu₁,
    HodgeAtoms.Chow.rationalSectionDivisor_apply c₂.triv.Mchart c₂.triv.e c₂.triv.hDense t₂ hu₂]
  by_cases hcor : Order.coheight r = 1
  · have hc₁ : Order.coheight c₁.etale.u = 1 := hco₁.trans hcor
    have hc₂ : Order.coheight c₂.etale.u = 1 := hco₂.trans hcor
    -- Step 5: Refine `(R, r)` to an integral locally Noetherian normal scheme `R'` on which `M` is
    -- globally trivial (isomorphic to `SheafOfModules.unit` on `Over R'_et`).
    have hschemePoint_inj : ∀ {U : Scheme.{u}} {x y : U},
        schemePoint U x = schemePoint U y → x = y := by
      intro U x y hxy
      obtain ⟨L, hL, i, k, he⟩ := (HodgeAtoms.Stack.points_mk_eq_iff (X := yoneda.obj U)).1 hxy
      obtain ⟨K, hK, ⟨eL⟩⟩ := hL
      let : Field K := hK.toField
      let eL' : L ≅ Spec (CommRingCat.of K) := eL
      let l₀ : L := eL'.inv default
      have hpt' := congrArg (fun f : L ⟶ U => f l₀) he
      simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using hpt'
    let q₁ : StackInGroupoids.Hom (schemeStack R) a.source.X :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map a₁)).vcomp c₁.etale.p
    have hq₁ : IsRepresentableWith (HoldsViaSome @Etale) q₁ :=
      HodgeAtoms.Stack.compositionRepresentableEtale _ c₁.etale.p
        ((isEtaleSpaceHom_iff _).1 ((HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff c₁.etale.U R a₁).mp ha₁)) c₁.etale.hp
    let R_et : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj R, q₁, hq₁⟩
    obtain ⟨locGen, hlocInv⟩ :=
      (inferInstance : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf a.source.X.toSchPseudofunctor) M).exists_isInvertible
    have : (etalePrecoverage a.source.X.toSchPseudofunctor).HasIsos :=
      HodgeAtoms.Stack.etalePrecoverage_hasIsos a.source.X.toSchPseudofunctor
    have : (etalePrecoverage a.source.X.toSchPseudofunctor).HasPullbacks :=
      HodgeAtoms.Stack.etalePrecoverage_hasPullbacks a.source.X.toSchPseudofunctor
    have : (etalePrecoverage a.source.X.toSchPseudofunctor).IsStableUnderBaseChange :=
      HodgeAtoms.Stack.etalePrecoverage_stableBaseChange a.source.X.toSchPseudofunctor
    have : (etalePrecoverage a.source.X.toSchPseudofunctor).IsStableUnderComposition :=
      HodgeAtoms.Stack.etalePrecoverage_stableComposition a.source.X.toSchPseudofunctor
    obtain ⟨Tcov, hTcov, hTcov_le⟩ :=
      (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition
        (J := etalePrecoverage a.source.X.toSchPseudofunctor)).mp (locGen.coversTop R_et)
    obtain ⟨Z, fZ, hfZ_T, yZ, hyZ⟩ := hTcov.2 (schemePoint R r)
    have hfZ : Sieve.ofObjects locGen.X R_et fZ := hTcov_le Z fZ hfZ_T
    obtain ⟨iZ, ⟨gZ⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hfZ
    obtain ⟨U_Z, a_Z, ha_Z⟩ := Z.V.property.exists_etaleAtlas
    let πZ : EtalePresentation Z.V.obj := ⟨U_Z, a_Z, ha_Z⟩
    obtain ⟨r₁, hr₁_pt⟩ :=
      HodgeAtoms.Stack.etaleAtlas_points_surjective πZ.a πZ.isEtaleAtlas yZ
    have hr₁_pt' : Points.map πZ.a (schemePoint πZ.U r₁) = yZ := by
      simpa using hr₁_pt
    let h₁ : πZ.U ⟶ R := yoneda.preimage (πZ.a ≫ (EtaleSiteHom.φ fZ).hom)
    have hh₁_eq : yoneda.map h₁ = πZ.a ≫ (EtaleSiteHom.φ fZ).hom := yoneda.map_preimage _
    have hh₁_etale : Etale h₁ := by
      rw [HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff R πZ.U h₁]
      have h1 : IsEtaleSpaceHom (ObjectProperty.homMk πZ.a : AlgSpace.ofScheme.obj πZ.U ⟶ Z.V) :=
        HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πZ.isEtaleAtlas
      have h2 : IsEtaleSpaceHom (EtaleSiteHom.φ fZ) :=
        HodgeAtoms.Stack.etaleSiteHom_isEtale a.source.X a.sourceWhole.isDeligneMumford fZ
      have hcomp := HodgeAtoms.Stack.isEtaleSpaceHom_comp _ _ h1 h2
      have heq : AlgSpace.ofScheme.map h₁ =
          (ObjectProperty.homMk πZ.a : AlgSpace.ofScheme.obj πZ.U ⟶ Z.V) ≫ EtaleSiteHom.φ fZ := by
        apply ObjectProperty.hom_ext
        exact hh₁_eq
      rw [heq]
      exact hcomp
    have hh₁_r₁ : h₁ r₁ = r := by
      apply hschemePoint_inj
      have h1 : Points.map (yoneda.map h₁) (schemePoint πZ.U r₁) = schemePoint R (h₁ r₁) := by
        simp only [schemePoint, Points.map_mk]
        refine Points.sound ⟨Spec (πZ.U.residueField r₁),
          ⟨πZ.U.residueField r₁, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, Spec.map (h₁.residueFieldMap r₁), ?_⟩
        exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField h₁ r₁).symm
      rw [← h1, hh₁_eq]
      exact (HodgeAtoms.Stack.pointsMap_comp πZ.a (EtaleSiteHom.φ fZ).hom
        (schemePoint πZ.U r₁)).trans (by rw [hr₁_pt', hyZ])
    have : Etale h₁ := hh₁_etale
    have : IsLocallyNoetherian πZ.U := LocallyOfFiniteType.isLocallyNoetherian (h₁ ≫ a₁)
    have hnorm_πZ : IsNormalScheme πZ.U := a.normal_etale_chart πZ.U
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (h₁ ≫ a₁))).vcomp c₁.etale.p)
      (HodgeAtoms.Stack.compositionRepresentableEtale _ c₁.etale.p
        ((isEtaleSpaceHom_iff _).1 ((HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff c₁.etale.U πZ.U (h₁ ≫ a₁)).mp inferInstance))
        c₁.etale.hp)
    have hT_props := irreducible_component_open_integral πZ.U
      (fun x => ⟨hnorm_πZ.isDomain_stalk x, hnorm_πZ.isIntegrallyClosed_stalk x⟩)
      (irreducibleComponent r₁) (irreducibleComponent_mem_irreducibleComponents r₁)
    let V_T : πZ.U.Opens := ⟨irreducibleComponent r₁, hT_props.1⟩
    let R' : Scheme.{u} := V_T.toScheme
    let j_T : R' ⟶ πZ.U := V_T.ι
    let r' : R' := ⟨r₁, mem_irreducibleComponent⟩
    have : IsLocallyNoetherian R' := inferInstance
    have hnorm_R' : IsNormalScheme R' := IsNormalScheme.opens V_T
    have hR'_red : AlgebraicGeometry.IsReduced R' := by
      have : ∀ x : R', _root_.IsReduced (R'.presheaf.stalk x) := fun x => by
        have := hnorm_R'.isDomain_stalk x; infer_instance
      exact isReduced_of_isReduced_stalk R'
    have hR'_irr : IrreducibleSpace R' := by
      have hirr : IsIrreducible (irreducibleComponent r₁) := isIrreducible_irreducibleComponent
      have hemb : Topology.IsOpenEmbedding (j_T : R' → πZ.U) :=
        V_T.isOpen.isOpenEmbedding_subtypeVal
      have hpre : IsPreirreducible (Set.univ : Set R') := by
        intro U₁ U₂ hU₁ hU₂ hne₁ hne₂
        have h1 : IsOpen (j_T '' U₁) := hemb.isOpenMap U₁ hU₁
        have h2 : IsOpen (j_T '' U₂) := hemb.isOpenMap U₂ hU₂
        have hm₁ : (irreducibleComponent r₁ ∩ j_T '' U₁).Nonempty := by
          obtain ⟨x, -, hx⟩ := hne₁
          exact ⟨j_T x, x.2, ⟨x, hx, rfl⟩⟩
        have hm₂ : (irreducibleComponent r₁ ∩ j_T '' U₂).Nonempty := by
          obtain ⟨x, -, hx⟩ := hne₂
          exact ⟨j_T x, x.2, ⟨x, hx, rfl⟩⟩
        obtain ⟨y, -, ⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩ :=
          hirr.isPreirreducible (j_T '' U₁) (j_T '' U₂) h1 h2 hm₁ hm₂
        have hx12 : x₁ = x₂ := hemb.injective (hy₁.trans hy₂.symm)
        exact ⟨x₁, trivial, hx₁, hx12 ▸ hx₂⟩
      exact { toPreirreducibleSpace := ⟨hpre⟩, toNonempty := ⟨r'⟩ }
    have hR'_int : AlgebraicGeometry.IsIntegral R' := isIntegral_of_irreducibleSpace_of_isReduced R'
    let a₁' : R' ⟶ c₁.etale.U := j_T ≫ h₁ ≫ a₁
    let a₂' : R' ⟶ c₂.etale.U := j_T ≫ h₁ ≫ a₂
    have ha₁' : Etale a₁' := inferInstance
    have ha₂' : Etale a₂' := inferInstance
    have hr₁' : a₁' r' = c₁.etale.u := by
      change a₁ (h₁ (j_T r')) = c₁.etale.u
      have : j_T r' = r₁ := rfl
      rw [this, hh₁_r₁, hr₁]
    have hr₂' : a₂' r' = c₂.etale.u := by
      change a₂ (h₁ (j_T r')) = c₂.etale.u
      have : j_T r' = r₁ := rfl
      rw [this, hh₁_r₁, hr₂]
    let φ_toZ : AlgSpace.ofScheme.obj R' ⟶ Z.V := ObjectProperty.homMk (yoneda.map j_T ≫ πZ.a)
    have hφ_toZ_etale : IsEtaleSpaceHom φ_toZ := by
      have h1 : IsEtaleSpaceHom (AlgSpace.ofScheme.map j_T) :=
        (HodgeAtoms.Stack.schemeYoneda_morphism_isEtale_iff πZ.U R' j_T).mp inferInstance
      have h2 : IsEtaleSpaceHom (ObjectProperty.homMk πZ.a : AlgSpace.ofScheme.obj πZ.U ⟶ Z.V) :=
        HodgeAtoms.Stack.isEtaleSpaceHom_of_etaleAtlas _ πZ.isEtaleAtlas
      exact HodgeAtoms.Stack.isEtaleSpaceHom_comp _ _ h1 h2
    let q_R' : StackInGroupoids.Hom (schemeStack R') a.source.X :=
      (HodgeAtoms.Stack.ofPresheafHom φ_toZ.hom).vcomp Z.v
    have hq_R' : IsRepresentableWith (HoldsViaSome @Etale) q_R' :=
      HodgeAtoms.Stack.compositionRepresentableEtale _ Z.v ((isEtaleSpaceHom_iff _).1 hφ_toZ_etale) Z.isEtale
    let R'_et : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj R', q_R', hq_R'⟩
    let toZ : R'_et ⟶ Z :=
      ⟨φ_toZ, @Iso.refl ((ofAlgSpace R'_et.V).toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory R'_et.v⟩
    let toTriv : R'_et ⟶ locGen.X iZ := toZ ≫ gZ
    let eM : _root_.SheafOfModules.unit ((structureSheaf a.source.X.toSchPseudofunctor).over R'_et) ≅
        M.over R'_et :=
      (TauCeti.SheafOfModules.freePUnitIsoUnit
          ((structureSheaf a.source.X.toSchPseudofunctor).over R'_et)).symm ≪≫
        (TauCeti.SheafOfModules.overMapFreePUnitIso
          (R := structureSheaf a.source.X.toSchPseudofunctor) toTriv).symm ≪≫
        (_root_.SheafOfModules.overMap (structureSheaf a.source.X.toSchPseudofunctor) toTriv).mapIso
          (hlocInv.trivializationIso iZ) ≪≫
        (_root_.SheafOfModules.overFunctorMap (structureSheaf a.source.X.toSchPseudofunctor) toTriv).app M
    -- Build site morphisms `k₁ : R'_et ⟶ U₁_et` (over `a₁'`) and `k₂ : R'_et ⟶ U₂_et` (over `a₂'`).
    have modToIso : ∀ {F : SchPseudofunctor.{u}} {f g : F.StrongTrans a.source.X.toSchPseudofunctor}
        (m : Pseudofunctor.StrongTrans.Modification f g),
        @Iso (F.StrongTrans a.source.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory f g := by
      intro F f g m
      refine Pseudofunctor.StrongTrans.isoMk (η := f) (θ := g)
        (fun T => ?_) (fun u => ?_)
      · refine Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => @asIso _ _ _ _ ((m.app T).toNatTrans.app x)
            ((a.source.X.isGroupoid T.as.unop).all_isIso _))
          (fun h => (m.app T).toNatTrans.naturality h))
      · exact m.naturality u
    obtain ⟨m₁⟩ := hm₁
    obtain ⟨m₂⟩ := hm₂
    let U₁_et : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj c₁.etale.U, c₁.etale.p, c₁.etale.hp⟩
    let U₂_et : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj c₂.etale.U, c₂.etale.p, c₂.etale.hp⟩
    let toU₁_R : R_et ⟶ U₁_et :=
      ⟨AlgSpace.ofScheme.map a₁,
        @Iso.refl ((ofAlgSpace R_et.V).toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory R_et.v⟩
    let toU₂_R : R_et ⟶ U₂_et :=
      ⟨AlgSpace.ofScheme.map a₂,
        @Iso.trans ((ofAlgSpace R_et.V).toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory _ _ _
          (@Iso.symm ((ofAlgSpace R_et.V).toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory _ _ (modToIso m₁))
          (modToIso m₂)⟩
    let k₁ : R'_et ⟶ U₁_et := toZ ≫ fZ ≫ toU₁_R
    let k₂ : R'_et ⟶ U₂_et := toZ ≫ fZ ≫ toU₂_R
    have hk₁_φ : EtaleSiteHom.φ k₁ = AlgSpace.ofScheme.map a₁' := by
      apply ObjectProperty.hom_ext
      change (yoneda.map j_T ≫ πZ.a) ≫ (EtaleSiteHom.φ fZ).hom ≫ yoneda.map a₁ =
        yoneda.map (j_T ≫ h₁ ≫ a₁)
      erw [Functor.map_comp, Functor.map_comp, hh₁_eq, Category.assoc]
    have hk₂_φ : EtaleSiteHom.φ k₂ = AlgSpace.ofScheme.map a₂' := by
      apply ObjectProperty.hom_ext
      change (yoneda.map j_T ≫ πZ.a) ≫ (EtaleSiteHom.φ fZ).hom ≫ yoneda.map a₂ =
        yoneda.map (j_T ≫ h₁ ≫ a₂)
      erw [Functor.map_comp, Functor.map_comp, hh₁_eq, Category.assoc]
    -- Step 4: Pull back both local trivialization generators along `k₁, k₂` to units at `r'`.
    obtain ⟨w₁, hw₁_unit, hw₁_eq⟩ := chart_local_basis_pullback_isUnit a.source.X
      a.sourceWhole.isDeligneMumford M R' q_R' hq_R' r' eM c₁.etale.U c₁.etale.p c₁.etale.hp
      (a.normal_etale_chart c₁.etale.U c₁.etale.p c₁.etale.hp)
      c₁.triv.Mchart c₁.triv.hMchart c₁.etale.u hc₁ V₁ hu₁ t₁ a₁' hr₁' k₁ hk₁_φ
    obtain ⟨w₂, hw₂_unit, hw₂_eq⟩ := chart_local_basis_pullback_isUnit a.source.X
      a.sourceWhole.isDeligneMumford M R' q_R' hq_R' r' eM c₂.etale.U c₂.etale.p c₂.etale.hp
      (a.normal_etale_chart c₂.etale.U c₂.etale.p c₂.etale.hp)
      c₂.triv.Mchart c₂.triv.hMchart c₂.etale.u hc₂ V₂ hu₂ t₂ a₂' hr₂' k₂ hk₂_φ
    -- Step 5: Compare the two rational section representatives on a nonempty open `W_R' ⊆ R'`,
    -- pass to `R'.functionField`, cancel the units `w₁, w₂` at `r'`, and conclude via `hord_etale`.
    have hrel : rationalSectionGermRelation a.source.X M c₁.triv.sRep c₂.triv.sRep :=
      rationalSectionGermRelation_of_eqvGen a.source.X M
        (HodgeAtoms.Stack.rationalSection.mk_eq_mk.mp (c₁.triv.sRep_eq.trans c₂.triv.sRep_eq.symm))
    obtain ⟨B_s, hBA, hB_eq⟩ := hrel
    let W₁ : c₁.etale.U.Opens := V₁ ⊓ c₁.triv.O
    let W₂ : c₂.etale.U.Opens := V₂ ⊓ c₂.triv.O
    have hW₁_ne_set : (W₁ : Set c₁.etale.U).Nonempty :=
      (c₁.triv.hDense.inter_open_nonempty V₁ V₁.isOpen ⟨c₁.etale.u, hu₁⟩).imp fun _ h => ⟨h.1, h.2⟩
    have hW₂_ne_set : (W₂ : Set c₂.etale.U).Nonempty :=
      (c₂.triv.hDense.inter_open_nonempty V₂ V₂.isOpen ⟨c₂.etale.u, hu₂⟩).imp fun _ h => ⟨h.1, h.2⟩
    have hW₁_ne : Nonempty W₁ := by obtain ⟨x, hx⟩ := hW₁_ne_set; exact ⟨⟨x, hx⟩⟩
    have hW₂_ne : Nonempty W₂ := by obtain ⟨x, hx⟩ := hW₂_ne_set; exact ⟨⟨x, hx⟩⟩
    obtain ⟨u₁, hu₁_smul, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
      c₁.triv.Mchart t₁ c₁.triv.e (homOfLE inf_le_left) (homOfLE inf_le_right)
    obtain ⟨u₂, hu₂_smul, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
      c₂.triv.Mchart t₂ c₂.triv.e (homOfLE inf_le_left) (homOfLE inf_le_right)
    have hrat_apply : ∀ {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (M : X.Modules) {U V : X.Opens}
        (e : _root_.SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U)
        (hU : Dense (U : Set X)) [Nonempty V] [Nonempty (V ⊓ U : X.Opens)] (s : Γ(M, V)),
        Scheme.Modules.rationalFunction M e hU V s =
          X.germToFunctionField (V ⊓ U) (Scheme.Modules.trivializationCoordinate M e
            (homOfLE (inf_le_right : V ⊓ U ≤ U))
            (M.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)) := by
      intro X _ M U V e hU _ _ s
      exact AlgebraicGeometry.Scheme.Modules.rationalFunction_apply M e hU V s
    have hg₁_eq : (Scheme.Modules.trivializationGeneratorRationalUnit c₁.triv.Mchart c₁.triv.e c₁.triv.hDense t₁ :
        c₁.etale.U.functionField) = c₁.etale.U.germToFunctionField W₁ (u₁ : Γ(c₁.etale.U, W₁)) := by
      rw [Scheme.Modules.coe_trivializationGeneratorRationalUnit, hrat_apply, hu₁_smul,
        LinearEquiv.map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
        smul_eq_mul, mul_one]
    have hg₂_eq : (Scheme.Modules.trivializationGeneratorRationalUnit c₂.triv.Mchart c₂.triv.e c₂.triv.hDense t₂ :
        c₂.etale.U.functionField) = c₂.etale.U.germToFunctionField W₂ (u₂ : Γ(c₂.etale.U, W₂)) := by
      rw [Scheme.Modules.coe_trivializationGeneratorRationalUnit, hrat_apply, hu₂_smul,
        LinearEquiv.map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
        smul_eq_mul, mul_one]
    -- Pull `B_s` back to a dense open `U_Bs ⊆ c₁.etale.U` via `c₁.etale.fPts` and `isHomeomorph_stackPointsOfScheme_id`.
    let : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology a.source.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack c₁.etale.U)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack c₁.etale.U)
    let φ₁ : c₁.etale.U → dmFiniteTypeProperStacks.points (schemeStack c₁.etale.U) :=
      StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack c₁.etale.U).toSchPseudofunctor)
    have hhomeo₁ : IsHomeomorph φ₁ := HodgeAtoms.Stack.isHomeomorph_stackPointsOfScheme_id c₁.etale.U
    have hpre_open : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack c₁.etale.U))
        (c₁.etale.fPts ⁻¹' B_s.1) := c₁.etale.hfPts.isOpen_preimage B_s.1 B_s.2.1
    have hpre_dense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack c₁.etale.U))
        (c₁.etale.fPts ⁻¹' B_s.1) := c₁.etale.hPullDense B_s.1 B_s.2.1 B_s.2.2
    let U_Bs : c₁.etale.U.Opens := ⟨φ₁ ⁻¹' (c₁.etale.fPts ⁻¹' B_s.1), hhomeo₁.continuous.isOpen_preimage _ hpre_open⟩
    have hU_Bs_dense : Dense (U_Bs : Set c₁.etale.U) := by
      rw [dense_iff_inter_open]
      intro U' hU' hU'_ne
      have himg_open : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack c₁.etale.U))
          (φ₁ '' U') := hhomeo₁.isOpenMap U' hU'
      have himg_ne : (φ₁ '' U').Nonempty := hU'_ne.image φ₁
      obtain ⟨y, ⟨x, hxU', rfl⟩, hy1⟩ :=
        @Dense.inter_open_nonempty _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack c₁.etale.U))
          _ hpre_dense _ himg_open himg_ne
      exact ⟨x, hxU', hy1⟩
    let W_R' : R'.Opens := (a₁' ⁻¹ᵁ (W₁ ⊓ U_Bs)) ⊓ (a₂' ⁻¹ᵁ W₂)
    have hW_R'_ne : Nonempty W_R' := by
      have h1 : ((W₁ ⊓ U_Bs : c₁.etale.U.Opens) : Set c₁.etale.U).Nonempty :=
        hU_Bs_dense.inter_open_nonempty W₁ W₁.isOpen hW₁_ne_set
      have : UniversallyOpen a₁' := UniversallyOpen.of_flat a₁'
      have : UniversallyOpen a₂' := UniversallyOpen.of_flat a₂'
      have ha₁'_pre_ne : ((a₁' ⁻¹ᵁ (W₁ ⊓ U_Bs) : R'.Opens) : Set R').Nonempty := by
        have himg_open : IsOpen (a₁' '' Set.univ) := a₁'.isOpenMap _ isOpen_univ
        have himg_ne : (a₁' '' Set.univ).Nonempty := ⟨a₁' r', r', trivial, rfl⟩
        obtain ⟨y, -, hy1, ⟨x, -, rfl⟩⟩ :=
          PreirreducibleSpace.isPreirreducible_univ (W₁ ⊓ U_Bs : c₁.etale.U.Opens) (a₁' '' Set.univ)
            (W₁ ⊓ U_Bs).isOpen himg_open
            (by obtain ⟨z, hz⟩ := h1; exact ⟨z, trivial, hz⟩)
            (by obtain ⟨z, hz⟩ := himg_ne; exact ⟨z, trivial, hz⟩)
        exact ⟨x, hy1⟩
      have ha₂'_pre_ne : ((a₂' ⁻¹ᵁ W₂ : R'.Opens) : Set R').Nonempty := by
        have himg_open : IsOpen (a₂' '' Set.univ) := a₂'.isOpenMap _ isOpen_univ
        have himg_ne : (a₂' '' Set.univ).Nonempty := ⟨a₂' r', r', trivial, rfl⟩
        obtain ⟨y, -, hy2, ⟨x, -, rfl⟩⟩ :=
          PreirreducibleSpace.isPreirreducible_univ W₂ (a₂' '' Set.univ)
            W₂.isOpen himg_open
            (by obtain ⟨z, hz⟩ := hW₂_ne_set; exact ⟨z, trivial, hz⟩)
            (by obtain ⟨z, hz⟩ := himg_ne; exact ⟨z, trivial, hz⟩)
        exact ⟨x, hy2⟩
      obtain ⟨x, -, hx1, hx2⟩ :=
        PreirreducibleSpace.isPreirreducible_univ
          ((a₁' ⁻¹ᵁ (W₁ ⊓ U_Bs) : R'.Opens) : Set R') ((a₂' ⁻¹ᵁ W₂ : R'.Opens) : Set R')
          (a₁' ⁻¹ᵁ (W₁ ⊓ U_Bs)).isOpen (a₂' ⁻¹ᵁ W₂).isOpen
          (by obtain ⟨z, hz⟩ := ha₁'_pre_ne; exact ⟨z, trivial, hz⟩)
          (by obtain ⟨z, hz⟩ := ha₂'_pre_ne; exact ⟨z, trivial, hz⟩)
      exact ⟨⟨x, hx1, hx2⟩⟩
    have hW_R'_W₁ : W_R' ≤ a₁' ⁻¹ᵁ W₁ := fun _ hx => hx.1.1
    have hW_R'_W₂ : W_R' ≤ a₂' ⁻¹ᵁ W₂ := fun _ hx => hx.2
    have hW_R'_O₁ : W_R' ≤ a₁' ⁻¹ᵁ c₁.triv.O := fun _ hx => hx.1.1.2
    have hW_R'_O₂ : W_R' ≤ a₂' ⁻¹ᵁ c₂.triv.O := fun _ hx => hx.2.2
    -- Show `zariskiRestrictionObj _ R' q_R' hq_R' W_R'` lies over `B_s`.
    let Z_WR' := zariskiRestrictionObj a.source.X.toSchPseudofunctor R' q_R' hq_R' W_R'
    have hZ_WR'_Bs : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Z_WR'.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) Z_WR'.v) t ∈ B_s.1 := by
      intro T g t
      let h_g : T ⟶ W_R'.toScheme := yoneda.preimage g.hom
      have hh_g : yoneda.map h_g = g.hom := yoneda.map_preimage _
      let x_R' : R' := W_R'.ι (h_g t)
      have hx_UBs : a₁' x_R' ∈ U_Bs := (h_g t).2.1.2
      have hpt_eq : dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) Z_WR'.v) t =
          c₁.etale.fPts (φ₁ (a₁' x_R')) := by
        have hf1 : c₁.etale.fPts (φ₁ (a₁' x_R')) =
            StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp
              (Pseudofunctor.StrongTrans.id (schemeStack c₁.etale.U).toSchPseudofunctor) c₁.etale.p) (a₁' x_R') :=
          c₁.etale.hfPtsEq c₁.etale.U (Pseudofunctor.StrongTrans.id (schemeStack c₁.etale.U).toSchPseudofunctor) (a₁' x_R')
        rw [hf1]
        change Quot.mk _ _ = Quot.mk _ _
        refine Quot.sound ⟨Spec (T.residueField t),
          ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, Spec.map ((h_g ≫ W_R'.ι ≫ a₁').residueFieldMap t), ⟨?_⟩⟩
        have hres_comm : Spec.map ((h_g ≫ W_R'.ι ≫ a₁').residueFieldMap t) ≫
            c₁.etale.U.fromSpecResidueField (a₁' x_R') =
            T.fromSpecResidueField t ≫ h_g ≫ W_R'.ι ≫ a₁' :=
          Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (h_g ≫ W_R'.ι ≫ a₁') t
        let L := Spec (T.residueField t)
        let f_T : L ⟶ T := T.fromSpecResidueField t
        -- Use `k₁.α` at `L` on `f_T ≫ h_g ≫ W_R'.ι : L ⟶ R'` to connect `q_R'` and `c₁.etale.p ∘ a₁'`.
        have hstep1 : (a.source.X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
            ((a.source.X.toSchPseudofunctor.map f_T.op.toLoc).toFunctor.obj
              ((((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp Z_WR'.v).app
                ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ≅
            (q_R'.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (f_T ≫ h_g ≫ W_R'.ι))) := by
          refine (Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapId ⟨op L⟩)).app _ ≪≫ ?_
          have hnat_Z := (Cat.Hom.toNatIso (((HodgeAtoms.Stack.ofPresheafHom
            g.hom).vcomp Z_WR'.v).naturality f_T.op.toLoc)).symm.app (ULift.up (Discrete.mk (𝟙 T)))
          refine hnat_Z ≪≫ (q_R'.app ⟨op L⟩).toFunctor.mapIso (eqToIso ?_)
          change ULift.up.{u + 1} (Discrete.mk ((g.hom.app (op L) (f_T ≫ 𝟙 T)) ≫ W_R'.ι)) =
            ULift.up.{u + 1} (Discrete.mk (f_T ≫ h_g ≫ W_R'.ι))
          congr 1; congr 1
          rw [← hh_g]
          change ((f_T ≫ 𝟙 T) ≫ h_g) ≫ W_R'.ι = f_T ≫ h_g ≫ W_R'.ι
          rw [Category.comp_id, Category.assoc]
        have hstep2 : (q_R'.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (f_T ≫ h_g ≫ W_R'.ι))) ≅
            (c₁.etale.p.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (f_T ≫ h_g ≫ W_R'.ι ≫ a₁'))) := by
          refine k₁.α (op L) (f_T ≫ h_g ≫ W_R'.ι) ≪≫ (c₁.etale.p.app ⟨op L⟩).toFunctor.mapIso (eqToIso ?_)
          congr 1; congr 1
          rw [hk₁_φ]
          change (f_T ≫ h_g ≫ W_R'.ι) ≫ a₁' = f_T ≫ h_g ≫ W_R'.ι ≫ a₁'
          simp only [Category.assoc]
        have hstep3 : (c₁.etale.p.app ⟨op L⟩).toFunctor.obj
              (ULift.up (Discrete.mk (f_T ≫ h_g ≫ W_R'.ι ≫ a₁'))) ≅
            (a.source.X.toSchPseudofunctor.map
              (Spec.map ((h_g ≫ W_R'.ι ≫ a₁').residueFieldMap t)).op.toLoc).toFunctor.obj
              ((a.source.X.toSchPseudofunctor.map (c₁.etale.U.fromSpecResidueField (a₁' x_R')).op.toLoc).toFunctor.obj
                ((((Pseudofunctor.StrongTrans.id (schemeStack c₁.etale.U).toSchPseudofunctor).vcomp c₁.etale.p).app
                  ⟨op c₁.etale.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 c₁.etale.U))))) := by
          let jL := Spec.map ((h_g ≫ W_R'.ι ≫ a₁').residueFieldMap t)
          let fU := c₁.etale.U.fromSpecResidueField (a₁' x_R')
          have hnat_c := (Cat.Hom.toNatIso (c₁.etale.p.naturality (jL ≫ fU).op.toLoc)).app
            (ULift.up (Discrete.mk (𝟙 c₁.etale.U)))
          have hcomp_c := (Cat.Hom.toNatIso
            (a.source.X.toSchPseudofunctor.mapComp fU.op.toLoc jL.op.toLoc)).app
              ((c₁.etale.p.app ⟨op c₁.etale.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 c₁.etale.U))))
          refine (c₁.etale.p.app ⟨op L⟩).toFunctor.mapIso (eqToIso ?_) ≪≫ hnat_c ≪≫ hcomp_c
          congr 1; congr 1
          change f_T ≫ h_g ≫ W_R'.ι ≫ a₁' = (jL ≫ fU) ≫ 𝟙 c₁.etale.U
          rw [Category.comp_id, hres_comm]
        exact hstep1 ≪≫ hstep2 ≪≫ hstep3
      rw [hpt_eq]
      exact hx_UBs
    have hZ_WR'_s1 : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Z_WR'.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) Z_WR'.v) t ∈ c₁.triv.sRep.1.1 :=
      fun T g t => (hBA (hZ_WR'_Bs T g t)).1
    have hZ_WR'_s2 : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Z_WR'.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) Z_WR'.v) t ∈ c₂.triv.sRep.1.1 :=
      fun T g t => (hBA (hZ_WR'_Bs T g t)).2
    let : Category (denseOpenEtaleSubcategory a.source.X c₁.triv.sRep.1) :=
      ObjectProperty.FullSubcategory.category _
    let : Category (denseOpenEtaleSubcategory a.source.X c₂.triv.sRep.1) :=
      ObjectProperty.FullSubcategory.category _
    let : Category (denseOpenEtaleSubcategory a.source.X B_s) :=
      ObjectProperty.FullSubcategory.category _
    let σ_R' : M.val.obj (op Z_WR') := c₁.triv.sRep.2.1 (op ⟨Z_WR', hZ_WR'_s1⟩)
    have hσ_agree : c₂.triv.sRep.2.1 (op ⟨Z_WR', hZ_WR'_s2⟩) = σ_R' :=
      (hB_eq (op ⟨Z_WR', hZ_WR'_Bs⟩)).symm
    have hσ_1 : M.val.map (chartSitePull k₁ a₁' hk₁_φ W_R' c₁.triv.O hW_R'_O₁).op
        (c₁.triv.hMchart.hom.app (op c₁.triv.O) (ULift.up (Scheme.Modules.trivializationGenerator c₁.triv.Mchart c₁.triv.e))) =
        σ_R' := by
      rw [c₁.triv.hGenerator]
      let f1 : (⟨Z_WR', hZ_WR'_s1⟩ : denseOpenEtaleSubcategory a.source.X c₁.triv.sRep.1) ⟶
          ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c₁.etale.U c₁.etale.p c₁.etale.hp c₁.triv.O, c₁.triv.hChartMem⟩ :=
        ObjectProperty.homMk (chartSitePull k₁ a₁' hk₁_φ W_R' c₁.triv.O hW_R'_O₁)
      exact c₁.triv.sRep.2.2 f1.op
    have hσ_2 : M.val.map (chartSitePull k₂ a₂' hk₂_φ W_R' c₂.triv.O hW_R'_O₂).op
        (c₂.triv.hMchart.hom.app (op c₂.triv.O) (ULift.up (Scheme.Modules.trivializationGenerator c₂.triv.Mchart c₂.triv.e))) =
        σ_R' := by
      rw [c₂.triv.hGenerator, ← hσ_agree]
      let f2 : (⟨Z_WR', hZ_WR'_s2⟩ : denseOpenEtaleSubcategory a.source.X c₂.triv.sRep.1) ⟶
          ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c₂.etale.U c₂.etale.p c₂.etale.hp c₂.triv.O, c₂.triv.hChartMem⟩ :=
        ObjectProperty.homMk (chartSitePull k₂ a₂' hk₂_φ W_R' c₂.triv.O hW_R'_O₂)
      exact c₂.triv.sRep.2.2 f2.op
    obtain ⟨σ_sec, hσ_sec⟩ :=
      (chartRingHom_bijective a.source.X a.sourceWhole.isDeligneMumford R' q_R' hq_R' W_R').2
        (eM.inv.val.app (op (Over.mk (chartInclSite a.source.X.toSchPseudofunctor R' q_R' hq_R' W_R')))
          σ_R')
    have heq₁ := chart_pullback_equation a.source.X.toSchPseudofunctor M R' q_R' hq_R'
      eM c₁.etale.U c₁.etale.p c₁.etale.hp c₁.triv.Mchart c₁.triv.hMchart c₁.triv.O V₁ c₁.triv.e t₁ u₁ hu₁_smul a₁' k₁ hk₁_φ w₁ hw₁_eq
      W_R' hW_R'_W₁ σ_R' hσ_1 σ_sec hσ_sec
    have heq₂ := chart_pullback_equation a.source.X.toSchPseudofunctor M R' q_R' hq_R'
      eM c₂.etale.U c₂.etale.p c₂.etale.hp c₂.triv.Mchart c₂.triv.hMchart c₂.triv.O V₂ c₂.triv.e t₂ u₂ hu₂_smul a₂' k₂ hk₂_φ w₂ hw₂_eq
      W_R' hW_R'_W₂ σ_R' hσ_2 σ_sec hσ_sec
    -- Pass both equations to `R'.functionField`, compute `R'.ord _ r'`, and conclude via `hord_etale`.
    have : IsDominant a₁' := hdom_etale a₁'
    have : IsDominant a₂' := hdom_etale a₂'
    have : Nonempty (a₁' ⁻¹ᵁ V₁ : R'.Opens) := ⟨⟨r', by simpa [hr₁'] using hu₁⟩⟩
    have : Nonempty (a₂' ⁻¹ᵁ V₂ : R'.Opens) := ⟨⟨r', by simpa [hr₂'] using hu₂⟩⟩
    have hK₁ : (AlgebraicGeometry.Scheme.Hom.functionFieldMap a₁').hom
          ((Scheme.Modules.trivializationGeneratorRationalUnit c₁.triv.Mchart c₁.triv.e c₁.triv.hDense t₁ :
            c₁.etale.U.functionField)) * R'.germToFunctionField W_R' σ_sec =
        R'.germToFunctionField (a₁' ⁻¹ᵁ V₁) w₁ := by
      have hmap := congrArg (R'.germToFunctionField W_R') heq₁
      rw [map_mul] at hmap
      have hleft : R'.germToFunctionField W_R' (a₁'.appLE W₁ W_R' hW_R'_W₁ (u₁ : Γ(c₁.etale.U, W₁))) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap a₁').hom (c₁.etale.U.germToFunctionField W₁ (u₁ : Γ(c₁.etale.U, W₁))) := by
        have hcomp := ConcreteCategory.congr_hom (a₁'.germToFunctionField_functionFieldMap W₁) (u₁ : Γ(c₁.etale.U, W₁))
        change (AlgebraicGeometry.Scheme.Hom.functionFieldMap a₁').hom (c₁.etale.U.germToFunctionField W₁ (u₁ : Γ(c₁.etale.U, W₁))) =
          R'.germToFunctionField (a₁' ⁻¹ᵁ W₁) (a₁'.app W₁ (u₁ : Γ(c₁.etale.U, W₁))) at hcomp
        rw [hcomp]
        exact R'.presheaf.germ_res_apply (homOfLE hW_R'_W₁) (genericPoint R')
          (Scheme.genericPoint_mem W_R') (a₁'.app W₁ (u₁ : Γ(c₁.etale.U, W₁)))
      have hright : R'.germToFunctionField W_R'
            (R'.presheaf.map (homOfLE (le_trans hW_R'_W₁ (fun _ hx => hx.1))).op w₁) =
          R'.germToFunctionField (a₁' ⁻¹ᵁ V₁) w₁ :=
        R'.presheaf.germ_res_apply (homOfLE (le_trans hW_R'_W₁ (fun _ hx => hx.1)))
          (genericPoint R') (Scheme.genericPoint_mem W_R') w₁
      rw [hg₁_eq, ← hleft, ← hright]
      exact hmap
    have hK₂ : (AlgebraicGeometry.Scheme.Hom.functionFieldMap a₂').hom
          ((Scheme.Modules.trivializationGeneratorRationalUnit c₂.triv.Mchart c₂.triv.e c₂.triv.hDense t₂ :
            c₂.etale.U.functionField)) * R'.germToFunctionField W_R' σ_sec =
        R'.germToFunctionField (a₂' ⁻¹ᵁ V₂) w₂ := by
      have hmap := congrArg (R'.germToFunctionField W_R') heq₂
      rw [map_mul] at hmap
      have hleft : R'.germToFunctionField W_R' (a₂'.appLE W₂ W_R' hW_R'_W₂ (u₂ : Γ(c₂.etale.U, W₂))) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap a₂').hom (c₂.etale.U.germToFunctionField W₂ (u₂ : Γ(c₂.etale.U, W₂))) := by
        have hcomp := ConcreteCategory.congr_hom (a₂'.germToFunctionField_functionFieldMap W₂) (u₂ : Γ(c₂.etale.U, W₂))
        change (AlgebraicGeometry.Scheme.Hom.functionFieldMap a₂').hom (c₂.etale.U.germToFunctionField W₂ (u₂ : Γ(c₂.etale.U, W₂))) =
          R'.germToFunctionField (a₂' ⁻¹ᵁ W₂) (a₂'.app W₂ (u₂ : Γ(c₂.etale.U, W₂))) at hcomp
        rw [hcomp]
        exact R'.presheaf.germ_res_apply (homOfLE hW_R'_W₂) (genericPoint R')
          (Scheme.genericPoint_mem W_R') (a₂'.app W₂ (u₂ : Γ(c₂.etale.U, W₂)))
      have hright : R'.germToFunctionField W_R'
            (R'.presheaf.map (homOfLE (le_trans hW_R'_W₂ (fun _ hx => hx.1))).op w₂) =
          R'.germToFunctionField (a₂' ⁻¹ᵁ V₂) w₂ :=
        R'.presheaf.germ_res_apply (homOfLE (le_trans hW_R'_W₂ (fun _ hx => hx.1)))
          (genericPoint R') (Scheme.genericPoint_mem W_R') w₂
      rw [hg₂_eq, ← hleft, ← hright]
      exact hmap
    have hw₁_ne : R'.germToFunctionField (a₁' ⁻¹ᵁ V₁) w₁ ≠ 0 := by
      intro h0
      have hg0 : R'.presheaf.germ (a₁' ⁻¹ᵁ V₁) r' (by simpa [hr₁'] using hu₁) w₁ = 0 := by
        apply IsFractionRing.injective (R'.presheaf.stalk r') R'.functionField
        rw [R'.algebraMap_germ_eq_germToFunctionField (U := a₁' ⁻¹ᵁ V₁) (x := r') _ w₁,
          h0, map_zero]
      exact hw₁_unit.ne_zero hg0
    have hσ_ne : R'.germToFunctionField W_R' σ_sec ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hK₁
      exact hw₁_ne hK₁.symm
    have hg₁_R'_ne : (AlgebraicGeometry.Scheme.Hom.functionFieldMap a₁').hom
        (Scheme.Modules.trivializationGeneratorRationalUnit c₁.triv.Mchart c₁.triv.e c₁.triv.hDense t₁ :
          c₁.etale.U.functionField) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hK₁
      exact hw₁_ne hK₁.symm
    have hg₂_R'_ne : (AlgebraicGeometry.Scheme.Hom.functionFieldMap a₂').hom
        (Scheme.Modules.trivializationGeneratorRationalUnit c₂.triv.Mchart c₂.triv.e c₂.triv.hDense t₂ :
          c₂.etale.U.functionField) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hK₂
      have hw₂_ne : R'.germToFunctionField (a₂' ⁻¹ᵁ V₂) w₂ ≠ 0 := by
        intro h0'
        have hg0 : R'.presheaf.germ (a₂' ⁻¹ᵁ V₂) r' (by simpa [hr₂'] using hu₂) w₂ = 0 := by
          apply IsFractionRing.injective (R'.presheaf.stalk r') R'.functionField
          rw [R'.algebraMap_germ_eq_germToFunctionField (U := a₂' ⁻¹ᵁ V₂) (x := r') _ w₂,
            h0', map_zero]
        exact hw₂_unit.ne_zero hg0
      exact hw₂_ne hK₂.symm
    have hord_w₁ : R'.ord (R'.germToFunctionField (a₁' ⁻¹ᵁ V₁) w₁) r' = 0 :=
      ord_germToFunctionField_eq_zero_of_isUnit_germ (by simpa [hr₁'] using hu₁) w₁ hw₁_unit
    have hord_w₂ : R'.ord (R'.germToFunctionField (a₂' ⁻¹ᵁ V₂) w₂) r' = 0 :=
      ord_germToFunctionField_eq_zero_of_isUnit_germ (by simpa [hr₂'] using hu₂) w₂ hw₂_unit
    have hord_eq1 : R'.ord ((AlgebraicGeometry.Scheme.Hom.functionFieldMap a₁').hom
          (Scheme.Modules.trivializationGeneratorRationalUnit c₁.triv.Mchart c₁.triv.e c₁.triv.hDense t₁ :
            c₁.etale.U.functionField)) r' +
        R'.ord (R'.germToFunctionField W_R' σ_sec) r' = 0 := by
      rw [← Scheme.ord_mul hg₁_R'_ne hσ_ne, hK₁, hord_w₁]
    have hord_eq2 : R'.ord ((AlgebraicGeometry.Scheme.Hom.functionFieldMap a₂').hom
          (Scheme.Modules.trivializationGeneratorRationalUnit c₂.triv.Mchart c₂.triv.e c₂.triv.hDense t₂ :
            c₂.etale.U.functionField)) r' +
        R'.ord (R'.germToFunctionField W_R' σ_sec) r' = 0 := by
      rw [← Scheme.ord_mul hg₂_R'_ne hσ_ne, hK₂, hord_w₂]
    have hord_R' : R'.ord ((AlgebraicGeometry.Scheme.Hom.functionFieldMap a₁').hom
          (Scheme.Modules.trivializationGeneratorRationalUnit c₁.triv.Mchart c₁.triv.e c₁.triv.hDense t₁ :
            c₁.etale.U.functionField)) r' =
        R'.ord ((AlgebraicGeometry.Scheme.Hom.functionFieldMap a₂').hom
          (Scheme.Modules.trivializationGeneratorRationalUnit c₂.triv.Mchart c₂.triv.e c₂.triv.hDense t₂ :
            c₂.etale.U.functionField)) r' := by
      omega
    have hord_c₁ := hord_etale a₁' r'
      (Scheme.Modules.trivializationGeneratorRationalUnit c₁.triv.Mchart c₁.triv.e c₁.triv.hDense t₁)
    have hord_c₂ := hord_etale a₂' r'
      (Scheme.Modules.trivializationGeneratorRationalUnit c₂.triv.Mchart c₂.triv.e c₂.triv.hDense t₂)
    rw [hr₁'] at hord_c₁
    rw [hr₂'] at hord_c₂
    have hord_U : c₁.etale.U.ord (Scheme.Modules.trivializationGeneratorRationalUnit c₁.triv.Mchart c₁.triv.e
          c₁.triv.hDense t₁ : c₁.etale.U.functionField) c₁.etale.u =
        c₂.etale.U.ord (Scheme.Modules.trivializationGeneratorRationalUnit c₂.triv.Mchart c₂.triv.e
          c₂.triv.hDense t₂ : c₂.etale.U.functionField) c₂.etale.u :=
      hord_c₁.symm.trans (hord_R'.trans hord_c₂)
    rw [Units.val_inv_eq_inv_val, Scheme.ord_inv, Units.val_inv_eq_inv_val, Scheme.ord_inv, hord_U]
  · have hc₁ : Order.coheight c₁.etale.u ≠ 1 := by rw [hco₁]; exact hcor
    have hc₂ : Order.coheight c₂.etale.u ≠ 1 := by rw [hco₂]; exact hcor
    simp [Scheme.ord_eq_zero_of_coheight_neq_one hc₁, Scheme.ord_eq_zero_of_coheight_neq_one hc₂]

/-- A frame on the étale slice gives a frame of any invertible Zariski model.
The arrows and scalar maps comparing the two frames work uniformly for all modules. -/
theorem exists_chartFrameComparison
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) :
    let A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U, p, hp⟩
    let Z := zariskiRestrictionObj X.toSchPseudofunctor U p hp
    let R := structureSheaf X.toSchPseudofunctor
    ∃ (j : ∀ V, Z V ⟶ A) (ρ : ∀ V, Γ(U, V) →+* R.obj.obj (op (Z V))),
      ∀ (M : SheafOfModules.{u + 1} R) (N : U.Modules) [SheafOfModules.isInvertible U N]
        (α : uliftModulePresheaf.{u + 1} _ N.val ≅
          ((zariskiRestriction X.toSchPseudofunctor U p hp).obj M).val)
        (e : _root_.SheafOfModules.unit (R.over A) ≅ M.over A),
        ∃ t : _root_.SheafOfModules.free (R := U.ringCatSheaf.over ⊤) PUnit ≅ N.over ⊤,
          ∀ (V : U.Opens) (r : Γ(U, V)),
            (α.hom.app (op V) (ULift.up (r • N.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
              (trivializationGenerator N t))) : M.val.obj (op (Z V))) =
            ρ V r • (show M.val.obj (op (Z V)) from
              e.hom.val.app (op (Over.mk (j V))) (1 : R.obj.obj (op (Z V)))) := by
  intro A Z R
  let j := chartInclSite X.toSchPseudofunctor U p hp
  let ρ := chartRingHom X.toSchPseudofunctor U p hp
  refine ⟨j, ρ, ?_⟩
  intro M N hN α e
  let b (V : U.Opens) : M.val.obj (op (Z V)) :=
    e.hom.val.app (op (Over.mk (j V))) (1 : R.obj.obj (op (Z V)))
  let s : Γ(N, ⊤) := (α.inv.app (op ⊤) (b ⊤)).down
  have hres (V : U.Opens) (r : Γ(U, V)) :
      (α.hom.app (op V) (ULift.up (r • N.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s)) :
        M.val.obj (op (Z V))) = ρ V r • b V := by
    let i : V ⟶ (⊤ : U.Opens) := homOfLE le_top
    let g := zariskiRestrictionMap X.toSchPseudofunctor U p hp i
    have hb : (M.val.map g.op (b ⊤) : M.val.obj (op (Z V))) = b V :=
      unitIso_map_one g (zariskiMap_comp_chartInclSite X.toSchPseudofunctor U p hp i) e
    have hs : (α.hom.app (op ⊤) (ULift.up s) : M.val.obj (op (Z ⊤))) = b ⊤ :=
      zariskiRestriction_hom_inv_apply α ⊤ (b ⊤)
    have h := (zariskiRestriction_hom_naturality α i s).trans
      ((congrArg (fun m : M.val.obj (op (Z ⊤)) =>
        (M.val.map g.op m : M.val.obj (op (Z V)))) hs).trans hb)
    exact (zariskiRestriction_hom_map_smul α V r (N.val.map i.op s)).trans
      (congrArg (fun m : M.val.obj (op (Z V)) => ρ V r • m) h)
  have hnv : ⊤ ≤ N.nonvanishingLocus s := by
    intro x _
    obtain ⟨V, t, hx⟩ := exists_mem_trivialization N x
    let m : M.val.obj (op (Z V)) := α.hom.app (op V) (ULift.up (trivializationGenerator N t))
    obtain ⟨r, hr⟩ := (chartRingHom_bijective X hX U p hp V).2
      (e.inv.val.app (op (Over.mk (j V))) m)
    have hm : m = ρ V r • b V := by
      rw [show ρ V r = _ from hr]
      exact unitIso_smul_one (iA := j V) e m
    have heq : trivializationGenerator N t = r • N.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s :=
      zariskiRestriction_hom_injective α (op V) (hm.trans (hres V r).symm)
    have hmem : x ∈ N.nonvanishingLocus (trivializationGenerator N t) := by
      rwa [nonvanishingLocus_trivializationGenerator]
    rw [heq, nonvanishingLocus_smul, nonvanishingLocus_map] at hmem
    exact hmem.2.2
  obtain ⟨t, ht⟩ := HodgeAtoms.exists_trivialization_generator_eq N s hnv
  refine ⟨t, ?_⟩
  intro V r
  rw [ht]
  exact hres V r

end HodgeAtoms.Stack.IntegralSubstack

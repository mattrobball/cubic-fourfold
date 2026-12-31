module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.birational_open_dense_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso_ne_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.comp_mk
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.representative_compare
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.unit_underlying_heq
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.of_pointwise
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized_preserving_etale
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_local_atlas_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_locally_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_section_pair_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public import StacksFrontier.AlgebraicGeometry.Spaces.AlgebraPullbackChartSectionTranspose
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child2_local_lifting
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
public import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


theorem moduleUnit_underlying_hom_app_heq {X X' : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    let ρ := inducedEtaleRingedToposMorphism φ hX hX'
    let U := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    let US := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    ∀ (P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
      (η : M ⟶ (Sheaf.moduleDirectImage ρ).obj P)
      (u : U.obj M ⟶ ρ.geometric.R.obj (US.obj P)) (hu : HEq u (U.map η))
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : M.val.obj (op V)),
      HEq ((u.hom.app (op V)) x) (((U.map η).hom.app (op V)) x) := by
  intro ρ U US P η u hu V x
  have hP : U.obj ((Sheaf.moduleDirectImage ρ).obj P) = ρ.geometric.R.obj (US.obj P) :=
    Functor.congr_obj (Sheaf.moduleDirectImage_comp_underlying ρ) P
  exact Stacks.CategoryTheory.Sheaf.hom_app_heq rfl hP.symm hu (op V) x

theorem unitEval_heq_of_underlying {X X' : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    let ρ := inducedEtaleRingedToposMorphism φ hX hX'
    let U := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    let US := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
    ∀ (P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
      (η : M ⟶ (Sheaf.moduleDirectImage ρ).obj P)
      (u : U.obj M ⟶ ρ.geometric.R.obj (US.obj P)) (hu : HEq u (U.map η))
      (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (s : (sectionPairPresheaf φ V hX hX').obj (op W)) (x : M.val.obj (op V)),
      HEq (etaleEval φ hX hX' η V W s x)
        ((u.hom.app (op V) x).hom.app (op W) s) := by
  intro ρ U US P η u hu V W s x
  have hx := moduleUnit_underlying_hom_app_heq φ hX hX' M P η u hu V x
  rw [etaleEval_apply φ hX hX' η V W s x]
  exact (Stacks.CategoryTheory.Sheaf.hom_app_heq rfl rfl hx (op W) s).symm

attribute [local irreducible] Sheaf.modulePullbackDirectImageAdjunction Sheaf.modulePullback

theorem unitEval_heq_trans_of_underlying {X X' : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    : let ρ := inducedEtaleRingedToposMorphism φ hX hX'
      let U := SheafOfModules.toSheaf
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
      let US := SheafOfModules.toSheaf
          (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
      ∀ (P : SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
        (η : M ⟶ (Sheaf.moduleDirectImage ρ).obj P)
        (u : U.obj M ⟶ ρ.geometric.R.obj (US.obj P)) (hu : HEq u (U.map η))
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
        (s : (sectionPairPresheaf φ V hX hX').obj (op W)) (x : M.val.obj (op V))
        {α β : Sort _} (x₀ : α) (v : β),
        HEq x₀ (etaleEval φ hX hX' η V W s x) →
        HEq (((u.hom.app (op V)) x).hom.app (op W) s) v → HEq x₀ v := by
  intro ρ U US P η u hu V W s x α β x₀ v hx₀ hv
  exact hx₀.trans ((unitEval_heq_of_underlying φ hX hX' M P η u hu V W s x).trans hv)

theorem sectionPair_preimage_mem_of_dense {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp t f) s)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (sp : (sectionPairPresheaf f V hY hX).obj (op W))
    (A : Set (dmFiniteTypeProperStacks.points Y))
    (hV : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom a.hom) V.v) x ∈ A)
    (T : AlgebraicGeometry.Scheme.{u})
    (a : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W.V) (x : T) :
    fPts (dmFiniteTypeProperStacks.pointOfScheme X T
      (Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom a.hom) W.v) x) ∈ A := by
  let aS : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace W.V) :=
    HodgeAtoms.Stack.ofPresheafHom a.hom
  let ψ : StackInGroupoids.Hom (ofAlgSpace W.V) (ofAlgSpace V.V) :=
    HodgeAtoms.Stack.ofPresheafHom sp.1.hom
  let lhs : (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp aS ψ) V.v
  let rhs : (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp aS W.v) f
  let z : (ofAlgSpace W.V).toSchPseudofunctor.obj (.mk (op T)) :=
    ⟨⟨a.hom.app (op T) (𝟙 T)⟩⟩
  let hIso := (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp sp.2 (.mk (op T)))).app z
  have hpoint : dmFiniteTypeProperStacks.pointOfScheme Y T lhs x =
      dmFiniteTypeProperStacks.pointOfScheme Y T rhs x := by
    rw [HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme,
      HodgeAtoms.Stack.dmFiniteTypeProperStacks_pointOfScheme]
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
    exact HodgeAtoms.Stack.coarseGenericPoint_eq_of_iso _ _ hIso x
  have hV' : dmFiniteTypeProperStacks.pointOfScheme Y T lhs x ∈ A := by
    have hcompPt : dmFiniteTypeProperStacks.pointOfScheme Y T lhs x =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (a ≫ sp.1).hom) V.v) x := by
      dsimp [lhs, aS, ψ]
      exact congrArg
        (fun θ => dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp θ V.v) x)
        (HodgeAtoms.Stack.ofPresheafHom_comp_algSpace a.hom sp.1.hom).symm
    rw [hcompPt]
    exact hV T (a ≫ sp.1) x
  rw [hfPtsEq T (Pseudofunctor.StrongTrans.vcomp
    (HodgeAtoms.Stack.ofPresheafHom a.hom) W.v) x]
  change dmFiniteTypeProperStacks.pointOfScheme Y T rhs x ∈ A
  rw [← hpoint]
  exact hV'

/-- The canonical comparison from iterated pullback to pullback along the composite. -/
noncomputable def rationalSectionPullbackCompIso {A B C : StackInGroupoids.{u}} (hA : IsDeligneMumford A)
    (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B)
    (F : SheafOfModules.{u + 1} (structureSheaf A.toSchPseudofunctor)) :
    rationalSectionPullbackTarget g hC hB
      (rationalSectionPullbackTarget f hB hA F) ≅
      rationalSectionPullbackTarget (g.vcomp f) hC hA F := by
  let toA := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison A).hom
  let toB := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison B).hom
  let fromB := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison B).inv
  let fromC := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison C).inv
  let pbF := CategoryTheory.Sheaf.modulePullback
    (structureSheafCommRing A.toSchPseudofunctor) (structureSheafCommRing B.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism f hA hB)
  let pbG := CategoryTheory.Sheaf.modulePullback
    (structureSheafCommRing B.toSchPseudofunctor) (structureSheafCommRing C.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hB hC)
  let pbGF := CategoryTheory.Sheaf.modulePullback
    (structureSheafCommRing A.toSchPseudofunctor) (structureSheafCommRing C.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (g.vcomp f) hA hC)
  let M := toA.obj F
  let Q := pbF.obj M
  let e := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison B).hom (structureSheafComparison B).inv (structureSheafComparison B).hom_inv_id Q
  have i₁ : pbG.obj (toB.obj (fromB.obj Q)) ≅ pbG.obj Q := pbG.mapIso e
  have i₂ : pbG.obj Q ≅ pbGF.obj M :=
    (HodgeAtoms.etaleModuleCompIso f g hA hB hC).symm.app M
  have i₃ : pbG.obj (toB.obj (fromB.obj Q)) ≅ pbGF.obj M := i₁ ≪≫ i₂
  exact fromC.mapIso i₃

/-- The canonical comparison of iterated pullbacks around a 2-commutative square. -/
noncomputable def rationalSectionPullbackSquareIso {A B C D : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
    (hC : IsDeligneMumford C) (hD : IsDeligneMumford D)
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B)
    (i : StackInGroupoids.Hom D A) (j : StackInGroupoids.Hom C D)
    (α : @Iso (C.toSchPseudofunctor ⟶ A.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp f) (j.vcomp i))
    (F : SheafOfModules.{u + 1} (structureSheaf A.toSchPseudofunctor)) :
    rationalSectionPullbackTarget g hC hB (rationalSectionPullbackTarget f hB hA F) ≅
      rationalSectionPullbackTarget j hC hD (rationalSectionPullbackTarget i hD hA F) := by
  let toA := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison A).hom
  let fromC := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison C).inv
  have i₁ : rationalSectionPullbackTarget g hC hB (rationalSectionPullbackTarget f hB hA F) ≅
      rationalSectionPullbackTarget (g.vcomp f) hC hA F := rationalSectionPullbackCompIso hA hB hC f g F
  have i₂ : rationalSectionPullbackTarget (g.vcomp f) hC hA F ≅
      rationalSectionPullbackTarget (j.vcomp i) hC hA F :=
    fromC.mapIso ((Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposTwoCellIso hA hC α)).app (toA.obj F))
  have i₃ : rationalSectionPullbackTarget j hC hD (rationalSectionPullbackTarget i hD hA F) ≅
      rationalSectionPullbackTarget (j.vcomp i) hC hA F := rationalSectionPullbackCompIso hA hD hC i j F
  exact i₁ ≪≫ i₂ ≪≫ i₃.symm

theorem etaleSectionPullback_changeScalars {B C : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom C B) (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing B.toSchPseudofunctor)))
    (U : AlgebraicSpaceEtaleObject B.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject C.toSchPseudofunctor)
    (t : (sectionPairPresheaf g U hB hC).obj (op W))
    (x : Q.val.obj (op U)) :
    let σ := structureSheafComparison B
    let e := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId σ.hom σ.inv σ.hom_inv_id Q
    let pbG := Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism g hB hC)
    let N := (SheafOfModules.restrictScalars σ.hom).obj
      ((SheafOfModules.restrictScalars σ.inv).obj Q)
    ((pbG.map e.inv).val.app (op W)).hom (etaleSectionPullback g hB hC Q U W t x) =
      etaleSectionPullback g hB hC N U W t x := by
  intro σ e pbG N
  exact (etaleSectionPullback_naturality g hB hC e.inv U W t x).symm

theorem rationalSectionPullbackCompIso_inv_apply {A B C : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B)
    (F : SheafOfModules.{u + 1} (structureSheaf A.toSchPseudofunctor))
    (V : AlgebraicSpaceEtaleObject A.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject B.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject C.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hA hB).obj (op U))
    (t : (sectionPairPresheaf g U hB hC).obj (op W))
    (x : ↥(F.val.obj (op V))) :
    let M := (SheafOfModules.restrictScalars (structureSheafComparison A).hom).obj F
    let N := (SheafOfModules.restrictScalars (structureSheafComparison B).hom).obj
      (rationalSectionPullbackTarget f hB hA F)
    ((rationalSectionPullbackCompIso hA hB hC f g F).inv.val.app (op W)).hom
        (etaleSectionPullback (g.vcomp f) hA hC M V W
          (etaleCompositeSectionPair f g hA hB hC V U W s t) x) =
      etaleSectionPullback g hB hC N U W t (etaleSectionPullback f hA hB M V U s x) := by
  intro M N
  let Q := (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism f hA hB)).obj M
  let e := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison B).hom (structureSheafComparison B).inv (structureSheafComparison B).hom_inv_id Q
  let pbG := Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism g hB hC)
  have hc := etaleSectionPullback_comp f g hA hB hC M V U W s t x
  have hn := etaleSectionPullback_changeScalars g hB hC Q U W t
    (etaleSectionPullback f hA hB M V U s x)
  have hinv : (rationalSectionPullbackCompIso hA hB hC f g F).inv =
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison C).inv).map
        ((HodgeAtoms.etaleModuleCompIso f g hA hB hC).hom.app M ≫ pbG.map e.inv) := rfl
  rw [hinv, HodgeAtoms.etaleModuleCompIso_hom_app]
  exact (congrArg (fun z => ((pbG.map e.inv).val.app (op W)).hom z) hc).trans hn

theorem rationalSectionPullbackSquareIso_apply {A B C D : StackInGroupoids.{u}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
    (hC : IsDeligneMumford C) (hD : IsDeligneMumford D)
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B)
    (i : StackInGroupoids.Hom D A) (j : StackInGroupoids.Hom C D)
    (α : @Iso (C.toSchPseudofunctor ⟶ A.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp f) (j.vcomp i))
    (F : SheafOfModules.{u + 1} (structureSheaf A.toSchPseudofunctor))
    (V : AlgebraicSpaceEtaleObject A.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject B.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject D.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject C.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hA hB).obj (op U))
    (t : (sectionPairPresheaf g U hB hC).obj (op W))
    (p : (sectionPairPresheaf i V hA hD).obj (op T))
    (q : (sectionPairPresheaf j T hD hC).obj (op W))
    (x : ↥(F.val.obj (op V)))
    (hpair : let pair := etaleCompositeSectionPair i j hA hD hC V T W p q
             etaleCompositeSectionPair f g hA hB hC V U W s t =
               ⟨pair.1, pair.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v α.symm⟩) :
    let M := (SheafOfModules.restrictScalars (structureSheafComparison A).hom).obj F
    let N := (SheafOfModules.restrictScalars (structureSheafComparison B).hom).obj
      (rationalSectionPullbackTarget f hB hA F)
    let L := (SheafOfModules.restrictScalars (structureSheafComparison D).hom).obj
      (rationalSectionPullbackTarget i hD hA F)
    ((rationalSectionPullbackSquareIso hA hB hC hD f g i j α F).hom.val.app (op W)).hom
      (etaleSectionPullback g hB hC N U W t (etaleSectionPullback f hA hB M V U s x)) =
        etaleSectionPullback j hD hC L T W q (etaleSectionPullback i hA hD M V T p x) := by
  intro M N L
  let a := rationalSectionPullbackCompIso hA hB hC f g F
  let b := (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hA hC α)).hom.app M
  let c := rationalSectionPullbackCompIso hA hD hC i j F
  let y := etaleSectionPullback (g.vcomp f) hA hC M V W
    (etaleCompositeSectionPair f g hA hB hC V U W s t) x
  have h₁ := rationalSectionPullbackCompIso_inv_apply hA hB hC f g F V U W s t x
  have h₂ := rationalSectionPullbackCompIso_inv_apply hA hD hC i j F V T W p q x
  have hmid := (congrArg (fun z => (b.val.app (op W)).hom
    (etaleSectionPullback (g.vcomp f) hA hC M V W z x)) hpair).trans
      (etaleSectionPullback_twoIso hA hC α M V W (etaleCompositeSectionPair i j hA hD hC V T W p q) x)
  have hcancel : (a.hom.val.app (op W)).hom ((a.inv.val.app (op W)).hom y) = y :=
    sheafMod_hom_apply a.inv_hom_id (op W) y
  have ha := (congrArg (fun z => (a.hom.val.app (op W)).hom z) h₁.symm).trans hcancel
  have hb := (congrArg (fun z => (b.val.app (op W)).hom z) ha).trans hmid
  exact (congrArg (fun z => (c.inv.val.app (op W)).hom z) hb).trans h₂

attribute [local irreducible] rationalSectionPullback rationalSectionRepresentative.pullback

end HodgeAtoms.Stack

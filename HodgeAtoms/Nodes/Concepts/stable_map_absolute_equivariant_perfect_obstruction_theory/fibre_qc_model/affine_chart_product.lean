module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.chart_h1_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_direct_image_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.single_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Constructing a morphism `K ⟶ single(-1)(I)` monic on `H^{-1}` from a finite affine étale cover
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped ZeroObject

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- On a single affine-representable étale scheme chart `w : h_W ⟶ X` over which `K` admits a
local presentation, pushing forward the degree `-1` term of the local model yields a
quasi-coherent module `I` and a morphism `α : K ⟶ single(-1)(I)` whose derived pullback along
`w` induces a monomorphism on `H^{-1}`. -/
theorem exists_single_chart_mono
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (K : DerivedCategory (SheafOfModules.{1} (O(X))))
    (W : Scheme.{0})
    (w : StackInGroupoids.Hom (schemeStack W) X)
    (hw_et : IsRepresentableWith (HoldsViaSome @Etale) w)
    (hw_aff : IsRepresentableWith affineOverTest.{0} w)
    (hpres : HasLocalPresentation hX K w) :
    ∃ (I : SheafOfModules.{1} (O(X))),
      I.IsQuasicoherent ∧
      ∃ (α : K ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{1} (O(X))) (-1)).obj I),
        Mono ((DerivedCategory.homologyFunctor _ (-1)).map
          ((dmStackDerivedPullback w hX (schemeStack_isDeligneMumford W)).map α)) := by
  have hW : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  let φ := Φ(w, hX, hW)
  have hRepFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) w := by
    refine ⟨hw_et.1, hw_et.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hw_et.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have hExact := representableFlat_modulePullback_exact w hX hW hRepFlat
  have hAdd := modulePullback_moduleDirectImage_additive w hX hW
  have : PreservesFiniteLimits (Sheaf.modulePullback.{1} _ _ φ) := hExact.1
  have : PreservesFiniteColimits (Sheaf.modulePullback.{1} _ _ φ) := hExact.2
  have : (Sheaf.modulePullback.{1} _ _ φ).Additive := hAdd.1
  have : (Sheaf.moduleDirectImage φ).Additive := hAdd.2
  -- Extract the local presentation and transport it to `smallEtaleHasDerivedCategory`.
  obtain ⟨_hVi, instW, P, hPzero, hPfin, ⟨ι_raw⟩⟩ := hpres
  have hIsoSmall := (@Sheaf.ringedToposTotalLeftPullback_structures _ _ _ _ _ _ _ _ _ _ _ _
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack W).toSchPseudofunctor) φ
    (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (schemeStack W))).2.2.choose
  let F := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack W).toSchPseudofunctor) φ
  have hι : Nonempty ((@dmStackDerivedPullback _ _ w hX hW
      (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (schemeStack W))).obj K ≅
      (@DerivedCategory.Q _ _ _ (smallEtaleHasDerivedCategory (schemeStack W))).obj P) := by
    have hIsoW := (@Sheaf.ringedToposTotalLeftPullback_structures _ _ _ _ _ _ _ _ _ _ _ _
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor) φ
      (smallEtaleHasDerivedCategory X) instW).2.2.choose
    let ePullSmall : (@Functor.mapDerivedCategory _ _ _ (smallEtaleHasDerivedCategory X)
        _ _ _ (smallEtaleHasDerivedCategory (schemeStack W)) F _ _ _) ≅
        @dmStackDerivedPullback _ _ w hX hW
          (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (schemeStack W)) :=
      @asIso _ _ _ _ _ hIsoSmall
    let ePullW : (@Functor.mapDerivedCategory _ _ _ (smallEtaleHasDerivedCategory X)
        _ _ _ instW F _ _ _) ≅
        @dmStackDerivedPullback _ _ w hX hW (smallEtaleHasDerivedCategory X) instW :=
      @asIso _ _ _ _ _ hIsoW
    let idDer := @Functor.mapDerivedCategory _ _ _ instW
      _ _ _ (smallEtaleHasDerivedCategory (schemeStack W))
      (𝟭 (SheafOfModules.{1} (O(schemeStack W)))) _ _ _
    let eComp : (@Functor.mapDerivedCategory _ _ _ (smallEtaleHasDerivedCategory X)
        _ _ _ instW F _ _ _) ⋙ idDer ≅
        (@Functor.mapDerivedCategory _ _ _ (smallEtaleHasDerivedCategory X)
          _ _ _ (smallEtaleHasDerivedCategory (schemeStack W)) F _ _ _) :=
      @Functor.mapDerivedCategoryCompIso _ _ _ (smallEtaleHasDerivedCategory X)
        _ _ _ instW _ _ _ (smallEtaleHasDerivedCategory (schemeStack W))
        F _ _ _ (𝟭 _) _ _ _
    let eQ : idDer.obj ((@DerivedCategory.Q _ _ _ instW).obj P) ≅
        (@DerivedCategory.Q _ _ _ (smallEtaleHasDerivedCategory (schemeStack W))).obj P :=
      (@Functor.mapDerivedCategoryFactors _ _ _ instW
        _ _ _ (smallEtaleHasDerivedCategory (schemeStack W))
        (𝟭 _) _ _ _).app P ≪≫
      (@DerivedCategory.Q _ _ _ (smallEtaleHasDerivedCategory (schemeStack W))).mapIso
        ((Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app P)
    exact ⟨(ePullSmall.app K).symm ≪≫ (eComp.app K).symm ≪≫
      idDer.mapIso (ePullW.app K ≪≫ ι_raw) ≪≫ eQ⟩
  clear instW ι_raw
  obtain ⟨ι⟩ := hι
  -- Project `P` onto its degree `-1` term `N := P.X (-1)` placed in degree `-1`.
  let N : SheafOfModules.{1} (O(schemeStack W)) := P.X (-1)
  have hNqc : N.IsQuasicoherent := by
    have : N.IsLocallyFree := (hPfin (-1) (Or.inl rfl)).1
    exact SheafOfModules.instIsQuasicoherentOfIsLocallyFree N
  let S_N : CochainComplex (SheafOfModules.{1} (O(schemeStack W))) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) (-1)).obj N
  let π : P ⟶ S_N :=
    { f := fun i =>
        if hi : i = -1 then
          eqToHom (congrArg P.X hi) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) N).inv ≫
            eqToHom (congrArg S_N.X hi.symm)
        else 0
      comm' := fun i j hij => by
        change i + 1 = j at hij
        by_cases hj : j = -1
        · have hi : i = -2 := by omega
          have hZeroSrc : IsZero (P.X i) := by
            rw [hi]
            exact hPzero (-2) (by omega) (by omega)
          exact hZeroSrc.eq_of_src _ _
        · have hZeroTgt : IsZero (S_N.X j) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) N j hj
          exact hZeroTgt.eq_of_tgt _ _ }
  -- Prove `Mono (HomologicalComplex.homologyMap π (-1))`.
  have hπMono : Mono (HomologicalComplex.homologyMap π (-1)) := by
    have hPprev : IsZero (P.X (-2)) := hPzero (-2) (by omega) (by omega)
    have hPf : (P.sc (-1)).f = 0 := by
      change P.d (ComplexShape.prev (ComplexShape.up ℤ) (-1)) (-1) = 0
      have hprev : ComplexShape.prev (ComplexShape.up ℤ) (-1) = -2 :=
        (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)
      rw [hprev]
      exact hPprev.eq_of_src _ _
    have hSNf : (S_N.sc (-1)).f = 0 := by
      change S_N.d (ComplexShape.prev (ComplexShape.up ℤ) (-1)) (-1) = 0
      simp [S_N]
    have hPiso : IsIso (P.pOpcycles (-1)) := ShortComplex.isIso_pOpcycles (P.sc (-1)) hPf
    have hSNiso : IsIso (S_N.pOpcycles (-1)) := ShortComplex.isIso_pOpcycles (S_N.sc (-1)) hSNf
    have hπf : IsIso (π.f (-1)) := by
      dsimp only [π]
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
      infer_instance
    have hop : IsIso (HomologicalComplex.opcyclesMap π (-1)) := by
      have hfac := HomologicalComplex.p_opcyclesMap π (-1)
      have hcomp : IsIso (P.pOpcycles (-1) ≫ HomologicalComplex.opcyclesMap π (-1)) := by
        rw [hfac]
        infer_instance
      exact IsIso.of_isIso_comp_left (P.pOpcycles (-1)) _
    have hι : HomologicalComplex.homologyMap π (-1) ≫ S_N.homologyι (-1) =
        P.homologyι (-1) ≫ HomologicalComplex.opcyclesMap π (-1) :=
      HomologicalComplex.homologyι_naturality π (-1)
    have hmonoComp : Mono (HomologicalComplex.homologyMap π (-1) ≫ S_N.homologyι (-1)) := by
      rw [hι]
      exact mono_comp (P.homologyι (-1)) (HomologicalComplex.opcyclesMap π (-1))
    exact mono_of_mono (HomologicalComplex.homologyMap π (-1)) (S_N.homologyι (-1))
  -- Form `q : w^* K ⟶ single(-1)(N)` and check `Mono (H^{-1}(q))`.
  let q : (dmStackDerivedPullback w hX hW).obj K ⟶
      (DerivedCategory.singleFunctor _ (-1)).obj N :=
    ι.hom ≫ DerivedCategory.Q.map π ≫ ((DerivedCategory.singleFunctorIsoCompQ _ (-1)).app N).inv
  have hqMono : Mono ((DerivedCategory.homologyFunctor _ (-1)).map q) := by
    dsimp only [q]
    rw [Functor.map_comp, Functor.map_comp]
    have hQπ : Mono ((DerivedCategory.homologyFunctor _ (-1)).map (DerivedCategory.Q.map π)) := by
      have hnat := (DerivedCategory.homologyFunctorFactors
        (SheafOfModules.{1} (O(schemeStack W))) (-1)).hom.naturality π
      have hcomp : Mono ((DerivedCategory.homologyFunctor _ (-1)).map (DerivedCategory.Q.map π) ≫
          (DerivedCategory.homologyFunctorFactors _ (-1)).hom.app S_N) := by
        change Mono ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor _ (-1)).map π ≫ _)
        rw [hnat]
        exact mono_comp _ (HomologicalComplex.homologyMap π (-1))
      exact mono_of_mono _ ((DerivedCategory.homologyFunctorFactors _ (-1)).hom.app S_N)
    have : Mono ((DerivedCategory.homologyFunctor _ (-1)).map (DerivedCategory.Q.map π) ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          ((DerivedCategory.singleFunctorIsoCompQ _ (-1)).app N).inv) :=
      mono_comp _ _
    exact mono_comp _ _
  -- Apply derived adjunction and identify `Rw_*(single(-1)(N)) ≅ single(-1)(w_* N)`.
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj
  let α_raw : K ⟶ (unboundedTotalDirectImage φ).obj
      ((DerivedCategory.singleFunctor _ (-1)).obj N) :=
    adj.homEquiv K ((DerivedCategory.singleFunctor _ (-1)).obj N)
      (by rw [← dmStackDerivedPullback_eq w hX hW]; exact q)
  let I : SheafOfModules.{1} (O(X)) := (Sheaf.moduleDirectImage φ).obj N
  have hIqc : I.IsQuasicoherent :=
    affine_moduleDirectImage_isQuasicoherent w hX hW hw_aff N hNqc
  obtain ⟨rho, _, hrhoK⟩ := exists_directImageCochainUnit φ
  have hv : ∀ j : ℤ, j ≠ 0 → IsZero
      ((DerivedCategory.homologyFunctor (SheafOfModules.{1} (O(X))) j).obj
        ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor _ 0).obj N))) := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · have : ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor _ 0).obj N)).IsGE 0 :=
        isGE_unboundedTotalDirectImage_obj _ _ 0
      exact DerivedCategory.isZero_of_isGE _ 0 j hj
    · exact affine_directImage_single_isZero w hX hW hw_aff N hNqc j hj
  have hrhoIso : IsIso (rho.app S_N) :=
    HodgeAtoms.isIso_directImageCochainUnit_single φ rho hrhoK N hv (-1)
  have e₁ : (unboundedTotalDirectImage φ).obj
      ((DerivedCategory.singleFunctor _ (-1)).obj N) ≅
      (unboundedTotalDirectImage φ).obj (DerivedCategory.Q.obj S_N) :=
    (unboundedTotalDirectImage φ).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ (-1)).app N)
  have e₂ : (unboundedTotalDirectImage φ).obj (DerivedCategory.Q.obj S_N) ≅
      DerivedCategory.Q.obj (((Sheaf.moduleDirectImage φ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj S_N) := (asIso (rho.app S_N)).symm
  let S_I : CochainComplex (SheafOfModules.{1} (O(X))) ℤ :=
    (HomologicalComplex.single (SheafOfModules.{1} (O(X))) (ComplexShape.up ℤ) (-1)).obj I
  have e₃ : DerivedCategory.Q.obj (((Sheaf.moduleDirectImage φ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj S_N) ≅
      DerivedCategory.Q.obj S_I :=
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (Sheaf.moduleDirectImage φ) (ComplexShape.up ℤ) (-1)).app N)
  have e₄ : DerivedCategory.Q.obj S_I ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{1} (O(X))) (-1)).obj I :=
    ((DerivedCategory.singleFunctorIsoCompQ (SheafOfModules.{1} (O(X))) (-1)).app I).symm
  let e_dir : (unboundedTotalDirectImage φ).obj
      ((DerivedCategory.singleFunctor _ (-1)).obj N) ≅
      (DerivedCategory.singleFunctor _ (-1)).obj I :=
    e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄
  let α : K ⟶ (DerivedCategory.singleFunctor _ (-1)).obj I := α_raw ≫ e_dir.hom
  -- Show `H^{-1}(w^* α)` is mono via the counit triangle identity.
  have hαMono : Mono ((DerivedCategory.homologyFunctor _ (-1)).map
      ((dmStackDerivedPullback w hX hW).map α)) := by
    have hraw : (dmStackDerivedPullback w hX hW).map α_raw ≫
        adj.counit.app ((DerivedCategory.singleFunctor _ (-1)).obj N) = q := by
      change (Sheaf.ringedToposTotalLeftPullback
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack W).toSchPseudofunctor) φ).map α_raw ≫
        adj.counit.app ((DerivedCategory.singleFunctor _ (-1)).obj N) = q
      rw [← adj.homEquiv_counit K ((DerivedCategory.singleFunctor _ (-1)).obj N) α_raw]
      dsimp only [α_raw]
      exact Equiv.symm_apply_apply _ _
    have hfac : (dmStackDerivedPullback w hX hW).map α ≫
        ((dmStackDerivedPullback w hX hW).map e_dir.inv ≫
          adj.counit.app ((DerivedCategory.singleFunctor _ (-1)).obj N)) = q := by
      dsimp only [α]
      rw [Functor.map_comp]
      have hcancel : (dmStackDerivedPullback w hX hW).map e_dir.hom ≫
          (dmStackDerivedPullback w hX hW).map e_dir.inv = 𝟙 _ := by
        rw [← Functor.map_comp, e_dir.hom_inv_id]
        exact (dmStackDerivedPullback w hX hW).map_id _
      calc
        ((dmStackDerivedPullback w hX hW).map α_raw ≫
            (dmStackDerivedPullback w hX hW).map e_dir.hom) ≫
          ((dmStackDerivedPullback w hX hW).map e_dir.inv ≫
            adj.counit.app ((DerivedCategory.singleFunctor _ (-1)).obj N))
            = (dmStackDerivedPullback w hX hW).map α_raw ≫
                (((dmStackDerivedPullback w hX hW).map e_dir.hom ≫
                  (dmStackDerivedPullback w hX hW).map e_dir.inv) ≫
                  adj.counit.app ((DerivedCategory.singleFunctor _ (-1)).obj N)) := by
              simp only [Category.assoc]
        _ = (dmStackDerivedPullback w hX hW).map α_raw ≫
              adj.counit.app ((DerivedCategory.singleFunctor _ (-1)).obj N) := by
              rw [hcancel, Category.id_comp]
        _ = q := hraw
    let homLeft := (DerivedCategory.homologyFunctor _ (-1)).map
      ((dmStackDerivedPullback w hX hW).map α)
    let homRight := (DerivedCategory.homologyFunctor _ (-1)).map
      ((dmStackDerivedPullback w hX hW).map e_dir.inv ≫
        adj.counit.app ((DerivedCategory.singleFunctor _ (-1)).obj N))
    have hHfac : homLeft ≫ homRight =
        (DerivedCategory.homologyFunctor _ (-1)).map q := by
      dsimp only [homLeft, homRight]
      rw [← Functor.map_comp, hfac]
    haveI : Mono (homLeft ≫ homRight) := by
      rw [hHfac]
      exact hqMono
    exact mono_of_mono homLeft homRight
  exact ⟨I, hIqc, α, hαMono⟩

/-- Given a finite family of affine-representable étale scheme charts covering a Deligne–Mumford
stack `X`, over each of which `K` admits a local presentation, taking the degree `-1` projections
of the local models, applying the derived pullback–direct image adjunction, and taking the finite
biproduct yields a quasi-coherent module `I` and a morphism `α : K ⟶ single(-1)(I)` inducing a
monomorphism on `H^{-1}`. -/
theorem exists_affine_cover_mono_single
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hBiprod : ∀ {A B : SheafOfModules.{1} (O(X))},
      A.IsQuasicoherent → B.IsQuasicoherent → (A ⊞ B).IsQuasicoherent)
    (K : DerivedCategory (SheafOfModules.{1} (O(X))))
    (m : ℕ) (W : Fin m → Scheme.{0})
    (w : ∀ k, StackInGroupoids.Hom (schemeStack (W k)) X)
    (hw_et : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (w k))
    (hw_aff : ∀ k, IsRepresentableWith affineOverTest.{0} (w k))
    (hpres : ∀ k, HasLocalPresentation hX K (w k))
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun k => ⟨AlgSpace.ofScheme.obj (W k), w k, hw_et k⟩)) :
    ∃ (I : SheafOfModules.{1} (O(X))),
      I.IsQuasicoherent ∧
      ∃ (α : K ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{1} (O(X))) (-1)).obj I),
        Mono ((DerivedCategory.homologyFunctor (SheafOfModules.{1} (O(X))) (-1)).map α) := by
  -- Step 1: For each chart `k`, build `(Ik, αk)` via `exists_single_chart_mono`.
  have hChart : ∀ k : Fin m,
      ∃ (Ik : SheafOfModules.{1} (O(X)))
        (_ : Ik.IsQuasicoherent)
        (αk : K ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{1} (O(X))) (-1)).obj Ik),
        Mono ((DerivedCategory.homologyFunctor _ (-1)).map
          ((dmStackDerivedPullback (w k) hX (schemeStack_isDeligneMumford (W k))).map αk)) := by
    intro k
    obtain ⟨Ik, hIkqc, αk, hαk⟩ :=
      exists_single_chart_mono hX K (W k) (w k) (hw_et k) (hw_aff k) (hpres k)
    exact ⟨Ik, hIkqc, αk, hαk⟩
  choose Ik hIkqc αk hαkMono using hChart
  -- Step 2: Combine finitely many `(Ik, αk)` by iterated binary biproducts.
  have hCombine : ∀ n : ℕ, (J : Fin n → SheafOfModules.{1} (O(X))) →
      (∀ i, (J i).IsQuasicoherent) →
      (β : ∀ i, K ⟶ (DerivedCategory.singleFunctor _ (-1)).obj (J i)) →
      ∃ (I : SheafOfModules.{1} (O(X))) (_ : I.IsQuasicoherent)
        (α : K ⟶ (DerivedCategory.singleFunctor _ (-1)).obj I)
        (p : ∀ i, I ⟶ J i),
        ∀ i, α ≫ (DerivedCategory.singleFunctor _ (-1)).map (p i) = β i := by
    intro n
    induction n with
    | zero =>
      intro J _ β
      refine ⟨0, isQuasicoherent_of_zero_object _ (isZero_zero _), 0,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro J hJ β
      obtain ⟨I', hI'qc, α', p', hp'⟩ :=
        ih (fun i => J i.succ) (fun i => hJ i.succ) (fun i => β i.succ)
      let I := J 0 ⊞ I'
      have hIqc : I.IsQuasicoherent := hBiprod (hJ 0) hI'qc
      let S := DerivedCategory.singleFunctor (SheafOfModules.{1} (O(X))) (-1)
      let α : K ⟶ S.obj I :=
        β 0 ≫ S.map biprod.inl + α' ≫ S.map biprod.inr
      let p : ∀ i : Fin (n + 1), I ⟶ J i :=
        Fin.cases biprod.fst (fun i => biprod.snd ≫ p' i)
      refine ⟨I, hIqc, α, p, fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · dsimp only [α, p, S, Fin.cases_zero]
        rw [Preadditive.add_comp, Category.assoc, Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp, biprod.inl_fst, biprod.inr_fst,
          CategoryTheory.Functor.map_id, Functor.map_zero, Category.comp_id, comp_zero, add_zero]
      · intro j
        dsimp only [α, p, S, Fin.cases_succ]
        rw [Preadditive.add_comp, Category.assoc, Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp,
          biprod.inl_snd_assoc, zero_comp, biprod.inr_snd_assoc,
          Functor.map_zero, comp_zero, zero_add, hp' j]
  obtain ⟨I, hIqc, α, p, hp⟩ := hCombine m Ik hIkqc αk
  -- Step 3: Show `Mono (H^{-1}(α))` by showing `IsZero (kernel (H^{-1}(α)))` via étale cover.
  let f := (DerivedCategory.homologyFunctor _ (-1)).map α
  have hKerZero : IsZero (kernel f) := by
    refine isZero_of_etaleSchemeCover_modulePullback hX (kernel f) W w hw_et hcov (fun k => ?_)
    have hWk : IsDeligneMumford (schemeStack (W k)) := schemeStack_isDeligneMumford (W k)
    let φ := Φ(w k, hX, hWk)
    have hRepFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (w k) := by
      refine ⟨(hw_et k).1, (hw_et k).2.1, fun T t => ?_⟩
      obtain ⟨R, π, hπ⟩ := (hw_et k).2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance⟩
    have hExact := representableFlat_modulePullback_exact (w k) hX hWk hRepFlat
    have hAdd := modulePullback_moduleDirectImage_additive (w k) hX hWk
    have : PreservesFiniteLimits (Sheaf.modulePullback.{1} _ _ φ) := hExact.1
    have : PreservesFiniteColimits (Sheaf.modulePullback.{1} _ _ φ) := hExact.2
    have : (Sheaf.modulePullback.{1} _ _ φ).Additive := hAdd.1
    let F := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (W k)).toSchPseudofunctor) φ
    have hPullMono : Mono ((DerivedCategory.homologyFunctor _ (-1)).map
        ((dmStackDerivedPullback (w k) hX hWk).map α)) := by
      let homLeft := (DerivedCategory.homologyFunctor _ (-1)).map
        ((dmStackDerivedPullback (w k) hX hWk).map α)
      let homRight := (DerivedCategory.homologyFunctor _ (-1)).map
        ((dmStackDerivedPullback (w k) hX hWk).map
          ((DerivedCategory.singleFunctor _ (-1)).map (p k)))
      have hcomp : homLeft ≫ homRight =
          (DerivedCategory.homologyFunctor _ (-1)).map
            ((dmStackDerivedPullback (w k) hX hWk).map (αk k)) := by
        dsimp only [homLeft, homRight]
        rw [← Functor.map_comp, ← Functor.map_comp, hp k]
      haveI : Mono (homLeft ≫ homRight) := by
        rw [hcomp]
        exact hαkMono k
      exact mono_of_mono homLeft homRight
    have hIsoSmall := (@Sheaf.ringedToposTotalLeftPullback_structures _ _ _ _ _ _ _ _ _ _ _ _
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (W k)).toSchPseudofunctor) φ
      (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (schemeStack (W k)))).2.2.choose
    let ePull : F.mapDerivedCategory ≅ dmStackDerivedPullback (w k) hX hWk :=
      @asIso _ _ _ _ _ hIsoSmall
    let eHom : dmStackDerivedPullback (w k) hX hWk ⋙ DerivedCategory.homologyFunctor _ (-1) ≅
        DerivedCategory.homologyFunctor _ (-1) ⋙ F :=
      Functor.isoWhiskerRight ePull.symm (DerivedCategory.homologyFunctor _ (-1)) ≪≫
        Functor.mapDerivedCategoryCompHomologyFunctorIso F (-1)
    have hFmapMono : Mono (F.map f) := by
      have hnat := eHom.hom.naturality α
      change (DerivedCategory.homologyFunctor _ (-1)).map
          ((dmStackDerivedPullback (w k) hX hWk).map α) ≫ eHom.hom.app _ =
        eHom.hom.app K ≫ F.map f at hnat
      have h1 : Mono (eHom.hom.app K ≫ F.map f) := by
        rw [← hnat]
        exact mono_comp _ _
      have h2 : Mono (eHom.inv.app K ≫ (eHom.hom.app K ≫ F.map f)) := mono_comp _ _
      simpa only [Iso.inv_hom_id_app_assoc] using h2
    have : F.PreservesMonomorphisms :=
      CategoryTheory.preservesMonomorphisms_of_preservesLimitsOfShape F
    have hMon : Mono (F.map (kernel.ι f)) := F.map_mono (kernel.ι f)
    have hZero : F.map (kernel.ι f) = 0 := by
      have hComp : F.map (kernel.ι f) ≫ F.map f = 0 := by
        rw [← F.map_comp, kernel.condition, F.map_zero]
      rw [← zero_comp (f := F.map f)] at hComp
      exact (cancel_mono (F.map f)).mp hComp
    exact Limits.IsZero.of_mono_eq_zero (F.map (kernel.ι f)) hZero
  exact ⟨I, hIqc, α, Preadditive.mono_of_isZero_kernel f hKerZero⟩

end HodgeAtoms

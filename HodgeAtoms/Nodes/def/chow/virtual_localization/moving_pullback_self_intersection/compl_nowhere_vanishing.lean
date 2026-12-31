module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionSectionSigma
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_nowhere_vanishing
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.sigma_closed_immersion
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphQuot.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair.api
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotDefs
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphQuotDefs.api
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionAffineChart_aux1
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionAffineChart_pre
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionAffineChart_post
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_completion_hyperplane_zero_coord
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_at_point
import StacksFrontier.AlgebraicGeometry.Divisors.MeromorphicSectionsConstant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_residue_field_pullbacks_epi
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.scheme_retraction
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.flf_dual_retraction
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.section_top
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

/-!
# Nowhere-vanishing tautological section on `P \ Z₀` and unconditional Fulton Corollary 6.3

On the projective completion `q : P = P_X(E ⊕ 𝒪_X) ⟶ X`, the coordinate morphism
`b = projectiveCompletionCoordB : L ⟶ q^* E` induces via the dual-tensor isomorphism
`L^∨ ⊗ q^* E ≅ Hom(L, q^* E)` a canonical global section `τ : 𝒪_P ⟶ q^* E ⊗ 𝒪(1)`.
Over any field point `y : Spec K ⟶ P`, vanishing of `τ` at `y` forces `b_y = 0`; since
`L_y ↪ (q^* E)_y ⊕ 𝒪` is a monomorphism, the second coordinate `a_y : L_y ⟶ 𝒪` is an
isomorphism, so `y` lies in the affine chart `V ↪ P` as the graph of `0 : 𝒪 ⟶ E`, i.e.
`y ∈ Z₀ = σ(X)`. Therefore `τ|_{P \ Z₀}` is nowhere vanishing in the sense of
`IsNowhereVanishing`, discharging `hComplSec` in `zeroSection_selfIntersection_of_compl_sec`
and yielding Fulton Corollary 6.3 (`0^!_E ((s₀)_* α) = c_r(E) ∩ α`) unconditionally.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z

set_option backward.isDefEq.respectTransparency false

private lemma epi_specField_of_ne_zero {L : Type u} [Field L]
    {M N : (Spec (CommRingCat.of L)).Modules}
    [SheafOfModules.isInvertible (Spec (CommRingCat.of L)) N]
    (f : M ⟶ N) (hf : f ≠ 0) : Epi f := by
  let S := Spec (CommRingCat.of L)
  have hsingle : ∀ U : S.Opens, U = ⊥ ∨ U = ⊤ := by
    intro U
    by_cases h : (default : S) ∈ U
    · right
      ext x
      constructor
      · intro _; trivial
      · intro _
        have hx : x = (default : S) := Subsingleton.elim x _
        simpa [hx] using h
    · left
      ext x
      constructor
      · intro hx
        exact False.elim (h (by
          have hx' : x = (default : S) := Subsingleton.elim x _
          simpa [hx'] using hx))
      · intro hx; exact hx.elim
  have htop_ne : f.app (⊤ : S.Opens) ≠ 0 := by
    intro h0
    apply hf
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    rcases hsingle U.unop with hU | hU
    · have hU' : U = op (⊥ : S.Opens) := by
        simpa using congrArg (fun V : S.Opens => op V) hU
      subst hU'
      have hNbot : Subsingleton (Γ(N, (⊥ : S.Opens))) :=
        Stacks.CategoryTheory.SheafOfModules.subsingleton_obj_bot S.ringCatSheaf N
      apply ModuleCat.hom_ext
      ext s
      exact hNbot.elim _ _
    · have hU' : U = op (⊤ : S.Opens) := by
        simpa using congrArg (fun V : S.Opens => op V) hU
      subst hU'
      apply ModuleCat.hom_ext
      ext s
      exact congrArg (fun k => k s) h0
  have hsurj : Function.Surjective (f.app (⊤ : S.Opens)) := by
    have hm : ∃ m, (f.app (⊤ : S.Opens)) m ≠ 0 := by
      by_contra h
      apply htop_ne
      ext m
      change (f.app (⊤ : S.Opens)) m = 0
      by_contra hm
      exact h ⟨m, hm⟩
    obtain ⟨m, hm⟩ := hm
    let a : Γ(N, ⊤) := (f.app (⊤ : S.Opens)) m
    let fa : (𝟙_ S.Modules) ⟶ N := N.unitHomEquivTop.symm a
    have hfa_ne : fa ≠ 0 := by
      intro hfa
      apply hm
      change a = 0
      have h := congrArg (fun k => N.unitHomEquivTop k) hfa
      have h0 := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero (M := N)
      rw [h0] at h
      simpa [fa] using h
    have hfa_iso : IsIso fa :=
      (projectiveCompletion_isIso_iff_ne_zero_specField fa).mpr hfa_ne
    intro b
    refine ⟨(Scheme.Modules.globalSectionsActionRingEquiv N).symm
      (End.of (inv fa ≫ N.unitHomEquivTop.symm b)) • m, ?_⟩
    let fb : (𝟙_ S.Modules) ⟶ N := N.unitHomEquivTop.symm b
    let k : N ⟶ N := inv fa ≫ fb
    let r : Γ(S, ⊤) := (Scheme.Modules.globalSectionsActionRingEquiv N).symm (End.of k)
    have hk : N.globalSectionsSmul r = k :=
      Scheme.Modules.globalSectionsSmul_globalSectionsActionRingEquiv_symm (M := N) k
    have hk_app : k.app (⊤ : S.Opens) a = r • a := by
      rw [← hk]
      exact Scheme.Modules.globalSectionsSmul_app_top_apply N r a
    have hfa_top : N.unitHomEquivTop fa = a := Equiv.apply_symm_apply _ a
    have hfb_eq : fa ≫ k = fb := by
      dsimp [k]
      simpa using (IsIso.hom_inv_id_assoc fa fb)
    have hb_eq : b = k.app (⊤ : S.Opens) a := by
      calc
        b = N.unitHomEquivTop fb := (Equiv.apply_symm_apply _ b).symm
        _ = N.unitHomEquivTop (fa ≫ k) := by rw [hfb_eq]
        _ = k.app (⊤ : S.Opens) (N.unitHomEquivTop fa) :=
              AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp (M := N) fa k
        _ = k.app (⊤ : S.Opens) a := by rw [hfa_top]
    calc
      (f.app (⊤ : S.Opens)) (r • m) = r • (f.app (⊤ : S.Opens)) m := by
        exact AlgebraicGeometry.Scheme.Modules.Hom.app_smul f r m
      _ = r • a := rfl
      _ = k.app (⊤ : S.Opens) a := hk_app.symm
      _ = b := hb_eq.symm
  apply AlgebraicGeometry.Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
  intro U _hU
  rcases hsingle U with hU | hU
  · subst hU
    have hMbot : Subsingleton (Γ(M, (⊥ : S.Opens))) :=
      Stacks.CategoryTheory.SheafOfModules.subsingleton_obj_bot S.ringCatSheaf M
    have hNbot : Subsingleton (Γ(N, (⊥ : S.Opens))) :=
      Stacks.CategoryTheory.SheafOfModules.subsingleton_obj_bot S.ringCatSheaf N
    intro y
    exact ⟨0, hNbot.elim _ _⟩
  · subst hU
    exact hsurj

/-- Local retraction of `sectionOfFLFHom b_y` at a point `p`, assuming the dual of `b_y` is
an epimorphism globally on `y.base`. -/
private theorem projectiveCompletion_coordB_local_retraction_of_dual_epi
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck)
    (hEpi : Epi (FiniteLocallyFreeSheaf.dualFunctor.map
      (ObjectProperty.homMk (projectiveCompletionCoordBAtPoint X hX E hE y)).op).hom)
    (p : y.base) :
    let taut := projectiveCompletionTaut X hX E hE
    let b_y := projectiveCompletionCoordBAtPoint X hX E hE y
    ∃ (W : TopologicalSpace.OpenNhds p)
      (ρ_W : (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : y.base.Opens))).obj
        ((stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback
          (projectiveCompletionProjPair X hX E hE).2.left E)
            (stackFiniteLocallyFree_dual taut.line)).pullback y).obj ⟶
        𝟙_ (Scheme.Opens.toScheme (W.val : y.base.Opens)).Modules),
      (Scheme.Modules.pullbackObjUnitIso (Scheme.Opens.ι (W.val : y.base.Opens))).inv ≫
        (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : y.base.Opens))).map
          (sectionOfFLFHom b_y) ≫ ρ_W = 𝟙 _ := by
  intro taut b_y
  let L : FiniteLocallyFreeSheaf y.base := taut.line.pullback y
  let M : FiniteLocallyFreeSheaf y.base :=
    ((stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E).pullback y)
  let bf : L ⟶ M := ObjectProperty.homMk b_y
  let Qf : M.dual ⟶ L.dual := FiniteLocallyFreeSheaf.dualFunctor.map bf.op
  haveI hQepi : Epi Qf.hom := hEpi
  haveI hInv : SheafOfModules.isInvertible y.base L.dual.obj := by
    rw [FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one]
    intro t
    rw [FiniteLocallyFreeSheaf.rank_dual_apply]
    exact taut.line_rank_eq y t
  obtain ⟨W, ⟨eO1⟩, sec, hsec⟩ := scheme_epi_local_retraction hInv Qf.hom p
  let ιW : (Scheme.Opens.toScheme (W.val : y.base.Opens)) ⟶ y.base :=
    Scheme.Opens.ι (W.val : y.base.Opens)
  let eLdual : (Scheme.Modules.pullback ιW).obj L.dual.obj ≅
      ((FiniteLocallyFreeSheaf.pullback ιW).obj L.dual).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιW L.dual).symm
  let eMdual : (Scheme.Modules.pullback ιW).obj M.dual.obj ≅
      ((FiniteLocallyFreeSheaf.pullback ιW).obj M.dual).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιW M.dual).symm
  let wSec : (FiniteLocallyFreeSheaf.pullback ιW).obj L.dual ⟶
      (FiniteLocallyFreeSheaf.pullback ιW).obj M.dual :=
    ObjectProperty.homMk (eLdual.inv ≫ sec ≫ eMdual.hom)
  have hwSec : wSec ≫ (FiniteLocallyFreeSheaf.pullback ιW).map Qf = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    have hmap : ((FiniteLocallyFreeSheaf.pullback ιW).map Qf).hom =
        eMdual.inv ≫ (Scheme.Modules.pullback ιW).map Qf.hom ≫ eLdual.hom := by
      rw [FiniteLocallyFreeSheaf.pullback_map_hom]
      rfl
    change (eLdual.inv ≫ sec ≫ eMdual.hom) ≫
      ((FiniteLocallyFreeSheaf.pullback ιW).map Qf).hom = 𝟙 _
    rw [hmap]
    calc
      (eLdual.inv ≫ sec ≫ eMdual.hom) ≫
          (eMdual.inv ≫ (Scheme.Modules.pullback ιW).map Qf.hom ≫ eLdual.hom)
          = eLdual.inv ≫ sec ≫ (eMdual.hom ≫ eMdual.inv) ≫
              (Scheme.Modules.pullback ιW).map Qf.hom ≫ eLdual.hom := by
            simp only [Category.assoc]
      _ = eLdual.inv ≫ sec ≫
              (Scheme.Modules.pullback ιW).map Qf.hom ≫ eLdual.hom := by
            rw [eMdual.hom_inv_id, Category.id_comp]
      _ = eLdual.inv ≫ (sec ≫ (Scheme.Modules.pullback ιW).map Qf.hom) ≫ eLdual.hom := by
            simp only [Category.assoc]
      _ = eLdual.inv ≫ 𝟙 _ ≫ eLdual.hom := by rw [hsec]
      _ = 𝟙 _ := by rw [Category.id_comp, eLdual.inv_hom_id]
  have hdual : (Iso.refl M.dual).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map bf.op ≫ (Iso.refl L.dual).hom = Qf := by
    change (𝟙 M.dual) ≫ FiniteLocallyFreeSheaf.dualFunctor.map bf.op ≫
      (𝟙 L.dual) = FiniteLocallyFreeSheaf.dualFunctor.map bf.op
    rw [Category.id_comp]
    exact Category.comp_id _
  let eO1' : ((FiniteLocallyFreeSheaf.pullback ιW).obj L.dual).obj ≅
      𝟙_ (Scheme.Opens.toScheme (W.val : y.base.Opens)).Modules :=
    eLdual.symm ≪≫ eO1
  obtain ⟨eWL, wRet, hwRet⟩ :=
    flf_pullback_retraction_of_dual_section ιW bf Qf
      (Iso.refl M.dual) (Iso.refl L.dual) hdual wSec hwSec eO1'
  let eL' : ((FiniteLocallyFreeSheaf.pullback ιW).obj L).obj ≅
      𝟙_ (Scheme.Opens.toScheme (W.val : y.base.Opens)).Modules := eWL
  let eM := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιW M).symm
  let eL_obj := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιW L).symm
  let r_b : (Scheme.Modules.pullback ιW).obj M.obj ⟶
      (Scheme.Modules.pullback ιW).obj L.obj :=
    eM.hom ≫ wRet.hom ≫ eL_obj.inv
  have hr_b : (Scheme.Modules.pullback ιW).map b_y ≫ r_b = 𝟙 _ := by
    have h : ((FiniteLocallyFreeSheaf.pullback ιW).map bf).hom ≫ wRet.hom = 𝟙 _ := by
      have := congrArg (fun k => k.hom) hwRet
      simpa using this
    rw [FiniteLocallyFreeSheaf.pullback_map_hom] at h
    have hbf_hom : bf.hom = b_y := rfl
    rw [hbf_hom] at h
    have h' : (Scheme.Modules.pullback ιW).map b_y ≫ eM.hom ≫ wRet.hom = eL_obj.hom := by
      have := congrArg (fun k => eL_obj.hom ≫ k) h
      simpa [Category.assoc, eM, eL_obj] using this
    calc
      (Scheme.Modules.pullback ιW).map b_y ≫ r_b =
          (Scheme.Modules.pullback ιW).map b_y ≫ (eM.hom ≫ wRet.hom ≫ eL_obj.inv) := rfl
      _ = ((Scheme.Modules.pullback ιW).map b_y ≫ eM.hom ≫ wRet.hom) ≫ eL_obj.inv := by
            simp only [Category.assoc]
      _ = eL_obj.hom ≫ eL_obj.inv := by rw [h']
      _ = 𝟙 _ := eL_obj.hom_inv_id
  let bW := eL_obj.inv ≫ (Scheme.Modules.pullback ιW).map b_y ≫ eM.hom
  let rW := eM.inv ≫ r_b ≫ eL_obj.hom
  have hbW_rW : bW ≫ rW = 𝟙 _ := by
    have h1 := Category.assoc eL_obj.inv ((Scheme.Modules.pullback ιW).map b_y ≫ eM.hom)
      (eM.inv ≫ r_b ≫ eL_obj.hom)
    have h2 := Category.assoc ((Scheme.Modules.pullback ιW).map b_y) eM.hom
      (eM.inv ≫ r_b ≫ eL_obj.hom)
    have hmid : eM.hom ≫ eM.inv ≫ r_b ≫ eL_obj.hom = r_b ≫ eL_obj.hom :=
      (Category.assoc eM.hom eM.inv (r_b ≫ eL_obj.hom)).symm.trans
        ((congrArg (· ≫ (r_b ≫ eL_obj.hom)) eM.hom_inv_id).trans (Category.id_comp _))
    refine h1.trans ((congrArg (eL_obj.inv ≫ ·) (h2.trans ?_)).trans eL_obj.inv_hom_id)
    refine (congrArg ((Scheme.Modules.pullback ιW).map b_y ≫ ·) hmid).trans ?_
    refine (Category.assoc _ r_b eL_obj.hom).symm.trans ?_
    exact (congrArg (· ≫ eL_obj.hom) hr_b).trans (Category.id_comp eL_obj.hom)
  obtain ⟨ρ₀, hρ₀⟩ := sectionOfFLFHom_exists_retraction eL' hbW_rW
  let FM := (FiniteLocallyFreeSheaf.pullback ιW).obj M
  let FL := (FiniteLocallyFreeSheaf.pullback ιW).obj L
  let eD : (Scheme.Modules.pullback ιW).obj L.dual.obj ≅ FL.dual.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιW L.dual).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree (Scheme.Opens.toScheme (W.val : y.base.Opens))).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso ιW L)
  have : M.obj.IsLocallyFree := M.property.1
  have : M.obj.IsQuasicoherent := inferInstance
  have hδ : IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ιW) M.obj L.dual.obj) :=
    inferInstance
  let cmp : (Scheme.Modules.pullback ιW).obj (M ⊗ L.dual).obj ≅ (FM ⊗ FL.dual).obj :=
    (Scheme.Modules.pullback ιW).mapIso
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y.base).ι M L.dual).symm ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ιW) M.obj L.dual.obj) ≪≫
      MonoidalCategory.tensorIso eM eD ≪≫
      Functor.Monoidal.μIso
        (Scheme.Modules.isFiniteLocallyFree (Scheme.Opens.toScheme (W.val : y.base.Opens))).ι
        FM FL.dual
  refine ⟨W, cmp.hom ≫ ρ₀, ?_⟩
  have hpb := sectionOfFLFHom_pullback ιW b_y
  have hassoc1 := (Category.assoc (Scheme.Modules.pullbackObjUnitIso ιW).inv
    ((Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y)) (cmp.hom ≫ ρ₀)).symm
  have hassoc2 := (Category.assoc ((Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y))
    cmp.hom ρ₀).symm
  have hassoc3 := Category.assoc (Scheme.Modules.pullbackObjUnitIso ιW).inv
    ((Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y) ≫ cmp.hom) ρ₀
  have h1 : (Scheme.Modules.pullbackObjUnitIso ιW).inv ≫
        (Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y) ≫ cmp.hom ≫ ρ₀ =
      ((Scheme.Modules.pullbackObjUnitIso ιW).inv ≫
        (Scheme.Modules.pullback ιW).map (sectionOfFLFHom b_y) ≫ cmp.hom) ≫ ρ₀ :=
    hassoc1.trans ((congrArg ((Scheme.Modules.pullbackObjUnitIso ιW).inv ≫ ·) hassoc2).trans
      hassoc3.symm)
  exact h1.trans ((congrArg (· ≫ ρ₀) hpb).trans hρ₀)

/-- Evaluation of a retraction of a section of the unit-pullback at the unit section. -/
private theorem retraction_apply_pullback_section_eq_one_aux {S : Scheme.{u}} (V : S.Opens)
    (N : S.Modules) (φ : 𝟙_ S.Modules ⟶ N)
    (ρ : (Scheme.Modules.pullback V.ι).obj N ⟶ 𝟙_ V.toScheme.Modules)
    (hρ : (Scheme.Modules.pullbackObjUnitIso V.ι).inv ≫
      (Scheme.Modules.pullback V.ι).map φ ≫ ρ = 𝟙 _) :
    ρ.app ⊤ (V.ι.pullbackSectionsLE N V ⊤ (by simp)
      (N.presheaf.map (homOfLE le_top : V ⟶ ⊤).op
        (φ.app ⊤ (1 : S.ringCatSheaf.obj.obj (op ⊤))))) =
      (1 : Γ(V.toScheme, ⊤)) := by
  have hρeq : (Scheme.Modules.pullback V.ι).map φ ≫ ρ =
      (Scheme.Modules.pullbackObjUnitIso V.ι).hom := by
    have hc := congrArg (fun ψ => (Scheme.Modules.pullbackObjUnitIso V.ι).hom ≫ ψ) hρ
    simp only [Iso.hom_inv_id_assoc, Category.comp_id] at hc
    exact hc
  rw [Scheme.Hom.pullbackSectionsLE_map V.ι N ⊤ ⊤ (by simp)]
  have hnat := Scheme.Hom.pullbackSectionsLE_naturality V.ι (𝟙_ S.Modules) ⊤
    (⊤ : V.toScheme.Opens) V.ι.preimage_top.ge φ (1 : S.ringCatSheaf.obj.obj (op ⊤))
  have happ := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app ⊤) hρeq)
    (V.ι.pullbackSectionsLE (𝟙_ S.Modules) ⊤ ⊤ V.ι.preimage_top.ge
      (1 : S.ringCatSheaf.obj.obj (op ⊤)))
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at happ
  rw [hnat, pullbackObjUnitIso_pullbackSectionsLE] at happ
  exact happ.trans (map_one (V.ι.appLE ⊤ ⊤ V.ι.preimage_top.ge).hom)

/-- On any scheme `T`, the coordinate morphism `b_y : L_y ⟶ (q^* E)_y` at a test-scheme point
`y` of `P = P_X(E ⊕ 𝒪_X)` induces a canonical morphism `𝒪_T ⟶ (q^* E)_y ⊗ L_y^∨` via the
dual-tensor isomorphism `L_y^∨ ⊗ (q^* E)_y ≅ Hom(L_y, (q^* E)_y)` and symmetric braiding. -/
def projectiveCompletionTautSectionAtPoint {S : Scheme.{u}}
    (X : StackOver S) (hX : IsDeligneMumford X.X) {r : ℕ}
    (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck) :
    ((stackFiniteLocallyFree_unit (projectiveCompletionProjPair X hX E hE).1.X).pullback y).obj ⟶
      ((stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E)
        (projectiveCompletionTaut X hX E hE).twisting).pullback y).obj :=
  (InvertibleSheaf.trivialObjIsoUnit y.base).hom ≫
    sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX E hE y) ≫
    eqToHom (by rfl)

/-- If the universal section vanishes at a test point `v` of the total space, the underlying
section of the graph point at `v` is the section attached to the zero graph map. -/
theorem projectiveCompletionGraphSection_val_eq_sectionOfQuot_zero {S : Scheme.{u}}
    (X : StackOver S) (hX : IsDeligneMumford X.X) {r : ℕ}
    (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck)
    (hv : bundle.universal.1 (op v) =
      (0 : ((PresheafOfModules.presheaf E.carrier.val ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (op ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v))))) :
    let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
    (projectiveCompletionGraphSection X hX E hE bundle v).1 =
      projectiveCompletionSectionOfQuot X hX E hE x
        (0 : (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base) ⟶
          E.pullback x)
        (projectiveCompletionGraphQuotOf_epi X hX E hE x 0) := by
  intro x
  let F := projectiveCompletionBundle X E
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let Fₑ := stackFiniteLocallyFree_toEtale F
  let hFₑ := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  let D := projectiveBundleTestModule hX Fₑ hFₑ (projectiveBundlePoint x)
  let O_T : FiniteLocallyFreeSheaf x.base :=
    (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
  let sBig := (E.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (bundle.universal.1 (op v))
  let sTop : Γ((E.pullback x).obj, ⊤) :=
    ((Scheme.Modules.pullbackId v.base).hom.app (E.pullback x).obj).val.app (op ⊤) sBig
  let eHom : O_T ⟶ E.pullback x :=
    ObjectProperty.homMk
      ((InvertibleSheaf.trivialObjIsoUnit x.base).hom ≫
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop)
  have hsBig : sBig = 0 := by
    dsimp only [sBig]
    rw [hv]
    exact map_zero _
  have hsTop : sTop = 0 := by
    dsimp only [sTop]
    rw [hsBig]
    exact map_zero _
  have heHom_hom : eHom.hom = 0 := by
    change ((InvertibleSheaf.trivialObjIsoUnit x.base).hom ≫
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop) = 0
    rw [hsTop]
    have hsymm := (Equiv.symm_apply_eq
      (e := (E.pullback x).obj.unitHomEquivTop)).mpr
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_zero
        (M := (E.pullback x).obj)).symm
    rw [hsymm]
    simp
  have heHom : eHom = 0 := by
    rw [← ObjectProperty.homMk_eta eHom, heHom_hom]
    rfl
  have hquot : projectiveCompletionGraphQuot X hX E hE bundle v =
      projectiveCompletionGraphQuotOf X hX E hE x 0 := by
    rw [projectiveCompletionGraphQuot_formula X hX E hE bundle v]
    rw [projectiveCompletionGraphQuotOf_eq X hX E hE x 0]
    dsimp only [x, eHom] at heHom
    rw [heHom]
    rfl
  have hg : (projectiveCompletionGraphSection X hX E hE bundle v).1 =
      @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ x.base
          (dualQuasicoherent O_T).obj (dualQuasicoherent O_T).property)
        (projectiveBundleπ_trivialDual_isIso x.base) ≫
      @Scheme.Modules.projectiveBundleMap.{u} x.base x.base (𝟙 x.base)
        (dualQuasicoherent D).obj (dualQuasicoherent O_T).obj
        (dualQuasicoherent D).property (dualQuasicoherent O_T).property
        (projectiveCompletionGraphQuot X hX E hE bundle v)
        (projectiveCompletionGraphQuot_epi X hX E hE bundle v) := rfl
  rw [hg]
  rw [projectiveCompletionSectionOfQuot_eq X hX E hE x 0
    (projectiveCompletionGraphQuotOf_epi X hX E hE x 0)]
  simp only [hquot, O_T, D]
  rfl

/-- The small étale restriction of `jU^* (q^* E ⊗ 𝒪(1))` on `U = P \ Z₀` is locally free
(of constant rank `r`). -/
theorem projectiveCompletion_compl_isLocallyFree {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
    let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
    let F := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
    let Z₀ := (projectiveCompletionZeroSectionSubstack_exists X hX r E bundle).choose
    let U := (Z₀.openComplement P).1
    let jU := (Z₀.openComplement P).2
    ∀ (hU : IsDeligneMumford U.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack U ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack U),
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left F)).IsLocallyFree := by
  intro P q taut F Z₀ U jU hU
  have hF_rank : ∀ (z : P.X.toSchPseudofunctor.CoGrothendieck) (t : z.base),
      (F.pullback z).rank t = r := by
    intro z t
    change ((stackFiniteLocallyFree_pullback q.left E).pullback z ⊗
      taut.twisting.pullback z).rank t = r
    have h1 : ((stackFiniteLocallyFree_pullback q.left E).pullback z).rank t = r :=
      bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map q.left).obj z) t
    rw [FiniteLocallyFreeSheaf.rank_tensor_apply, h1, taut.twisting_rank_eq z t, mul_one]
  have hRank : ∀ (y : U.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      ((stackFiniteLocallyFree_pullback jU.left F).pullback y).rank t = r :=
    fun y t => stackFiniteLocallyFree_pullback_rank jU.left F r hF_rank y t
  exact stackFiniteLocallyFree_toEtale_isLocallyFree hU.1
    (stackFiniteLocallyFree_pullback jU.left F) r hRank

/-- Over a field `Spec K`, if a test-scheme point `y` of `P = P_X(E ⊕ 𝒪_X)` has vanishing
`E`-coordinate `b_y = 0`, then its `𝒪`-coordinate `a_y = projectiveCompletionCoordAAtPoint y`
is an isomorphism (so `y` lies in the standard affine chart `V ↪ P`) and `y` lies in the
zero-section closed substack `Z₀ = σ(X)`. -/
theorem projectiveCompletion_field_point_in_Z₀_of_coordB_eq_zero {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    {L : Type u} [Field L]
    (y : (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1.X.toSchPseudofunctor.obj
      ⟨op (Spec (CommRingCat.of L))⟩)
    (hb0 : projectiveCompletionCoordBAtPoint X hX.1 E bundle.rank_eq
      ⟨Spec (CommRingCat.of L), y⟩ = 0) :
    (projectiveCompletionZeroSectionSubstack_exists X hX r E bundle).choose.objects.prop
      ⟨op (Spec (CommRingCat.of L))⟩ y := by
  let T := Spec (CommRingCat.of L)
  let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
  let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
  let F := projectiveCompletionBundle X E
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF := stackFiniteLocallyFree_biprod_unit_rank E bundle.rank_eq
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX.1 F (r + 1) hF
  let pt : P.X.toSchPseudofunctor.CoGrothendieck := ⟨T, y⟩
  let x : X.X.toSchPseudofunctor.CoGrothendieck := stackProjTestPoint X hX.1 F_et hF_et pt
  let s : (stackProjectiveBundleSections hX.1 F_et hF_et).obj (op x) :=
    stackProjTestSection X hX.1 F_et hF_et pt
  have hpt : projectiveCompletionPointOfSection X hX.1 E bundle.rank_eq x s = pt := by
    rfl
  have hIncl_mono : Mono (tautologicalInclAtPoint X hX.1 F hF pt) := by
    rw [tautologicalInclAtPoint_eq X hX.1 F hF pt]
    exact mono_schemeTautologicalInclAtSection_comp (T := pt.base)
      (projectiveBundleTestModule hX.1 F_et hF_et (projectiveBundlePoint x))
      (stackProjTestSection X hX.1 F_et hF_et pt).1
      (stackProjTestSection X hX.1 F_et hF_et pt).2
      (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX.1 F hF x).hom.hom
      ((Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso
        (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX.1 F hF x)).isIso_hom
  have hinv_line : SheafOfModules.isInvertible pt.base
      ((projectiveCompletionTaut X hX.1 E bundle.rank_eq).line.pullback pt).obj := by
    change SheafOfModules.isInvertible pt.base
      (tautologicalLineObj X hX.1 F_et hF_et pt).obj
    unfold tautologicalLineObj
    erw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact ((InvertibleSheaf.pullback _).obj (schemeTautologicalLine _)).property
  have hinv_unit : SheafOfModules.isInvertible pt.base
      ((InvertibleSheaf.toFiniteLocallyFree pt.base).obj
        (InvertibleSheaf.trivial pt.base)).obj := by
    simpa using (InvertibleSheaf.trivial pt.base).property
  have hInChart_pt : IsIso (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt) := by
    have hA_ne : projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt ≠ 0 := by
      intro hA0
      have hincl0 : tautologicalInclAtPoint X hX.1 F hF pt = 0 := by
        let j : tautologicalLineObj X hX.1 F_et hF_et pt ⟶ F.pullback x :=
          ObjectProperty.homMk (tautologicalInclAtPoint X hX.1 F hF pt)
        have hj_hom : j.hom = tautologicalInclAtPoint X hX.1 F hF pt := rfl
        have hj0 : j = 0 := by
          apply biprod.hom_ext
          · have hcomp : (j ≫ (biprod.fst : F.pullback x ⟶ E.pullback x)).hom = 0 := by
              change tautologicalInclAtPoint X hX.1 F hF pt ≫
                (biprod.fst : F.pullback x ⟶ E.pullback x).hom = 0
              exact (projectiveCompletionCoordBAtPoint_eq X hX.1 E bundle.rank_eq pt).symm.trans hb0
            rw [← ObjectProperty.homMk_eta (j ≫ (biprod.fst : F.pullback x ⟶ E.pullback x)),
              hcomp]
            simp
          · have hcomp : (j ≫ (biprod.snd : F.pullback x ⟶
                ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
                  (InvertibleSheaf.trivial x.base)))).hom = 0 := by
              change tautologicalInclAtPoint X hX.1 F hF pt ≫
                (biprod.snd : F.pullback x ⟶
                  ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
                    (InvertibleSheaf.trivial x.base))).hom = 0
              rw [← projectiveCompletionCoordAAtPoint_eq X hX.1 E bundle.rank_eq pt, hA0]
            rw [← ObjectProperty.homMk_eta (j ≫ (biprod.snd : F.pullback x ⟶
                ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
                  (InvertibleSheaf.trivial x.base)))), hcomp]
            simp
        have hj_eq := congrArg (fun k => k.hom) hj0
        have hzero_hom : ((0 : tautologicalLineObj X hX.1 F_et hF_et pt ⟶ F.pullback x)).hom =
            (0 : (tautologicalLineObj X hX.1 F_et hF_et pt).obj ⟶ (F.pullback x).obj) := rfl
        simpa only [hj_hom, hzero_hom] using hj_eq
      haveI : Mono (tautologicalInclAtPoint X hX.1 F hF pt) := hIncl_mono
      have hid0 : (𝟙 ((tautologicalLineObj X hX.1 F_et hF_et pt).obj)) = 0 := by
        have hcancel : (𝟙 ((tautologicalLineObj X hX.1 F_et hF_et pt).obj)) ≫
              tautologicalInclAtPoint X hX.1 F hF pt =
            (0 : (tautologicalLineObj X hX.1 F_et hF_et pt).obj ⟶
              (tautologicalLineObj X hX.1 F_et hF_et pt).obj) ≫
              tautologicalInclAtPoint X hX.1 F hF pt := by
          simp [hincl0]
        exact (cancel_mono (tautologicalInclAtPoint X hX.1 F hF pt)).mp hcancel
      haveI : SheafOfModules.isInvertible pt.base
          (tautologicalLineObj X hX.1 F_et hF_et pt).obj := by
        change SheafOfModules.isInvertible pt.base
          ((projectiveCompletionTaut X hX.1 E bundle.rank_eq).line.pullback pt).obj
        exact hinv_line
      haveI : SheafOfModules.isInvertible pt.base
          ((InvertibleSheaf.toFiniteLocallyFree pt.base).obj
            (InvertibleSheaf.trivial pt.base)).obj := hinv_unit
      have hid_ne : (𝟙 ((tautologicalLineObj X hX.1 F_et hF_et pt).obj)) ≠ 0 :=
        (projectiveCompletion_isIso_iff_ne_zero_specField
          (𝟙 ((tautologicalLineObj X hX.1 F_et hF_et pt).obj))).mp inferInstance
      exact hid_ne hid0
    haveI : SheafOfModules.isInvertible pt.base
        ((projectiveCompletionTaut X hX.1 E bundle.rank_eq).line.pullback pt).obj := hinv_line
    haveI : SheafOfModules.isInvertible pt.base
        ((InvertibleSheaf.toFiniteLocallyFree pt.base).obj
          (InvertibleSheaf.trivial pt.base)).obj := hinv_unit
    exact (projectiveCompletion_isIso_iff_ne_zero_specField
      (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt)).mpr hA_ne
  have hInChart : projectiveCompletionInAffineChart X hX.1 E bundle.rank_eq x s := by
    unfold projectiveCompletionInAffineChart
    exact hInChart_pt
  obtain ⟨eHom, hinc⟩ :=
    projectiveCompletionTautInclAtPoint_eq_lift X hX.1 E bundle.rank_eq x s hInChart
  obtain ⟨hq, hpq, hsTau, hGraph⟩ :=
    projectiveCompletionAffineChart_pre_aux X hX.1 E bundle.rank_eq x s hInChart eHom
  have hs_eq : s.1 = projectiveCompletionSectionOfQuot X hX.1 E bundle.rank_eq x eHom
      (projectiveCompletionGraphQuotOf_epi X hX.1 E bundle.rank_eq x eHom) :=
    projectiveCompletionSectionOfQuot_eq_of_tautIncl_aux X hX.1 E bundle.rank_eq x s hInChart
      eHom hinc hq hpq hsTau hGraph
  have hfst : (biprod.lift eHom (𝟙 _) :
        ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
          (InvertibleSheaf.trivial x.base)) ⟶ F.pullback x).hom ≫
      (biprod.fst : F.pullback x ⟶ E.pullback x).hom = eHom.hom := by
    have h := biprod.lift_fst eHom
      (𝟙 ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
        (InvertibleSheaf.trivial x.base)))
    exact congrArg (fun k => k.hom) h
  have hprod : projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt ≫
      eHom.hom = 0 := by
    have hinc' : tautologicalInclAtPoint X hX.1 F hF pt =
        projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt ≫
          (biprod.lift eHom (𝟙 _) :
            ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
              (InvertibleSheaf.trivial x.base)) ⟶ F.pullback x).hom := hinc
    calc
      projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt ≫ eHom.hom
          = projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt ≫
              ((biprod.lift eHom (𝟙 _) :
                ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
                  (InvertibleSheaf.trivial x.base)) ⟶ F.pullback x).hom ≫
                (biprod.fst : F.pullback x ⟶ E.pullback x).hom) := by rw [hfst]
      _ = (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt ≫
              (biprod.lift eHom (𝟙 _) :
                ((InvertibleSheaf.toFiniteLocallyFree x.base).obj
                  (InvertibleSheaf.trivial x.base)) ⟶ F.pullback x).hom) ≫
              (biprod.fst : F.pullback x ⟶ E.pullback x).hom := by rw [Category.assoc]
      _ = tautologicalInclAtPoint X hX.1 F hF pt ≫
              (biprod.fst : F.pullback x ⟶ E.pullback x).hom := by rw [← hinc']
      _ = projectiveCompletionCoordBAtPoint X hX.1 E bundle.rank_eq pt :=
            (projectiveCompletionCoordBAtPoint_eq X hX.1 E bundle.rank_eq pt).symm
      _ = 0 := hb0
  have heHom_hom : eHom.hom = 0 := by
    have h2 := congrArg
      (fun m => (inv (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt)) ≫ m) hprod
    haveI : IsIso (projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq pt) := hInChart_pt
    simpa [Category.assoc] using h2
  have heHom : eHom = 0 := by
    rw [← ObjectProperty.homMk_eta eHom, heHom_hom]
    rfl
  have hs_eq0 : s.1 = projectiveCompletionSectionOfQuot X hX.1 E bundle.rank_eq x 0
      (projectiveCompletionGraphQuotOf_epi X hX.1 E bundle.rank_eq x 0) := by
    simpa [heHom] using hs_eq
  let v₀ : bundle.total.toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map bundle.zero).obj x
  let x' : X.X.toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v₀
  have hx' : x' = x := by
    have hz : bundle.zero.vcomp bundle.proj =
        Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor := by
      simpa using bundle.proj_zero
    calc
      x' = (Pseudofunctor.CoGrothendieck.map (bundle.zero.vcomp bundle.proj)).obj x :=
        (congrArg (fun F => F.obj x)
          (Pseudofunctor.CoGrothendieck.map_comp_eq bundle.zero bundle.proj)).symm
      _ = (Pseudofunctor.CoGrothendieck.map
            (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor)).obj x := by rw [hz]
      _ = x := rfl
  have hgraph_val : (projectiveCompletionGraphSection X hX.1 E bundle.rank_eq bundle v₀).1 =
      projectiveCompletionSectionOfQuot X hX.1 E bundle.rank_eq x' 0
        (projectiveCompletionGraphQuotOf_epi X hX.1 E bundle.rank_eq x' 0) :=
    projectiveCompletionGraphSection_val_eq_sectionOfQuot_zero X hX.1 E bundle.rank_eq bundle v₀
      (bundle.zero_universal x)
  have transport_val : ∀ {z : X.X.toSchPseudofunctor.CoGrothendieck} (h : z = x)
      (g : (stackProjectiveBundleSections hX.1 F_et hF_et).obj (op z)),
      g.1 = projectiveCompletionSectionOfQuot X hX.1 E bundle.rank_eq z 0
          (projectiveCompletionGraphQuotOf_epi X hX.1 E bundle.rank_eq z 0) →
      (eqToHom (congrArg (fun w =>
        (stackProjectiveBundleSections hX.1 F_et hF_et).obj (op w)) h) g).1 =
        projectiveCompletionSectionOfQuot X hX.1 E bundle.rank_eq x 0
          (projectiveCompletionGraphQuotOf_epi X hX.1 E bundle.rank_eq x 0) := by
    intro z h g hg
    subst h
    simpa using hg
  have hcast_eq : eqToHom (congrArg (fun w =>
      (stackProjectiveBundleSections hX.1 F_et hF_et).obj (op w)) hx')
        (projectiveCompletionGraphSection X hX.1 E bundle.rank_eq bundle v₀) = s := by
    apply Subtype.ext
    rw [transport_val hx' _ hgraph_val, ← hs_eq0]
  have point_eq_from_cast : ∀ {z : X.X.toSchPseudofunctor.CoGrothendieck}
      (h : z = x)
      (g : (stackProjectiveBundleSections hX.1 F_et hF_et).obj (op z)),
      eqToHom (congrArg (fun w =>
        (stackProjectiveBundleSections hX.1 F_et hF_et).obj (op w)) h) g = s →
      projectiveCompletionPointOfSection X hX.1 E bundle.rank_eq z g =
        projectiveCompletionPointOfSection X hX.1 E bundle.rank_eq x s := by
    intro z h g hg
    subst h
    have hg' : g = s := by simpa using hg
    rw [hg']
  let σ := projectiveCompletionSectionSigma X hX.1 E bundle.rank_eq bundle
  have hσpt : (⟨T, (σ.left.app ⟨op T⟩).toFunctor.obj x.fiber⟩ :
      P.X.toSchPseudofunctor.CoGrothendieck) =
      projectiveCompletionPointOfSection X hX.1 E bundle.rank_eq x'
        (projectiveCompletionGraphSection X hX.1 E bundle.rank_eq bundle v₀) := rfl
  have hpoint_eq : projectiveCompletionPointOfSection X hX.1 E bundle.rank_eq x'
        (projectiveCompletionGraphSection X hX.1 E bundle.rank_eq bundle v₀) =
      projectiveCompletionPointOfSection X hX.1 E bundle.rank_eq x s :=
    point_eq_from_cast hx' _ hcast_eq
  have hσy : (σ.left.app ⟨op T⟩).toFunctor.obj x.fiber = y := by
    have h1 : (⟨T, (σ.left.app ⟨op T⟩).toFunctor.obj x.fiber⟩ :
        P.X.toSchPseudofunctor.CoGrothendieck) =
        projectiveCompletionPointOfSection X hX.1 E bundle.rank_eq x s :=
      hσpt.trans hpoint_eq
    have hpair : (⟨T, (σ.left.app ⟨op T⟩).toFunctor.obj x.fiber⟩ :
        P.X.toSchPseudofunctor.CoGrothendieck) =
        (⟨T, y⟩ : P.X.toSchPseudofunctor.CoGrothendieck) :=
      h1.trans hpt
    have hfiber : ∀ {a b : P.X.toSchPseudofunctor.obj ⟨op T⟩},
        (⟨T, a⟩ : P.X.toSchPseudofunctor.CoGrothendieck) = ⟨T, b⟩ → a = b := by
      intro a b h
      cases h
      rfl
    exact hfiber hpair
  let hZ₀Ex := projectiveCompletionZeroSectionSubstack_exists X hX r E bundle
  change hZ₀Ex.choose.objects.prop ⟨op T⟩ y
  exact (hZ₀Ex.choose_spec.choose_spec.2.2 T y).2 ⟨x.fiber, ⟨eqToIso hσy⟩⟩

/-- The dual of the coordinate `b_y` is an epimorphism on an open complement of the zero
section, because it is nonzero at every field point. -/
private theorem projectiveCompletion_coordB_dual_epi
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (y : (projectiveCompletionProjPair X hX.1 E hE).1.X.toSchPseudofunctor.CoGrothendieck)
    (hopen : ∀ (L : Type u) [Field L] (f : Spec (CommRingCat.of L) ⟶ y.base),
      ¬ (projectiveCompletionZeroSectionSubstack_exists X hX r E bundle).choose.objects.prop
        ⟨op (Spec (CommRingCat.of L))⟩
        (((projectiveCompletionProjPair X hX.1 E hE).1.X.toSchPseudofunctor.map
          f.op.toLoc).toFunctor.obj (y.fiber))) :
    Epi (FiniteLocallyFreeSheaf.dualFunctor.map
      (ObjectProperty.homMk (projectiveCompletionCoordBAtPoint X hX.1 E hE y)).op).hom := by
  let P := (projectiveCompletionProjPair X hX.1 E hE).1
  let taut := projectiveCompletionTaut X hX.1 E hE
  let L : FiniteLocallyFreeSheaf y.base := taut.line.pullback y
  let M : FiniteLocallyFreeSheaf y.base :=
    ((stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX.1 E hE).2.left E).pullback y)
  let b_y := projectiveCompletionCoordBAtPoint X hX.1 E hE y
  let bf : L ⟶ M := ObjectProperty.homMk b_y
  let Qf : M.dual ⟶ L.dual := FiniteLocallyFreeSheaf.dualFunctor.map bf.op
  haveI hMdualQC : M.dual.obj.IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree M.dual.obj M.dual.property
  haveI hLdualQC : L.dual.obj.IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree L.dual.obj L.dual.property
  haveI hLdualInv : SheafOfModules.isInvertible y.base L.dual.obj := by
    rw [FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one]
    intro t
    rw [FiniteLocallyFreeSheaf.rank_dual_apply]
    exact taut.line_rank_eq y t
  apply epi_of_residueField_pullbacks_epi M.dual.obj L.dual.obj Qf.hom
  intro t
  let κ := y.base.residueField t
  let S := Spec (CommRingCat.of κ)
  let ft : S ⟶ y.base := y.base.fromSpecResidueField t
  haveI : SheafOfModules.isInvertible S ((Scheme.Modules.pullback ft).obj L.dual.obj) :=
    inferInstance
  apply epi_specField_of_ne_zero ((Scheme.Modules.pullback ft).map Qf.hom)
  intro hzero
  let y_f : P.X.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber ft
  let a : y_f ⟶ y := Pseudofunctor.CoGrothendieck.cartesianLift y.fiber ft
  have hb_ne : projectiveCompletionCoordBAtPoint X hX.1 E hE y_f ≠ 0 := by
    intro hb0
    exact hopen κ ft
      (projectiveCompletion_field_point_in_Z₀_of_coordB_eq_zero X hX r E bundle y_f.fiber hb0)
  have hdual_pull_zero : (FiniteLocallyFreeSheaf.pullback ft).map Qf = 0 := by
    apply ObjectProperty.hom_ext
    change ((FiniteLocallyFreeSheaf.pullback ft).map Qf).hom = 0
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]
    have hQf : (Scheme.Modules.pullback ft).map Qf.hom = 0 := by
      exact hzero
    rw [hQf]
    simp
  have hnat := FiniteLocallyFreeSheaf.pullbackDualIso_naturality (f := ft) (g := bf)
  have hdual_bf_zero : FiniteLocallyFreeSheaf.dualFunctor.map
      ((FiniteLocallyFreeSheaf.pullback ft).map bf).op = 0 := by
    have h' : (FiniteLocallyFreeSheaf.pullback ft).map
        (FiniteLocallyFreeSheaf.dualFunctor.map bf.op) = 0 := by
      simpa [Qf] using hdual_pull_zero
    have h2 : (FiniteLocallyFreeSheaf.pullbackDualIso ft M).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback ft).map bf).op = 0 := by
      have hh := hnat
      rw [h'] at hh
      simpa using hh.symm
    have h3 := congrArg (fun k => (FiniteLocallyFreeSheaf.pullbackDualIso ft M).inv ≫ k) h2
    simpa using h3
  let bf_S := (FiniteLocallyFreeSheaf.pullback ft).map bf
  have hbf_S_zero : bf_S = 0 := by
    let M_S := (FiniteLocallyFreeSheaf.pullback ft).obj M
    have h3 : FiniteLocallyFreeSheaf.dualFunctor.map bf_S.op = 0 := by
      exact hdual_bf_zero
    have h5 : FiniteLocallyFreeSheaf.dualFunctor.map
        ((FiniteLocallyFreeSheaf.dualFunctor.map bf_S.op).op) = 0 := by
      rw [h3]
      apply ObjectProperty.hom_ext
      rw [FiniteLocallyFreeSheaf.dualFunctor_map_hom]
      exact MonoidalClosed.pre_app_zero _
    have hnat_eval := FiniteLocallyFreeSheaf.evalIso_naturality bf_S
    rw [h5] at hnat_eval
    have h7 : bf_S ≫ (FiniteLocallyFreeSheaf.evalIso M_S).hom = 0 := by
      simpa using hnat_eval
    have h8 := congrArg (fun k => k ≫ (FiniteLocallyFreeSheaf.evalIso M_S).inv) h7
    simpa using h8
  have hmapscheme : (Scheme.Modules.pullback ft).map b_y = 0 := by
    let eL := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ft L).symm
    let eM := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ft M).symm
    have h0 := congrArg (fun k => k.hom) hbf_S_zero
    have h0' : eL.inv ≫ (Scheme.Modules.pullback ft).map b_y ≫ eM.hom = 0 := by
      simpa [eL, eM, bf_S, bf, FiniteLocallyFreeSheaf.pullback_map_hom] using h0
    have hc := congrArg (fun k => eL.hom ≫ k ≫ eM.inv) h0'
    simpa [eL, eM, Category.assoc] using hc
  have hyf_zero : projectiveCompletionCoordBAtPoint X hX.1 E hE y_f = 0 := by
    have hbc := projectiveCompletion_coordBAtPoint_baseChange_eq X hX.1 E hE a
    have hbase : a.base = ft := rfl
    have hmapscheme' : (Scheme.Modules.pullback a.base).map b_y = 0 := by
      simpa [hbase] using hmapscheme
    rw [hmapscheme'] at hbc
    have hbc0 : (stackFiniteLocallyFree_trans taut.line a).hom.hom ≫
        projectiveCompletionCoordBAtPoint X hX.1 E hE y_f = 0 := by
      simpa using hbc
    haveI : IsIso (stackFiniteLocallyFree_trans taut.line a).hom.hom := by
      infer_instance
    exact (cancel_epi (stackFiniteLocallyFree_trans taut.line a).hom.hom).mp
      (by simpa using hbc0)
  exact hb_ne hyf_zero

/-- The dual presentation and the twisting presentation of `q^* E ⊗ 𝒪(1)` agree. -/
private theorem projectiveCompletionTensorDual_eq_twisting
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X) {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r) :
    projectiveCompletionTensorDual X hX E hE =
      stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback
          (projectiveCompletionProjPair X hX E hE).2.left E)
        (projectiveCompletionTaut X hX E hE).twisting := by
  have htw : stackFiniteLocallyFree_dual (projectiveCompletionTaut X hX E hE).line =
      (projectiveCompletionTaut X hX E hE).twisting :=
    (congrArg stackFiniteLocallyFree_dual
        (projectiveCompletionTaut X hX E hE).line_eq).trans
      (projectiveCompletionTaut X hX E hE).twisting_eq.symm
  exact congrArg (fun T =>
    stackFiniteLocallyFree_tensor
      (stackFiniteLocallyFree_pullback
        (projectiveCompletionProjPair X hX E hE).2.left E) T) htw

attribute [local instance] CategoryTheory.uliftCategory

/-- Unfold the compatibility predicate `IsPullbackSectionFamily` into its pointwise
equations, keeping the coefficient module abstract so elaboration stays cheap. -/
private theorem pullbackSectionFamily_pi {Z : StackInGroupoids.{u}}
    {F : StackFiniteLocallyFreeModule Z}
    {σ : ∀ x : Z.toSchPseudofunctor.CoGrothendieck, F.carrier.val.obj (op x)}
    (hσ : IsPullbackSectionFamily F σ) :
    ∀ {x' x : Z.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x),
      F.carrier.val.map f.op (σ x) = σ x' := by
  intro x' x f
  exact (isPullbackSectionFamily_iff F σ).mp hσ (x' := x') (x := x) f

/-- Version of `isNowhereVanishing_of_globalSection_and_pullback_retraction` taking the
compatibility hypothesis in the named predicate form `IsPullbackSectionFamily`. Keeping the
module abstract here avoids a costly definitional comparison at the concrete section family. -/
private theorem isNowhereVanishing_of_sectionFamily {S : Scheme.{u}} (Z : StackOver S)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (FH : StackFiniteLocallyFreeModule Z.X)
    (hlf : (stackFiniteLocallyFree_toEtale FH).IsLocallyFree)
    (σ : ∀ x : Z.X.toSchPseudofunctor.CoGrothendieck, FH.carrier.val.obj (op x))
    (hσ : IsPullbackSectionFamily FH σ)
    (hloc : ∀ (U : Scheme.{u})
      (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans
        Z.X.toSchPseudofunctor)
      (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (p : U),
      let x_U := chartTestPoint U u
      ∃ (W : TopologicalSpace.OpenNhds p)
        (ρ_W : (Scheme.Modules.pullback (Scheme.Opens.ι (W.val : U.Opens))).obj
          (FH.pullback x_U).obj ⟶
          𝟙_ (Scheme.Opens.toScheme (W.val : U.Opens)).Modules),
        ρ_W.app ⊤ ((Scheme.Opens.ι (W.val : U.Opens)).pullbackSectionsLE (FH.pullback x_U).obj
          W.val ⊤ (by simp)
          ((FH.pullback x_U).obj.presheaf.map (homOfLE le_top : (W.val : U.Opens) ⟶ ⊤).op
            (((Scheme.Modules.pullbackId U).hom.app (FH.pullback x_U).obj).val.app (op ⊤)
              ((FH.pullbackIso x_U).hom.app (op (Over.mk (𝟙 x_U))) (σ x_U))))) =
          (1 : Γ((Scheme.Opens.toScheme (W.val : U.Opens)), ⊤))) :
    ∃ ξ : (stackFiniteLocallyFree_toEtale FH).sections,
      IsNowhereVanishing ⟨Z, hZ⟩ ⟨stackFiniteLocallyFree_toEtale FH, hlf⟩ ξ :=
  isNowhereVanishing_of_globalSection_and_pullback_retraction Z hZ FH hlf σ
    (pullbackSectionFamily_pi hσ) hloc

/-- The slice comparison isomorphism of the pullback module at a point `x` agrees with
that of the original module at the image point of `x`. -/
private theorem pullbackIso_hom_app_eq {P_X Z : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom Z P_X)
    (F : StackFiniteLocallyFreeModule P_X)
    (x : Z.toSchPseudofunctor.CoGrothendieck) :
    ((stackFiniteLocallyFree_pullback i F).pullbackIso x).hom.app
        (op (Over.mk (𝟙 x))) =
      (F.pullbackIso ((Pseudofunctor.CoGrothendieck.map i).obj x)).hom.app
        (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map i).obj x)))) := by
  let y := (Pseudofunctor.CoGrothendieck.map i).obj x
  show (F.pullbackIso y).hom.app
      (op (Over.mk ((Pseudofunctor.CoGrothendieck.map i).map (𝟙 x)))) =
    (F.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))
  congr 3
  exact (Pseudofunctor.CoGrothendieck.map i).map_id x

/-- Schema realization of a pulled-back module is computed at the image point. -/
private theorem pullback_obj_eq {Z Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z Y) (F : StackFiniteLocallyFreeModule Y)
    (x : Z.toSchPseudofunctor.CoGrothendieck) :
    (stackFiniteLocallyFree_pullback p F).pullback x =
      F.pullback ((Pseudofunctor.CoGrothendieck.map p).obj x) := rfl

/-- Cancellation for an isomorphism of presheaves of modules applied to a section. -/
private theorem presheafOfModules_iso_hom_inv_app_apply {C : Type u} [Category.{v, u} C]
    {R : Cᵒᵖ ⥤ RingCat.{w}} {M N : PresheafOfModules.{z} R} (e : M ≅ N) (X : Cᵒᵖ)
    (s : N.obj X) :
    (ConcreteCategory.hom (e.hom.app X)) ((ConcreteCategory.hom (e.inv.app X)) s) = s := by
  calc
    ConcreteCategory.hom (e.hom.app X) (ConcreteCategory.hom (e.inv.app X) s)
        = ConcreteCategory.hom ((e.inv ≫ e.hom).app X) s := by
          rw [PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
    _ = ConcreteCategory.hom (((𝟙 N : N ⟶ N)).app X) s := by rw [e.inv_hom_id]
    _ = s := by
          rw [PresheafOfModules.id_app]
          exact ConcreteCategory.id_apply s

/-- Cancellation for an isomorphism of sheaves of modules applied to a section. -/
private theorem pullbackId_hom_inv_val_app {S : Scheme.{u}} (M : S.Modules) (U : S.Opens)
    (s : ((𝟭 S.Modules).obj M).val.obj (op U)) :
    ConcreteCategory.hom (((Scheme.Modules.pullbackId S).hom.app M).val.app (op U))
      (ConcreteCategory.hom (((Scheme.Modules.pullbackId S).inv.app M).val.app (op U)) s) = s := by
  have h := (Scheme.Modules.sectionsLinearEquiv ((Scheme.Modules.pullbackId S).app M) U).apply_symm_apply s
  rw [Scheme.Modules.sectionsLinearEquiv_apply,
      Scheme.Modules.sectionsLinearEquiv_symm_apply] at h
  rw [CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv] at h
  simpa only [Scheme.Modules.Hom.app_apply] using h

private theorem projectiveCompletion_compl_section {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let Z₀ := (projectiveCompletionZeroSectionSubstack_exists X hX r E bundle).choose
    let U := (Z₀.openComplement P).1
    let jU := (Z₀.openComplement P).2
    ∀ (hU : IsDeligneMumford U.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack U ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack U),
      ∃ (ξ : (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left
                (projectiveCompletionTensorDual X hX.1 E bundle.rank_eq))).sections)
        (hlf : (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left
                (projectiveCompletionTensorDual X hX.1 E bundle.rank_eq))).IsLocallyFree),
        IsNowhereVanishing ⟨U, hU⟩
          ⟨stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left
            (projectiveCompletionTensorDual X hX.1 E bundle.rank_eq)), hlf⟩ ξ := by
  intro P Z₀ U jU hU
  have hlf : (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left
      (projectiveCompletionTensorDual X hX.1 E bundle.rank_eq))).IsLocallyFree := by
    have h0 := projectiveCompletion_compl_isLocallyFree X hX r E bundle hU
    rw [← projectiveCompletionTensorDual_eq_twisting X hX.1 E bundle.rank_eq] at h0
    exact h0
  obtain ⟨σ, hσ, hσ_eq⟩ :=
    pullback_section_family_projectiveCompletion (Z := U.X) X hX.1 E bundle.rank_eq jU.left
  have hres := isNowhereVanishing_of_sectionFamily U hU
    (stackFiniteLocallyFree_pullback jU.left
      (projectiveCompletionTensorDual X hX.1 E bundle.rank_eq)) hlf σ hσ
    (by
          intro T u hu p
          have hopen : ∀ (L : Type u) [Field L]
              (f : Spec (CommRingCat.of L) ⟶ ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u)).base),
              ¬ (projectiveCompletionZeroSectionSubstack_exists X hX r E bundle).choose.objects.prop
                ⟨op (Spec (CommRingCat.of L))⟩
                (((projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1.X.toSchPseudofunctor.map
                  f.op.toLoc).toFunctor.obj (((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u)).fiber)) := by
            intro L _ f
            exact (chartTestPoint T u).fiber.property L f
          have hEpi := projectiveCompletion_coordB_dual_epi X hX E bundle.rank_eq bundle ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u)) hopen
          obtain ⟨W, ρ_W, hρ_W⟩ :=
            projectiveCompletion_coordB_local_retraction_of_dual_epi X hX.1 E bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u)) hEpi p
          refine ⟨W, ρ_W, ?_⟩
          have hσval := hσ_eq (chartTestPoint T u)
          rw [hσval]
          have hunit := Scheme.Modules.unitHomEquivTop_apply
            (M := ((projectiveCompletionTensorDual X hX.1 E bundle.rank_eq).pullback ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u))).obj)
            (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX.1 E bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u))))
          have hpb : Scheme.Modules.pullbackId (((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u))).base = Scheme.Modules.pullbackId T := rfl
          simp only [pullbackIso_hom_app_eq, pullback_obj_eq, hpb,
            CategoryTheory.Functor.id_obj]
          have hpullCancel := presheafOfModules_iso_hom_inv_app_apply
            ((projectiveCompletionTensorDual X hX.1 E bundle.rank_eq).pullbackIso ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u)))
            (op (Over.mk (𝟙 ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u)))))
            (ConcreteCategory.hom (((Scheme.Modules.pullbackId T).inv.app ((projectiveCompletionTensorDual X hX.1 E bundle.rank_eq).pullback ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u))).obj).val.app (op ⊤)) (Scheme.Modules.unitHomEquivTop ((projectiveCompletionTensorDual X hX.1 E bundle.rank_eq).pullback ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u))).obj (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX.1 E bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u))))))
          erw [hpullCancel]
          have hpbCancel := pullbackId_hom_inv_val_app (S := T) ((projectiveCompletionTensorDual X hX.1 E bundle.rank_eq).pullback ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u))).obj (⊤ : T.Opens) (Scheme.Modules.unitHomEquivTop ((projectiveCompletionTensorDual X hX.1 E bundle.rank_eq).pullback ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u))).obj (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX.1 E bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u)))))
          erw [hpbCancel]
          rw [hunit]
          exact retraction_apply_pullback_section_eq_one_aux (W.val : T.Opens) _
            (sectionOfFLFHom (projectiveCompletionCoordBAtPoint X hX.1 E bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map jU.left).obj (chartTestPoint T u)))) ρ_W hρ_W)
  obtain ⟨ξ, hξ⟩ := hres
  exact ⟨ξ, hlf, hξ⟩

theorem projectiveCompletion_compl_nowhere_vanishing {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let P := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let q := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
    let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
    let F := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
    let Z₀ := (projectiveCompletionZeroSectionSubstack_exists X hX r E bundle).choose
    let U := (Z₀.openComplement P).1
    let jU := (Z₀.openComplement P).2
    ∀ (hU : IsDeligneMumford U.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack U ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack U),
      ∃ (ξ : (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left F)).sections)
        (hlf : (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left F)).IsLocallyFree),
        IsNowhereVanishing ⟨U, hU⟩
          ⟨stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback jU.left F), hlf⟩ ξ := by
  intro P q taut F Z₀ U jU hU
  have hF : projectiveCompletionTensorDual X hX.1 E bundle.rank_eq = F :=
    projectiveCompletionTensorDual_eq_twisting X hX.1 E bundle.rank_eq
  rw [← hF]
  exact projectiveCompletion_compl_section X hX r E bundle hU

/-- Unconditional Fulton Corollary 6.3 (`0^!_E ((s₀)_* α) = c_r(E) ∩ α`) on a separated
finite-type Deligne–Mumford stack. -/
theorem zeroSection_selfIntersection_eq_topChern {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford (bundleTotalSpace (W := X) hX.1 bundle).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (bundleTotalSpace (W := X) hX.1 bundle) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (bundleTotalSpace (W := X) hX.1 bundle))
    (hπFlat : IsFlatMorphismDMStacks (bundleProj (W := X) hX.1 bundle).left)
    (hπDim : IsPureRelativeDimensionDMStacks (bundleProj (W := X) hX.1 bundle).left r)
    (hs₀Proper : IsProperMorphismDMStacks hX hV (vectorBundleZeroSectionOver X hX.1 E bundle))
    (d : ℤ) (α : rationalChowGroup X.X d) :
    rationalChowZeroSectionGysin X hX r E bundle hV hπFlat hπDim (d - (r : ℤ))
      (rationalChowReindex (by omega)
        (chowProperPushforward K d hX hV (vectorBundleZeroSectionOver X hX.1 E bundle) hs₀Proper α)) =
    chernOperationsDMStacks X hX E r bundle.rank_eq r d α :=
  zeroSection_selfIntersection_of_compl_sec X hX r E bundle hV hπFlat hπDim hs₀Proper
    (projectiveCompletion_compl_nowhere_vanishing X hX r E bundle) d α

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_unit_rank
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_locus
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.zero_substack_mem
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.projective_bundle_chow_decomposition
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.chow_iso_push_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The trivial rank-`m` Cartesian finite locally free module on a stack over `S`,
built recursively from `stackFiniteLocallyFree_zero`, `stackFiniteLocallyFree_unit`,
and `projectiveCompletionBundle`. -/
def trivBundle {S : Scheme.{u}} (Y : StackOver S) : ℕ → StackFiniteLocallyFreeModule Y.X
  | 0 => stackFiniteLocallyFree_zero Y.X
  | 1 => stackFiniteLocallyFree_unit Y.X
  | n + 2 => projectiveCompletionBundle Y (trivBundle Y (n + 1))

/-- Unfolding equation for `trivBundle Y 1`. -/
theorem trivBundle_one {S : Scheme.{u}} (Y : StackOver S) :
    trivBundle Y 1 = stackFiniteLocallyFree_unit Y.X := by rfl

/-- `trivBundle Y m` has constant rank `m` at every point of every test scheme. -/
theorem trivBundle_rank {S : Scheme.{u}} (Y : StackOver S) (m : ℕ)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    ((trivBundle Y m).pullback x).rank t = m := by
  match m with
  | 0 =>
    exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
      (stackFiniteLocallyFree_zero_pullback_obj_isZero x) t
  | 1 =>
    exact stackFiniteLocallyFree_unit_rank Y.X x t
  | n + 2 =>
    exact stackFiniteLocallyFree_biprod_unit_rank (trivBundle Y (n + 1))
      (trivBundle_rank Y (n + 1)) x t

/-- Pointwise extraction of the second biproduct projection `stackFiniteLocallyFree_biprod_snd`
recovers `biprod.snd` at every test-scheme point. -/
theorem stackFiniteLocallyFree_pullbackHom_biprod_snd {Z : StackInGroupoids.{u}}
    (M N : StackFiniteLocallyFreeModule Z) (x : Z.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom (stackFiniteLocallyFree_biprod_snd M N) x =
      (biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x) := by
  let B := stackFiniteLocallyFree_biprod M N
  apply ObjectProperty.hom_ext
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Vop
  apply ModuleCat.hom_ext
  ext s
  let V : x.base.Opens := Vop.unop
  let x_V : Z.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift x.fiber (Over.mk V.ι).hom
  let j_V : x_V ⟶ x :=
    Pseudofunctor.CoGrothendieck.cartesianLift x.fiber (Over.mk V.ι).hom
  have hβ1 : Function.Bijective (V.ι.pullbackSectionsLE (N.pullback x).obj V ⊤ (by simp)) :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (N.pullback x).obj V ⊤ rfl
  apply hβ1.1
  have h1 := Scheme.Hom.pullbackSectionsLE_naturality V.ι (B.pullback x).obj V ⊤
    (by simp) (stackFiniteLocallyFree_pullbackHom (stackFiniteLocallyFree_biprod_snd M N) x).hom s
  have h2 := stackFiniteLocallyFree_pullbackHom_arrowApp (stackFiniteLocallyFree_biprod_snd M N)
    j_V (V.ι.pullbackSectionsLE (B.pullback x).obj V ⊤ (by simp) s)
  refine (h1.symm.trans h2).trans ?_
  let transB : (FiniteLocallyFreeSheaf.pullback j_V.base).obj (M.pullback x ⊞ N.pullback x) ≅
      M.pullback x_V ⊞ N.pullback x_V :=
    finiteLocallyFree_pullbackBiprodIso j_V.base (M.pullback x) (N.pullback x) ≪≫
      biprod.mapIso (stackFiniteLocallyFree_trans M j_V) (stackFiniteLocallyFree_trans N j_V)
  have hfull :
      transB.hom ≫ (biprod.snd : M.pullback x_V ⊞ N.pullback x_V ⟶ N.pullback x_V) =
        (FiniteLocallyFreeSheaf.pullback j_V.base).map
            (biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x) ≫
          (stackFiniteLocallyFree_trans N j_V).hom := by
    dsimp only [transB]
    rw [Iso.trans_hom, Category.assoc, biprod.mapIso_hom, biprod.map_snd,
      finiteLocallyFree_pullbackBiprodIso_hom, ← Category.assoc, biprod.lift_snd]
  let t := V.ι.pullbackSectionsLE (B.pullback x).obj V ⊤ (by simp) s
  have hfull_app :
      ((biprod.snd : M.pullback x_V ⊞ N.pullback x_V ⟶ N.pullback x_V).hom.val.app (op ⊤)).hom
        ((transB.hom.hom.val.app (op ⊤)).hom
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
              (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t)) =
      ((stackFiniteLocallyFree_trans N j_V).hom.hom.val.app (op ⊤)).hom
        ((((FiniteLocallyFreeSheaf.pullback j_V.base).map
            (biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x)).hom.val.app (op ⊤)).hom
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
              (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t)) :=
    congrArg (fun q => (q.hom.val.app (op ⊤)).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t)) hfull
  have hmap :
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (M.pullback x ⊞ N.pullback x)).symm ≫
          ((FiniteLocallyFreeSheaf.pullback j_V.base).map
            (biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x)).hom =
        (Scheme.Modules.pullback j_V.base).map
            (biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x).hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base (N.pullback x)).symm := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hmap_app :
      ((((FiniteLocallyFreeSheaf.pullback j_V.base).map
          (biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x)).hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
            (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t)) =
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (N.pullback x)).symm).val.app (op ⊤)).hom
        ((((Scheme.Modules.pullback j_V.base).map
            (biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x).hom).val.app (op ⊤)).hom t) :=
    congrArg (fun φ => (φ.val.app (op ⊤)).hom t) hmap
  rw [hmap_app] at hfull_app
  have hnatPSL :
      (((Scheme.Modules.pullback j_V.base).map
          (biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x).hom).val.app (op ⊤)).hom t =
        V.ι.pullbackSectionsLE (N.pullback x).obj V ⊤ (by simp)
          (((biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x).hom.val.app (op V)).hom s) :=
    Scheme.Hom.pullbackSectionsLE_naturality V.ι (M.pullback x ⊞ N.pullback x).obj V ⊤
      (by simp) (biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x).hom s
  rw [hnatPSL] at hfull_app
  let z2 := V.ι.pullbackSectionsLE (N.pullback x).obj V ⊤ (by simp)
    (((biprod.snd : M.pullback x ⊞ N.pullback x ⟶ N.pullback x).hom.val.app (op V)).hom s)
  have htrans_top := stackFiniteLocallyFree_transApp_top_slice N j_V
  have htrans_el :
      ((stackFiniteLocallyFree_trans N j_V).hom.hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
            (N.pullback x)).symm).val.app (op ⊤)).hom z2) =
      (((Scheme.Modules.pullbackId x_V.base).hom.app (N.pullback x_V).obj).val.app (op ⊤)).hom
        (((N.pullbackIso x_V).hom.app (op (Over.mk (𝟙 x_V)))).hom
          (((N.pullbackIso x).inv.app (op (Over.mk j_V))).hom
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                (N.pullback x))).val.app (op ⊤)).hom
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                  (N.pullback x)).symm).val.app (op ⊤)).hom z2)))) :=
    congrArg (fun η => η.hom (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
        (N.pullback x)).symm).val.app (op ⊤)).hom z2)) htrans_top
  have hcancelN :
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (N.pullback x))).val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
            (N.pullback x)).symm).val.app (op ⊤)).hom z2) = z2 :=
    congrArg (fun η : (Scheme.Modules.pullback j_V.base).obj (N.pullback x).obj ⟶
        (Scheme.Modules.pullback j_V.base).obj (N.pullback x).obj => (η.val.app (op ⊤)).hom z2)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base (N.pullback x))).inv_hom_id
  rw [hcancelN] at htrans_el
  have hsnd_val := stackFiniteLocallyFree_biprod_snd_app M N (op x_V)
  change ((N.pullbackIso x).hom.app (op (Over.mk j_V))).hom
      (((stackFiniteLocallyFree_biprod_snd M N).val.app (op x_V)).hom
        (((B.pullbackIso x).inv.app (op (Over.mk j_V))).hom t)) = z2
  rw [hsnd_val]
  change ((N.pullbackIso x).hom.app (op (Over.mk j_V))).hom
      (((N.pullbackIso x_V).inv.app (op (Over.mk (𝟙 x_V)))).hom
        ((((Scheme.Modules.pullbackId x_V.base).inv.app (N.pullback x_V).obj).val.app (op ⊤)).hom
          (((biprod.snd : M.pullback x_V ⊞ N.pullback x_V ⟶ N.pullback x_V).hom.val.app
              (op ⊤)).hom
            ((transB.hom.hom.val.app (op ⊤)).hom
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                  (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t))))) = z2
  rw [hfull_app, htrans_el]
  let z1 := ((N.pullbackIso x).inv.app (op (Over.mk j_V))).hom z2
  let z0 := ((N.pullbackIso x_V).hom.app (op (Over.mk (𝟙 x_V)))).hom z1
  have hcancelId :
      (((Scheme.Modules.pullbackId x_V.base).inv.app (N.pullback x_V).obj).val.app (op ⊤)).hom
        ((((Scheme.Modules.pullbackId x_V.base).hom.app (N.pullback x_V).obj).val.app (op ⊤)).hom
          z0) = z0 :=
    congrArg (fun η : (Scheme.Modules.pullback (𝟙 x_V.base)).obj (N.pullback x_V).obj ⟶
        (Scheme.Modules.pullback (𝟙 x_V.base)).obj (N.pullback x_V).obj =>
      (η.val.app (op ⊤)).hom z0)
      ((Scheme.Modules.pullbackId x_V.base).hom_inv_id_app (N.pullback x_V).obj)
  change ((N.pullbackIso x).hom.app (op (Over.mk j_V))).hom
      (((N.pullbackIso x_V).inv.app (op (Over.mk (𝟙 x_V)))).hom
        ((((Scheme.Modules.pullbackId x_V.base).inv.app (N.pullback x_V).obj).val.app (op ⊤)).hom
          ((((Scheme.Modules.pullbackId x_V.base).hom.app (N.pullback x_V).obj).val.app (op ⊤)).hom
            z0))) = z2
  rw [hcancelId]
  have hc1 : ((N.pullbackIso x_V).inv.app (op (Over.mk (𝟙 x_V)))).hom z0 = z1 :=
    congrArg (fun η : _ ⟶ _ => (η.app (op (Over.mk (𝟙 x_V)))).hom z1) (N.pullbackIso x_V).hom_inv_id
  have hc2 : ((N.pullbackIso x).hom.app (op (Over.mk j_V))).hom z1 = z2 :=
    congrArg (fun η : _ ⟶ _ => (η.app (op (Over.mk j_V))).hom z2) (N.pullbackIso x).inv_hom_id
  exact (congrArg (((N.pullbackIso x).hom.app (op (Over.mk j_V))).hom) hc1).trans hc2

/-- Hyperplane geometry and Chow decomposition for `P_Y(𝒪_Y^{m+2}) = P_Y(𝒪_Y^{m+1} ⊕ 𝒪_Y)`:
produces the proper hyperplane inclusion `ι : P_Y(𝒪_Y^{m+1}) → P_Y(𝒪_Y^{m+2})`, its closed
substack model `T` with fibrewise equivalence `e : P' ≃ T`, tautological line compatibility,
zero-locus characterization, and the Chow decomposition `CH_d(P)_ℚ = q^* CH_{d-m-1}(Y)_ℚ + ι_* CH_d(P')_ℚ`. -/
theorem trivialProjectiveBundle_hyperplane_decomp
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (m : ℕ) :
    let E' := trivBundle Y (m + 1)
    let hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = m + 1 := trivBundle_rank Y (m + 1)
    let F := trivBundle Y (m + 2)
    let hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = m + 2 := trivBundle_rank Y (m + 2)
    let Fet := stackFiniteLocallyFree_toEtale F
    let hFet := stackFiniteLocallyFree_toEtale_hasRank hY.1 F (m + 2) hF
    let P := stackProjectiveBundleStack Y hY.1 Fet hFet
    let q := stackProjectiveBundleProj Y hY.1 Fet hFet
    let hP : IsSeparatedDMFiniteType P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 Fet hFet,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 Fet hFet,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 Fet hFet⟩
    let E'_et := stackFiniteLocallyFree_toEtale E'
    let hE'_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 E' (m + 1) hE'
    let P' := stackProjectiveBundleStack Y hY.1 E'_et hE'_et
    let q' := stackProjectiveBundleProj Y hY.1 E'_et hE'_et
    let hP' : IsSeparatedDMFiniteType P' :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 E'_et hE'_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 E'_et hE'_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 E'_et hE'_et⟩
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let taut' := stackTautologicalLineSubbundle Y hY.1 E' hE'
    ∃ (ι : StackOver.Hom P' P) (hιProper : IsProperMorphismDMStacks hP' hP ι)
      (T : ClosedSubstack P.X) (e : StackOver.Hom P' (T.toStackOver P))
      (π : F.carrier ⟶ (stackFiniteLocallyFree_unit Y.X).carrier),
      ι.left ≫ q.left = q'.left ∧
      e.left.IsFiberwiseEquiv ∧
      e.left ≫ (T.inclusionOver P).left = ι.left ∧
      Nonempty ((stackFiniteLocallyFree_pullback ι.left taut.line).carrier ≅ taut'.line.carrier) ∧
      (∀ (S : Scheme.{u}) (y : P.X.toSchPseudofunctor.obj ⟨op S⟩),
        T.objects.prop ⟨op S⟩ y ↔
          stackFiniteLocallyFree_pullbackHom
            (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap q.left π)
            ⟨S, y⟩ = 0) ∧
      (∀ (d : ℤ) (x : rationalChowGroup P.X d),
        ∃ (a : rationalChowGroup Y.X (d - ((m + 1 : ℕ) : ℤ))) (b : rationalChowGroup P'.X d),
          x = rationalChowReindex (X := P.X)
                (by omega : d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) = d)
                (rationalChowFlatPullback hP hY q
                  (stackProjectiveBundle_isFlat hY.1 Fet hFet) (m + 1)
                  (stackProjectiveBundle_isPureRelativeDimension hY.1 Fet (Nat.succ_pos (m + 1)) hFet)
                  (d - ((m + 1 : ℕ) : ℤ)) a) +
              chowProperPushforward K d hP' hP ι hιProper b) := by
  intro E' hE' F hF Fet hFet P q hP E'_et hE'_et P' q' hP' taut taut'
  let L := stackFiniteLocallyFree_unit Y.X
  have hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1 := stackFiniteLocallyFree_unit_rank Y.X
  obtain ⟨iL, hiL_fst, hiL_snd⟩ := stackFiniteLocallyFree_biprod_exists_lift E' L
    (0 : L.carrier ⟶ E'.carrier) (𝟙 L.carrier)
  obtain ⟨sE', hsE'_fst, hsE'_snd⟩ := stackFiniteLocallyFree_biprod_exists_lift E' L
    (𝟙 E'.carrier) (0 : E'.carrier ⟶ L.carrier)
  have htotal : stackFiniteLocallyFree_biprod_fst E' L ≫ sE' +
      stackFiniteLocallyFree_biprod_snd E' L ≫ iL =
      𝟙 (stackFiniteLocallyFree_biprod E' L).carrier := by
    apply stackFiniteLocallyFree_biprod_hom_ext E' L
    · rw [Preadditive.add_comp, Category.assoc, Category.assoc, hsE'_fst, hiL_fst,
        comp_zero, add_zero, Category.comp_id, Category.id_comp]
    · rw [Preadditive.add_comp, Category.assoc, Category.assoc, hsE'_snd, hiL_snd,
        comp_zero, zero_add, Category.comp_id, Category.id_comp]
  have hcomp_et :
      stackFiniteLocallyFree_toEtaleMap sE' ≫
        stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd E' L) = 0 := by
    rw [← stackFiniteLocallyFree_toEtaleMap_comp, hsE'_snd, stackFiniteLocallyFree_toEtaleMap_zero]
  let S_et : ShortComplex (SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) :=
    ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap sE')
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd E' L)) hcomp_et
  let hsplit : S_et.Splitting :=
    { r := stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst E' L)
      s := stackFiniteLocallyFree_toEtaleMap iL
      f_r := by
        change stackFiniteLocallyFree_toEtaleMap sE' ≫
          stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst E' L) = 𝟙 _
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, hsE'_fst,
          stackFiniteLocallyFree_toEtaleMap_id]
      s_g := by
        change stackFiniteLocallyFree_toEtaleMap iL ≫
          stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd E' L) = 𝟙 _
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, hiL_snd,
          stackFiniteLocallyFree_toEtaleMap_id]
      id := by
        change stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst E' L) ≫
            stackFiniteLocallyFree_toEtaleMap sE' +
          stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd E' L) ≫
            stackFiniteLocallyFree_toEtaleMap iL = 𝟙 _
        rw [← stackFiniteLocallyFree_toEtaleMap_comp, ← stackFiniteLocallyFree_toEtaleMap_comp,
          ← stackFiniteLocallyFree_toEtaleMap_add, htotal, stackFiniteLocallyFree_toEtaleMap_id] }
  have hseq : S_et.ShortExact := hsplit.shortExact
  obtain ⟨hHom, ι, hιq, ⟨e, he, heι⟩, hLine⟩ :=
    projectiveBundle_quotientLine_zeroSubstack Y hY.1 (by omega : 1 ≤ m + 2) E' F L hE' hF hL
      sE' (stackFiniteLocallyFree_biprod_snd E' L) hcomp_et hseq hP.1
  let toCommP := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
  let T : ClosedSubstack P.X :=
    locallyFreeSectionZeroSubstack hP.1
      ((ihom (toCommP.obj (stackFiniteLocallyFree_toEtale taut.line))).obj
        (toCommP.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left L))))
      hHom
      (MonoidalClosed.curry' (toCommP.map (stackFiniteLocallyFree_toEtaleMap
        (taut.inclusion ≫
          stackFiniteLocallyFree_pullbackMap q.left (stackFiniteLocallyFree_biprod_snd E' L)))))
  have hpL : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback q.left L).pullback x).rank t = 1 :=
    fun x t => hL ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t
  have hT_iff : ∀ (S : Scheme.{u}) (y : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      T.objects.prop ⟨op S⟩ y ↔
        stackFiniteLocallyFree_pullbackHom
          (taut.inclusion ≫
            stackFiniteLocallyFree_pullbackMap q.left (stackFiniteLocallyFree_biprod_snd E' L))
          ⟨S, y⟩ = 0 :=
    homSectionZeroSubstack_prop_iff P hP.1 taut.line_rank_eq hpL
      (taut.inclusion ≫
        stackFiniteLocallyFree_pullbackMap q.left (stackFiniteLocallyFree_biprod_snd E' L)) hHom
  have hιProper : IsProperMorphismDMStacks hP' hP ι := by
    obtain ⟨hT, -, hi, -, -, -, -⟩ := chowLocalizationSequence P T hP
    have hprop := dmStackProperComposition hP' hT hP e (T.inclusionOver P)
      (equiv_isProper_flat_pureDimensionZero hP' hT e he).1 hi
    have heq : (show P'.toOver ⟶ P.toOver from e ≫ T.inclusionOver P) = ι :=
      Over.OverMorphism.ext heι
    exact heq ▸ hprop
  obtain ⟨bundle, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec Y.X hY.1 (m + 1) E' hE'
  have hT_coord : ∀ (S : Scheme.{u}) (y : P.X.toSchPseudofunctor.obj ⟨op S⟩),
      T.objects.prop ⟨op S⟩ y ↔
        projectiveCompletionCoordAAtPoint Y hY.1 E' bundle.rank_eq ⟨S, y⟩ = 0 := by
    intro S y
    rw [hT_iff S y]
    have hcomp_hom :
        (stackFiniteLocallyFree_pullbackHom
            (taut.inclusion ≫
              stackFiniteLocallyFree_pullbackMap q.left (stackFiniteLocallyFree_biprod_snd E' L))
            ⟨S, y⟩).hom =
          projectiveCompletionCoordAAtPoint Y hY.1 E' bundle.rank_eq ⟨S, y⟩ := by
      have hpb :
          (stackFiniteLocallyFree_pullbackHom
              (stackFiniteLocallyFree_pullbackMap q.left (stackFiniteLocallyFree_biprod_snd E' L))
              ⟨S, y⟩).hom =
            (biprod.snd :
              (E'.pullback ((Pseudofunctor.CoGrothendieck.map q.left).obj ⟨S, y⟩) ⊞
                L.pullback ((Pseudofunctor.CoGrothendieck.map q.left).obj ⟨S, y⟩)) ⟶
              L.pullback ((Pseudofunctor.CoGrothendieck.map q.left).obj ⟨S, y⟩)).hom :=
        congrArg (fun f => f.hom)
          ((stackFiniteLocallyFree_pullbackHom_pullbackMap q.left
              (stackFiniteLocallyFree_biprod_snd E' L) ⟨S, y⟩).trans
            (stackFiniteLocallyFree_pullbackHom_biprod_snd E' L _))
      have hcomp_p := stackFiniteLocallyFree_pullbackHom_comp taut.inclusion
        (stackFiniteLocallyFree_pullbackMap q.left (stackFiniteLocallyFree_biprod_snd E' L)) ⟨S, y⟩
      rw [hcomp_p]
      change (stackFiniteLocallyFree_pullbackHom taut.inclusion ⟨S, y⟩).hom ≫
          (stackFiniteLocallyFree_pullbackHom
            (stackFiniteLocallyFree_pullbackMap q.left (stackFiniteLocallyFree_biprod_snd E' L))
            ⟨S, y⟩).hom = _
      rw [stackFiniteLocallyFree_pullbackHom_tautInclusion, hpb]
      exact (projectiveCompletionCoordAAtPoint_eq Y hY.1 E' bundle.rank_eq ⟨S, y⟩).symm
    constructor
    · intro h0
      rw [← hcomp_hom, h0]
      rfl
    · intro h0
      apply ObjectProperty.hom_ext
      exact hcomp_hom.trans h0
  refine ⟨ι, hιProper, T, e, stackFiniteLocallyFree_biprod_snd E' L,
    hιq, he, heι, hLine, hT_iff, ?_⟩
  intro d x
  obtain ⟨hqflat', hqpure', hdec⟩ :=
    projectiveBundle_chow_decomposition Y hY (m + 1) E' hE' bundle (d - ((m + 1 : ℕ) : ℤ))
  have hd_eq : d = (d - ((m + 1 : ℕ) : ℤ)) + ((m + 1 : ℕ) : ℤ) := by omega
  obtain ⟨H, hH, -, hiH, -, -, a, bH, hH_iff, hx_eq⟩ :=
    hdec (rationalChowReindex (X := P.X) hd_eq x)
  have hHT : H = T := by
    apply le_antisymm
    · exact (ClosedSubstack.le_iff (Z := P.X)).2 fun S y hy =>
        (hT_coord S.as.unop y).2 ((hH_iff S.as.unop y).1 hy)
    · exact (ClosedSubstack.le_iff (Z := P.X)).2 fun S y hy =>
        (hH_iff S.as.unop y).2 ((hT_coord S.as.unop y).1 hy)
  subst hHT
  obtain ⟨heProper, heFlat, heDim⟩ := equiv_isProper_flat_pureDimensionZero hP' hH e he
  let b : rationalChowGroup P'.X d :=
    rationalChowReindex (X := P'.X)
      (by omega : d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = d)
      (rationalChowFlatPullback hP' hH e heFlat 0 heDim
        (d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) bH)
  refine ⟨a, b, ?_⟩
  have hre_x := congrArg (rationalChowReindex (X := P.X) hd_eq.symm) hx_eq
  rw [rationalChowReindex_trans, rationalChowReindex_rfl] at hre_x
  refine hre_x.trans ((map_add (rationalChowReindex (X := P.X) hd_eq.symm) _ _).trans ?_)
  congr 1
  let TP := T.toStackOver (projectiveCompletionProjPair Y hY.1 E' bundle.rank_eq).1
  have he_push :
      chowProperPushforward K (d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))
          hP' hH e heProper
          (rationalChowFlatPullback hP' hH e heFlat 0 heDim
            (d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) bH) =
        rationalChowReindex (X := TP.X)
          (by omega : d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) =
            d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) bH := by
    have hpp := chowIso_push_pull hP' hH e heFlat heDim heProper he
      (d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) bH
    have hpp' : rationalChowReindex (X := TP.X)
        (show d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) =
          d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) by simp)
        (chowProperPushforward K (d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))
          hP' hH e heProper
          (rationalChowFlatPullback hP' hH e heFlat 0 heDim
            (d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) bH)) = bH :=
      (rationalChowReindex_apply _ _).trans hpp
    have hback := congrArg (rationalChowReindex (X := TP.X)
      (by omega : d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) =
        d - ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))) hpp'
    exact ((rationalChowReindex_trans (X := TP.X) _ _ _).trans
      (rationalChowReindex_rfl (X := TP.X) _)).symm.trans hback
  have hcomp_push := LinearMap.congr_fun
    (chowProperPushforward_comp_eq_of_iso hP' hH hP e (T.inclusionOver P) ι heProper hiH
      hιProper ⟨eqToIso heι⟩ d) b
  rw [hcomp_push, LinearMap.comp_apply]
  dsimp only [b]
  rw [chowProperPushforward_reindex hP' hH e heProper _ _,
    he_push,
    rationalChowReindex_trans (X := TP.X) _ _ bH,
    chowProperPushforward_reindex hH hP (T.inclusionOver P) hiH _ bH]
  rfl

end HodgeAtoms.Stack

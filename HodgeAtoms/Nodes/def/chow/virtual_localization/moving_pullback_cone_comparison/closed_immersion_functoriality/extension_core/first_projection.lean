module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison

import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst.api
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pointwise extraction of the first biproduct projection `stackFiniteLocallyFree_biprod_fst`
recovers `biprod.fst` at every test-scheme point. -/
theorem stackFiniteLocallyFree_pullbackHom_biprod_fst {Z : StackInGroupoids.{u}}
    (M N : StackFiniteLocallyFreeModule Z) (x : Z.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom (stackFiniteLocallyFree_biprod_fst M N) x =
      (biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x) := by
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
  have hβ1 : Function.Bijective (V.ι.pullbackSectionsLE (M.pullback x).obj V ⊤ (by simp)) :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback x).obj V ⊤ rfl
  apply hβ1.1
  have h1 := Scheme.Hom.pullbackSectionsLE_naturality V.ι (B.pullback x).obj V ⊤
    (by simp) (stackFiniteLocallyFree_pullbackHom (stackFiniteLocallyFree_biprod_fst M N) x).hom s
  have h2 := stackFiniteLocallyFree_pullbackHom_arrowApp (stackFiniteLocallyFree_biprod_fst M N)
    j_V (V.ι.pullbackSectionsLE (B.pullback x).obj V ⊤ (by simp) s)
  refine (h1.symm.trans h2).trans ?_
  let transB : (FiniteLocallyFreeSheaf.pullback j_V.base).obj (M.pullback x ⊞ N.pullback x) ≅
      M.pullback x_V ⊞ N.pullback x_V :=
    finiteLocallyFree_pullbackBiprodIso j_V.base (M.pullback x) (N.pullback x) ≪≫
      biprod.mapIso (stackFiniteLocallyFree_trans M j_V) (stackFiniteLocallyFree_trans N j_V)
  have hfull :
      transB.hom ≫ (biprod.fst : M.pullback x_V ⊞ N.pullback x_V ⟶ M.pullback x_V) =
        (FiniteLocallyFreeSheaf.pullback j_V.base).map
            (biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x) ≫
          (stackFiniteLocallyFree_trans M j_V).hom := by
    dsimp only [transB]
    rw [Iso.trans_hom, Category.assoc, biprod.mapIso_hom, biprod.map_fst,
      finiteLocallyFree_pullbackBiprodIso_hom, ← Category.assoc, biprod.lift_fst]
  let t := V.ι.pullbackSectionsLE (B.pullback x).obj V ⊤ (by simp) s
  have hfull_app :
      ((biprod.fst : M.pullback x_V ⊞ N.pullback x_V ⟶ M.pullback x_V).hom.val.app (op ⊤)).hom
        ((transB.hom.hom.val.app (op ⊤)).hom
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
              (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t)) =
      ((stackFiniteLocallyFree_trans M j_V).hom.hom.val.app (op ⊤)).hom
        ((((FiniteLocallyFreeSheaf.pullback j_V.base).map
            (biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x)).hom.val.app (op ⊤)).hom
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
              (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t)) :=
    congrArg (fun q => (q.hom.val.app (op ⊤)).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t)) hfull
  have hmap :
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (M.pullback x ⊞ N.pullback x)).symm ≫
          ((FiniteLocallyFreeSheaf.pullback j_V.base).map
            (biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x)).hom =
        (Scheme.Modules.pullback j_V.base).map
            (biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x).hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base (M.pullback x)).symm := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hmap_app :
      ((((FiniteLocallyFreeSheaf.pullback j_V.base).map
          (biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x)).hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
            (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t)) =
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (M.pullback x)).symm).val.app (op ⊤)).hom
        ((((Scheme.Modules.pullback j_V.base).map
            (biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x).hom).val.app (op ⊤)).hom t) :=
    congrArg (fun φ => (φ.val.app (op ⊤)).hom t) hmap
  rw [hmap_app] at hfull_app
  have hnatPSL :
      (((Scheme.Modules.pullback j_V.base).map
          (biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x).hom).val.app (op ⊤)).hom t =
        V.ι.pullbackSectionsLE (M.pullback x).obj V ⊤ (by simp)
          (((biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x).hom.val.app (op V)).hom s) :=
    Scheme.Hom.pullbackSectionsLE_naturality V.ι (M.pullback x ⊞ N.pullback x).obj V ⊤
      (by simp) (biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x).hom s
  rw [hnatPSL] at hfull_app
  let z2 := V.ι.pullbackSectionsLE (M.pullback x).obj V ⊤ (by simp)
    (((biprod.fst : M.pullback x ⊞ N.pullback x ⟶ M.pullback x).hom.val.app (op V)).hom s)
  have htrans_top := stackFiniteLocallyFree_transApp_top_slice M j_V
  have htrans_el :
      ((stackFiniteLocallyFree_trans M j_V).hom.hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
            (M.pullback x)).symm).val.app (op ⊤)).hom z2) =
      (((Scheme.Modules.pullbackId x_V.base).hom.app (M.pullback x_V).obj).val.app (op ⊤)).hom
        (((M.pullbackIso x_V).hom.app (op (Over.mk (𝟙 x_V)))).hom
          (((M.pullbackIso x).inv.app (op (Over.mk j_V))).hom
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                (M.pullback x))).val.app (op ⊤)).hom
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                  (M.pullback x)).symm).val.app (op ⊤)).hom z2)))) :=
    congrArg (fun η => η.hom (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
        (M.pullback x)).symm).val.app (op ⊤)).hom z2)) htrans_top
  have hcancelN :
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (M.pullback x))).val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
            (M.pullback x)).symm).val.app (op ⊤)).hom z2) = z2 :=
    congrArg (fun η : (Scheme.Modules.pullback j_V.base).obj (M.pullback x).obj ⟶
        (Scheme.Modules.pullback j_V.base).obj (M.pullback x).obj => (η.val.app (op ⊤)).hom z2)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base (M.pullback x))).inv_hom_id
  rw [hcancelN] at htrans_el
  have hfst_val := stackFiniteLocallyFree_biprod_fst_app M N (op x_V)
  change ((M.pullbackIso x).hom.app (op (Over.mk j_V))).hom
      (((stackFiniteLocallyFree_biprod_fst M N).val.app (op x_V)).hom
        (((B.pullbackIso x).inv.app (op (Over.mk j_V))).hom t)) = z2
  rw [hfst_val]
  change ((M.pullbackIso x).hom.app (op (Over.mk j_V))).hom
      (((M.pullbackIso x_V).inv.app (op (Over.mk (𝟙 x_V)))).hom
        ((((Scheme.Modules.pullbackId x_V.base).inv.app (M.pullback x_V).obj).val.app (op ⊤)).hom
          (((biprod.fst : M.pullback x_V ⊞ N.pullback x_V ⟶ M.pullback x_V).hom.val.app
              (op ⊤)).hom
            ((transB.hom.hom.val.app (op ⊤)).hom
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                  (M.pullback x ⊞ N.pullback x)).symm).val.app (op ⊤)).hom t))))) = z2
  rw [hfull_app, htrans_el]
  let z1 := ((M.pullbackIso x).inv.app (op (Over.mk j_V))).hom z2
  let z0 := ((M.pullbackIso x_V).hom.app (op (Over.mk (𝟙 x_V)))).hom z1
  have hcancelId :
      (((Scheme.Modules.pullbackId x_V.base).inv.app (M.pullback x_V).obj).val.app (op ⊤)).hom
        ((((Scheme.Modules.pullbackId x_V.base).hom.app (M.pullback x_V).obj).val.app (op ⊤)).hom
          z0) = z0 :=
    congrArg (fun η : (Scheme.Modules.pullback (𝟙 x_V.base)).obj (M.pullback x_V).obj ⟶
        (Scheme.Modules.pullback (𝟙 x_V.base)).obj (M.pullback x_V).obj =>
      (η.val.app (op ⊤)).hom z0)
      ((Scheme.Modules.pullbackId x_V.base).hom_inv_id_app (M.pullback x_V).obj)
  change ((M.pullbackIso x).hom.app (op (Over.mk j_V))).hom
      (((M.pullbackIso x_V).inv.app (op (Over.mk (𝟙 x_V)))).hom
        ((((Scheme.Modules.pullbackId x_V.base).inv.app (M.pullback x_V).obj).val.app (op ⊤)).hom
          ((((Scheme.Modules.pullbackId x_V.base).hom.app (M.pullback x_V).obj).val.app (op ⊤)).hom
            z0))) = z2
  rw [hcancelId]
  have hc1 : ((M.pullbackIso x_V).inv.app (op (Over.mk (𝟙 x_V)))).hom z0 = z1 :=
    congrArg (fun η : _ ⟶ _ => (η.app (op (Over.mk (𝟙 x_V)))).hom z1) (M.pullbackIso x_V).hom_inv_id
  have hc2 : ((M.pullbackIso x).hom.app (op (Over.mk j_V))).hom z1 = z2 :=
    congrArg (fun η : _ ⟶ _ => (η.app (op (Over.mk j_V))).hom z2) (M.pullbackIso x).inv_hom_id
  exact (congrArg (((M.pullbackIso x).hom.app (op (Over.mk j_V))).hom) hc1).trans hc2

end HodgeAtoms.Stack

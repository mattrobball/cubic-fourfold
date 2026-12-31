module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import Mathlib.Data.Fintype.Order
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

@[blueprint "HodgeAtoms.Stack.stackFiniteLocallyFree_trans_id"]
theorem stackFiniteLocallyFree_trans_id (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_trans M (𝟙 y) =
      (FiniteLocallyFreeSheaf.pullbackId y.base).app (M.pullback y) := by
  apply Iso.ext
  apply (Scheme.Modules.isFiniteLocallyFree y.base).ι.map_injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  let V' : y.base.Opens := V.unop
  apply ModuleCat.hom_ext
  ext s
  let t : Γ((Scheme.Modules.pullback (𝟙 y.base)).obj (M.pullback y).obj, V') :=
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base) (M.pullback y))).app V' s
  change (stackFiniteLocallyFree_transApp M (𝟙 y) V').hom t =
    (((FiniteLocallyFreeSheaf.pullbackId y.base).hom.app (M.pullback y)).hom).app V' s
  rw [FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
  change (stackFiniteLocallyFree_transApp M (𝟙 y) V').hom t =
    ((Scheme.Modules.pullbackId y.base).hom.app (M.pullback y).obj).app V' t
  let βV := V'.ι.pullbackSectionsLE (M.pullback y).obj V' ⊤ (by simp)
  have hβV : Function.Bijective βV :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y).obj V' ⊤ rfl
  apply hβV.1
  let y_V : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨V'.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V'.ι))).toFunctor.obj y.fiber⟩
  let j_V : y_V ⟶ y := ⟨V'.ι, 𝟙 _⟩
  have hLHS :
      βV ((stackFiniteLocallyFree_transApp M (𝟙 y) V').hom t) =
        ((M.pullbackIso y).hom.app (op (Over.mk j_V)))
          (((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ 𝟙 y))))
            (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V'.ι rfl V' ⊤ (by simp) t)) := by
    change βV ((Equiv.ofBijective βV hβV).symm _) = _
    exact (Equiv.ofBijective βV hβV).apply_symm_apply _
  rw [hLHS]
  let e_ov : Over.mk j_V ⟶ Over.mk (j_V ≫ 𝟙 y) := Over.homMk (𝟙 y_V) (by simp)
  have hnat := congrArg (fun φ => φ.hom (((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ 𝟙 y))))
    (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V'.ι rfl V' ⊤ (by simp) t)))
    ((M.pullbackIso y).hom.naturality e_ov.op)
  have hcancel := congrArg (fun η => (η.app (op (Over.mk (j_V ≫ 𝟙 y)))).hom
    (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V'.ι rfl V' ⊤ (by simp) t))
    (M.pullbackIso y).inv_hom_id
  have hLHS2 :
      ((M.pullbackIso y).hom.app (op (Over.mk j_V)))
          (((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ 𝟙 y))))
            (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V'.ι rfl V' ⊤ (by simp) t)) =
        Scheme.Modules.bigSectionsRestrict (M.pullback y).obj
          (Over.homMk (𝟙 V'.toScheme) (by simp) :
            Over.mk V'.ι ⟶ Over.mk (V'.ι ≫ 𝟙 y.base))
          (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V'.ι rfl V' ⊤ (by simp) t) := by
    have hmapid : ((PresheafOfModules.pushforward₀ (Over.forget y)
        (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj).obj
        M.carrier.val).map e_ov.op = 𝟙 _ := by
      change M.carrier.val.map (𝟙 (op y_V)) = 𝟙 _
      exact M.carrier.val.map_id (op y_V)
    have hnat' : ((M.pullbackIso y).hom.app (op (Over.mk j_V)))
        (((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ 𝟙 y))))
          (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V'.ι rfl V' ⊤ (by simp) t)) =
      Scheme.Modules.bigSectionsRestrict (M.pullback y).obj
        (Over.homMk (𝟙 V'.toScheme) (by simp) :
          Over.mk V'.ι ⟶ Over.mk (V'.ι ≫ 𝟙 y.base))
        (((M.pullbackIso y).hom.app (op (Over.mk (j_V ≫ 𝟙 y))))
          (((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ 𝟙 y))))
            (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V'.ι rfl V' ⊤ (by simp) t))) := by
      rw [hmapid] at hnat
      exact hnat
    exact hnat'.trans (congrArg _ hcancel)
  rw [hLHS2, Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE,
    Scheme.Modules.bigSectionsRestrictLE_comp]
  refine (Scheme.Modules.bigSectionsRestrictLE_congr (M.pullback y).obj
    (b' := V'.ι) (Category.id_comp _) _ V' ⊤ (by simp) t).trans ?_
  rw [Scheme.Modules.bigSectionsRestrictLE_apply, Scheme.Modules.pullbackComp_id_hom]
  exact Scheme.Hom.pullbackSectionsLE_naturality V'.ι _ V' ⊤ (by simp)
    ((Scheme.Modules.pullbackId y.base).hom.app (M.pullback y).obj) t

end HodgeAtoms.Stack

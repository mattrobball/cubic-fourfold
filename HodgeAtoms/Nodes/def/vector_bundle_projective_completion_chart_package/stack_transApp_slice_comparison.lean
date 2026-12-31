module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import Mathlib.Data.Fintype.Order

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

/-- The top-open component of the test-point transition is given by the two slice comparisons and the
identity-pullback comparison. -/
@[blueprint "HodgeAtoms.Stack.stackFiniteLocallyFree_transApp_top_slice"]
theorem stackFiniteLocallyFree_transApp_top_slice
    (M : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (stackFiniteLocallyFree_trans M f).hom.hom.val.app (op ⊤) =
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y))).val.app (op ⊤) ≫
          (M.pullbackIso y).inv.app (op (Over.mk f)) ≫
          (M.pullbackIso y').hom.app (op (Over.mk (𝟙 y'))))) ≫
        ((Scheme.Modules.pullbackId y'.base).hom.app (M.pullback y').obj).val.app (op ⊤) := by
  -- The inverse identity-pullback comparison transports the top-open transition to the
  -- composite of the two slice comparisons (as in `stack_carrier_projection_naturality`).
  have hinv : ∀ t : ((Scheme.Modules.pullback f.base).obj
      (M.pullback y).obj).val.obj (op ⊤),
      ((Scheme.Modules.pullbackId y'.base).inv.app
        (M.pullback y').obj).val.app (op ⊤)
        ((stackFiniteLocallyFree_transApp M f ⊤).hom t) =
      (M.pullbackIso y').hom.app (op (Over.mk (𝟙 y')))
        ((M.pullbackIso y).inv.app (op (Over.mk f)) t) := by
    intro t
    let V : y'.base.Opens := ⊤
    let y'_V : Z.toSchPseudofunctor.CoGrothendieck :=
      ⟨V.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V.ι))).toFunctor.obj
        y'.fiber⟩
    let j_V : y'_V ⟶ y' := ⟨V.ι, 𝟙 _⟩
    let α := Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V.ι rfl V ⊤ (by simp) t
    let β := V.ι.pullbackSectionsLE (M.pullback y').obj V ⊤ (by simp)
    have hβ : Function.Bijective β :=
      Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y').obj V ⊤ rfl
    have hpid : ∀ w : (M.pullback y').obj.val.obj (op ⊤),
        ((Scheme.Modules.pullbackId y'.base).hom.app
          (M.pullback y').obj).val.app (op ⊤)
          (((Scheme.Modules.pullbackId y'.base).inv.app
            (M.pullback y').obj).val.app (op ⊤) w) = w := by
      intro w
      exact congrArg (fun η => (η.app (M.pullback y').obj).val.app (op ⊤) w)
        (Scheme.Modules.pullbackId y'.base).inv_hom_id
    have hpid2 : ∀ w : ((Scheme.Modules.pullback (𝟙 y'.base)).obj
        (M.pullback y').obj).val.obj (op ⊤),
        ((Scheme.Modules.pullbackId y'.base).inv.app
          (M.pullback y').obj).val.app (op ⊤)
          (((Scheme.Modules.pullbackId y'.base).hom.app
            (M.pullback y').obj).val.app (op ⊤) w) = w := by
      intro w
      exact congrArg (fun η => (η.app (M.pullback y').obj).val.app (op ⊤) w)
        (Scheme.Modules.pullbackId y'.base).hom_inv_id
    have hL : β ((stackFiniteLocallyFree_transApp M f ⊤).hom t) =
        (M.pullbackIso y').hom.app (op (Over.mk j_V))
          ((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f))) α) := by
      change β ((Equiv.ofBijective β hβ).symm _) = _
      exact (Equiv.ofBijective β hβ).apply_symm_apply _
    have hQe : (((PresheafOfModules.pushforward₀ (Over.post
          (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y)) _).obj
        (M.pullback y).obj.bigPresheaf :
      PresheafOfModules.{u}
        ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
            (X := y)).op ⋙ (Scheme.bigRingCatSheaf (y.base)).obj))).map
      (op (Over.homMk j_V rfl : Over.mk (j_V ≫ f) ⟶ Over.mk f)) t = α := by
      have h1 := congrArg (fun φ => φ.hom t)
        (PresheafOfModules.pushforward₀Obj_map (Over.post
          (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y))
        (Scheme.bigRingCatSheaf (y.base)).obj
        (M.pullback y).obj.bigPresheaf
        (op (Over.homMk j_V rfl : Over.mk (j_V ≫ f) ⟶ Over.mk f)))
      have hop : (M.pullback y).obj.bigPresheaf.map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y)).op.map
            (op (Over.homMk j_V rfl : Over.mk (j_V ≫ f) ⟶ Over.mk f))) =
        (M.pullback y).obj.bigPresheaf.map
          (((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y)).map
            (Over.homMk j_V rfl : Over.mk (j_V ≫ f) ⟶ Over.mk f)).op) := rfl
      have h2 := congrArg (fun φ => φ.hom t) hop
      have h3 := Scheme.Modules.bigPresheaf_map_apply (M.pullback y).obj
        ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
            (X := y)).map (Over.homMk j_V rfl : Over.mk (j_V ≫ f) ⟶ Over.mk f)) t
      have h4 := Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE
        (M.pullback y).obj
        ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
            (X := y)).map (Over.homMk j_V rfl : Over.mk (j_V ≫ f) ⟶ Over.mk f)) t
      exact h1.trans (h2.trans (h3.trans h4))
    have hstep2 : (M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f))) α =
        M.carrier.val.map (op j_V)
          ((M.pullbackIso y).inv.app (op (Over.mk f)) t) := by
      have hnat := (M.pullbackIso y).inv.naturality
        (op (Over.homMk j_V rfl : Over.mk (j_V ≫ f) ⟶ Over.mk f))
      have h1 := congrArg (fun φ => φ.hom t) hnat
      refine Eq.trans ?_ (Eq.trans h1 ?_)
      · rw [← hQe]
        rfl
      · rfl
    have hQe' : (((PresheafOfModules.pushforward₀ (Over.post
          (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y')) _).obj
        (M.pullback y').obj.bigPresheaf :
      PresheafOfModules.{u}
        ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
            (X := y')).op ⋙ (Scheme.bigRingCatSheaf (y'.base)).obj))).map
      (op (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y')))
      ((M.pullbackIso y').hom.app (op (Over.mk (𝟙 y')))
        ((M.pullbackIso y).inv.app (op (Over.mk f)) t)) =
      Scheme.Modules.bigSectionsRestrict (M.pullback y').obj
        ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
          (X := y')).map (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y')))
        ((M.pullbackIso y').hom.app (op (Over.mk (𝟙 y')))
          ((M.pullbackIso y).inv.app (op (Over.mk f)) t)) := by
      have h1 := congrArg (fun φ => φ.hom ((M.pullbackIso y').hom.app
          (op (Over.mk (𝟙 y')))
          ((M.pullbackIso y).inv.app (op (Over.mk f)) t)))
        (PresheafOfModules.pushforward₀Obj_map (Over.post
          (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor) (X := y'))
        (Scheme.bigRingCatSheaf (y'.base)).obj
        (M.pullback y').obj.bigPresheaf
        (op (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'))))
      have hop' : (M.pullback y').obj.bigPresheaf.map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y')).op.map
            (op (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y')))) =
        (M.pullback y').obj.bigPresheaf.map
          (((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
              (X := y')).map
            (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'))).op) := rfl
      have h2 := congrArg (fun φ => φ.hom ((M.pullbackIso y').hom.app
          (op (Over.mk (𝟙 y')))
          ((M.pullbackIso y).inv.app (op (Over.mk f)) t))) hop'
      exact h1.trans h2
    let B : ((Scheme.Modules.pullback (𝟙 y'.base)).obj
        (M.pullback y').obj).val.obj (op ⊤) :=
      (M.pullbackIso y').hom.app (op (Over.mk (𝟙 y')))
        ((M.pullbackIso y).inv.app (op (Over.mk f)) t)
    have hstep3 : (M.pullbackIso y').hom.app (op (Over.mk j_V))
        (M.carrier.val.map (op j_V)
          ((M.pullbackIso y).inv.app (op (Over.mk f)) t)) =
        Scheme.Modules.bigSectionsRestrict (M.pullback y').obj
          ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
            (X := y')).map (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y')))
          B := by
      have hnat := (M.pullbackIso y').hom.naturality
        (op (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y')))
      have h1 := congrArg (fun φ => φ.hom
        ((M.pullbackIso y).inv.app (op (Over.mk f)) t)) hnat
      refine Eq.trans ?_ (Eq.trans h1 ?_)
      · rfl
      · rw [← hQe']
        rfl
    have key : β (((Scheme.Modules.pullbackId y'.base).hom.app
          (M.pullback y').obj).val.app (op ⊤)
        (((Scheme.Modules.pullbackId y'.base).inv.app
          (M.pullback y').obj).val.app (op ⊤)
          ((stackFiniteLocallyFree_transApp M f ⊤).hom t))) =
        β (((Scheme.Modules.pullbackId y'.base).hom.app
          (M.pullback y').obj).val.app (op ⊤) B) := by
      rw [hpid, hL, hstep2, hstep3]
      have h4' := Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE
        (M.pullback y').obj
        ((Over.post (Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor)
          (X := y')).map (Over.homMk j_V (by simp) : Over.mk j_V ⟶ Over.mk (𝟙 y'))) B
      rw [h4']
      change Scheme.Modules.bigSectionsRestrictLE (M.pullback y').obj
        (⊤ : y'.base.Opens).ι
        (show (⊤ : y'.base.Opens).ι ≫ 𝟙 y'.base =
          (⊤ : y'.base.Opens).ι from by simp) ⊤ ⊤ (by simp) B = β
        (((Scheme.Modules.pullbackId y'.base).hom.app
          (M.pullback y').obj).val.app (op ⊤) B)
      have h5' := Scheme.Modules.bigSectionsRestrictLE_apply (M.pullback y').obj
        (⊤ : y'.base.Opens).ι
        (show (⊤ : y'.base.Opens).ι ≫ 𝟙 y'.base =
          (⊤ : y'.base.Opens).ι from by simp) ⊤ ⊤ (by simp) B
      rw [h5', Scheme.Modules.pullbackComp_id_hom
        (⊤ : y'.base.Opens).ι (M.pullback y').obj]
      have h6' := Scheme.Hom.pullbackSectionsLE_naturality
        (g := (⊤ : y'.base.Opens).ι)
        (M := (Scheme.Modules.pullback (𝟙 y'.base)).obj (M.pullback y').obj)
        (U := ⊤)
        (V := ⊤)
        (hV := by simp)
        (N := (M.pullback y').obj)
        (φ := (Scheme.Modules.pullbackId y'.base).hom.app (M.pullback y').obj)
        (s := B)
      exact h6'
    refine Eq.trans (hpid2 _).symm (Eq.trans ?_ (hpid2 B))
    rw [hβ.1 key]
  -- Apply the hom component of the identity-pullback isomorphism to `hinv`.
  have hpid' : ∀ w : (M.pullback y').obj.val.obj (op ⊤),
      ((Scheme.Modules.pullbackId y'.base).hom.app
        (M.pullback y').obj).val.app (op ⊤)
        (((Scheme.Modules.pullbackId y'.base).inv.app
          (M.pullback y').obj).val.app (op ⊤) w) = w := by
    intro w
    exact congrArg (fun η => (η.app (M.pullback y').obj).val.app (op ⊤) w)
      (Scheme.Modules.pullbackId y'.base).inv_hom_id
  have hmain : ∀ t : ((Scheme.Modules.pullback f.base).obj
      (M.pullback y).obj).val.obj (op ⊤),
      (stackFiniteLocallyFree_transApp M f ⊤).hom t =
        ((Scheme.Modules.pullbackId y'.base).hom.app
          (M.pullback y').obj).val.app (op ⊤)
          ((M.pullbackIso y').hom.app (op (Over.mk (𝟙 y')))
            ((M.pullbackIso y).inv.app (op (Over.mk f)) t)) := by
    intro t
    exact (hpid' _).symm.trans
      (congrArg (fun w => ((Scheme.Modules.pullbackId y'.base).hom.app
        (M.pullback y').obj).val.app (op ⊤) w) (hinv t))
  -- The top-open component of the transition is the `eqToHom` component followed by
  -- the top-open component of `transApp`.
  have hmor : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        (M.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans M f).hom.hom =
      ⟨(PresheafOfModules.isoMk (fun V => stackFiniteLocallyFree_transApp M f V.unop)
        (fun {_ _} g => stackFiniteLocallyFree_trans_naturality M f g)).hom⟩ := by
    change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
      (M.pullback y)).symm ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
        (M.pullback y)) ≫ _ = _
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hL : ∀ t : ((Scheme.Modules.pullback f.base).obj
      (M.pullback y).obj).val.obj (op ⊤),
      (stackFiniteLocallyFree_trans M f).hom.hom.val.app (op ⊤)
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (M.pullback y)).symm).val.app (op ⊤) t) =
        (stackFiniteLocallyFree_transApp M f ⊤).hom t :=
    fun t => congrArg (fun φ => φ.val.app (op ⊤) t) hmor
  have htrans : (stackFiniteLocallyFree_trans M f).hom.hom.val.app (op ⊤) =
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (M.pullback y))).val.app (op ⊤) ≫
        (stackFiniteLocallyFree_transApp M f ⊤).hom := by
    apply ModuleCat.hom_ext
    ext x
    have hcomp : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (M.pullback y)) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (M.pullback y)).symm = 𝟙 _ := by
      simp [eqToHom_trans]
    have hx : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (M.pullback y)).symm).val.app (op ⊤))
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (M.pullback y))).val.app (op ⊤)) x) = x :=
      congrArg (fun φ => φ.val.app (op ⊤) x) hcomp
    simp only [CategoryTheory.comp_apply]
    exact (congrArg (fun w => (stackFiniteLocallyFree_trans M f).hom.hom.val.app
      (op ⊤) w) hx.symm).trans (hL _)
  rw [htrans]
  apply ModuleCat.hom_ext
  ext x
  simp only [CategoryTheory.comp_apply]
  exact hmain _

end HodgeAtoms.Stack

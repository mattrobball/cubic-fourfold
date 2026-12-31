module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Sites.Big.Module

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For a `StackFiniteLocallyFreeModule` assembled via `stackFiniteLocallyFree_ofTrans`,
`stackFiniteLocallyFree_trans` recovers the input transition isomorphism `trans f`. -/
theorem stackFiniteLocallyFree_trans_ofTrans {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    stackFiniteLocallyFree_trans
        (stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp) f =
      trans f := by
  let M := stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Vop
  let V : y'.base.Opens := Vop.unop
  apply ModuleCat.hom_ext
  ext s
  let s0 : Γ((Scheme.Modules.pullback f.base).obj (obj y).obj, V) :=
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y))).app V s
  let β := V.ι.pullbackSectionsLE (obj y').obj V ⊤ (by simp)
  have hβ : Function.Bijective β :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (obj y').obj V ⊤ rfl
  apply hβ.1
  let y'_V : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨V.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V.ι))).toFunctor.obj y'.fiber⟩
  let j_V : y'_V ⟶ y' := ⟨V.ι, 𝟙 _⟩
  have hLHS : β (((stackFiniteLocallyFree_trans M f).hom.hom.val.app Vop) s) =
      ((M.pullbackIso y').hom.app (op (Over.mk j_V)))
        (((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f))))
          (Scheme.Modules.bigSectionsRestrictLE (obj y).obj V.ι rfl V ⊤ (by simp) s0)) := by
    change β ((Equiv.ofBijective β hβ).symm _) = _
    exact (Equiv.ofBijective β hβ).apply_symm_apply _
  rw [hLHS]
  have htc : (trans (j_V ≫ f)).hom ≫ (trans j_V).inv =
      (FiniteLocallyFreeSheaf.pullbackComp V.ι f.base).inv.app (obj y) ≫
        (FiniteLocallyFreeSheaf.pullback V.ι).map (trans f).hom := by
    rw [trans_comp j_V f]
    simp [Iso.trans_hom, Category.assoc]
    rfl
  have htc_mod :
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (V.ι ≫ f.base) (obj y)).symm ≫
        (trans (j_V ≫ f)).hom.hom ≫ (trans j_V).inv.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj V.ι (obj y')) =
      (Scheme.Modules.pullbackComp V.ι f.base).inv.app (obj y).obj ≫
        (Scheme.Modules.pullback V.ι).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
            (trans f).hom.hom) := by
    have h1 := congrArg (fun α => α.hom) htc
    dsimp [FiniteLocallyFreeSheaf.pullbackComp, FiniteLocallyFreeSheaf.pullback] at h1
    simp only [FiniteLocallyFreeSheaf.pullback_map_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom] at h1
    have h1' : (trans (j_V ≫ f)).hom.hom ≫ (trans j_V).inv.hom =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (V.ι ≫ f.base) (obj y)) ≫
          (Scheme.Modules.pullbackComp V.ι f.base).inv.app (obj y).obj ≫
          (Scheme.Modules.pullback V.ι).map
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm) ≫
          (Scheme.Modules.pullback V.ι).map (trans f).hom.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj V.ι (obj y')).symm := by
      simpa [Category.assoc, eqToHom_map] using h1
    rw [← Category.assoc ((trans (j_V ≫ f)).hom.hom) ((trans j_V).inv.hom), h1']
    simp [Category.assoc, Functor.map_comp]
  have hcomp_app :
      ((M.pullbackIso y').hom.app (op (Over.mk j_V)))
        (((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f))))
          (Scheme.Modules.bigSectionsRestrictLE (obj y).obj V.ι rfl V ⊤ (by simp) s0)) =
      ((Scheme.Modules.pullbackComp V.ι f.base).inv.app (obj y).obj ≫
        (Scheme.Modules.pullback V.ι).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
            (trans f).hom.hom)).app ⊤
        (Scheme.Modules.bigSectionsRestrictLE (obj y).obj V.ι rfl V ⊤ (by simp) s0) := by
    rw [← htc_mod]
    rfl
  rw [hcomp_app, Scheme.Modules.bigSectionsRestrictLE_apply]
  have hcancel :
      ((Scheme.Modules.pullbackComp V.ι f.base).hom.app (obj y).obj ≫
        (Scheme.Modules.pullbackCongr (rfl : V.ι ≫ f.base = V.ι ≫ f.base)).hom.app (obj y).obj) ≫
      (Scheme.Modules.pullbackComp V.ι f.base).inv.app (obj y).obj = 𝟙 _ := by
    change ((Scheme.Modules.pullbackComp V.ι f.base).hom.app (obj y).obj ≫ 𝟙 _) ≫
      (Scheme.Modules.pullbackComp V.ι f.base).inv.app (obj y).obj = 𝟙 _
    rw [Category.comp_id, Iso.hom_inv_id_app]
  change ((Scheme.Modules.pullback V.ι).map
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
        (trans f).hom.hom)).app ⊤
      (((Scheme.Modules.pullbackComp V.ι f.base).inv.app (obj y).obj).app ⊤
        (((Scheme.Modules.pullbackComp V.ι f.base).hom.app (obj y).obj ≫
          (Scheme.Modules.pullbackCongr rfl).hom.app (obj y).obj).app ⊤
            (V.ι.pullbackSectionsLE ((Scheme.Modules.pullback f.base).obj (obj y).obj) V ⊤
              (by simp) s0))) = _
  have hcancel_app := congrArg
    (fun α => α.app ⊤ (V.ι.pullbackSectionsLE ((Scheme.Modules.pullback f.base).obj (obj y).obj) V ⊤
      (by simp) s0)) hcancel
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hcancel_app
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [hcancel_app, Scheme.Hom.pullbackSectionsLE_naturality]
  have hs0 : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
      (trans f).hom.hom).app V s0 = ((trans f).hom.hom.val.app Vop) s := by
    dsimp [s0]
    have hcomp : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (obj y)).symm ≫
        (trans f).hom.hom = (trans f).hom.hom := by simp
    exact congrArg (fun α => α.app V s) hcomp
  rw [hs0]
  rfl

end HodgeAtoms.Stack

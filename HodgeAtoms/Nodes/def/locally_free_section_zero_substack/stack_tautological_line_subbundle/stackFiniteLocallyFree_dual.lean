module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
section CartesianConstructor


theorem stackFiniteLocallyFree_dual_trans_id {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 y.base) (M.pullback y) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans M (𝟙 y)).op).symm =
      (FiniteLocallyFreeSheaf.pullbackId y.base).app (M.pullback y).dual := by
  have h_id : stackFiniteLocallyFree_trans M (𝟙 y) =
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
  rw [h_id]
  apply Iso.ext
  exact FiniteLocallyFreeSheaf.pullbackDualIso_hom_id (M.pullback y)

end CartesianConstructor

section CartesianConstructor


theorem stackFiniteLocallyFree_dual_trans_comp {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z)
    {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y) :
    FiniteLocallyFreeSheaf.pullbackDualIso (f ≫ g).base (M.pullback y) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans M (f ≫ g)).op).symm =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y).dual ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso g.base (M.pullback y) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans M g).op).symm)) ≪≫
      (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M.pullback y') ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans M f).op).symm) := by
  have h_comp : stackFiniteLocallyFree_trans M (f ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (M.pullback y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (stackFiniteLocallyFree_trans M g)) ≪≫
      stackFiniteLocallyFree_trans M f := by
    let φ_fg : (Scheme.Modules.pullback (f.base ≫ g.base)).obj (M.pullback y).obj ⟶ (M.pullback y'').obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g).base (M.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans M (f ≫ g)).hom.hom
    let φ_g : (Scheme.Modules.pullback g.base).obj (M.pullback y).obj ⟶ (M.pullback y').obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans M g).hom.hom
    let φ_f : (Scheme.Modules.pullback f.base).obj (M.pullback y').obj ⟶ (M.pullback y'').obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y')).symm ≫
        (stackFiniteLocallyFree_trans M f).hom.hom
    have hmod : (Scheme.Modules.pullbackComp f.base g.base).hom.app (M.pullback y).obj ≫ φ_fg =
        (Scheme.Modules.pullback f.base).map φ_g ≫ φ_f := by
      apply ((Scheme.Modules.pullbackPushforwardAdjunction f.base).homEquiv _ _).injective
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro W
      cases W with | op W₀ =>
      let W : y'.base.Opens := W₀
      apply ModuleCat.hom_ext
      ext s₀
      let s : Γ((Scheme.Modules.pullback g.base).obj (M.pullback y).obj, W) := s₀
      have htrans_app : ∀ {a b : Z.toSchPseudofunctor.CoGrothendieck} (e : a ⟶ b)
          (V : a.base.Opens) (x : Γ((Scheme.Modules.pullback e.base).obj (M.pullback b).obj, V)),
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj e.base (M.pullback b)).symm ≫
            (stackFiniteLocallyFree_trans M e).hom.hom).app V x =
          (stackFiniteLocallyFree_transApp M e V).hom x := by
        intro a b e V x
        have hmor : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj e.base (M.pullback b)).symm ≫
            (stackFiniteLocallyFree_trans M e).hom.hom =
            ⟨(PresheafOfModules.isoMk (fun V => stackFiniteLocallyFree_transApp M e V.unop)
              (fun {_ _} g => stackFiniteLocallyFree_trans_naturality M e g)).hom⟩ := by
          change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj e.base (M.pullback b)).symm ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj e.base (M.pullback b)) ≫ _ = _
          rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact congrArg (fun φ => φ.app V x) hmor
      have hL_adj := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply f.base
        ((Scheme.Modules.pullbackComp f.base g.base).hom.app (M.pullback y).obj ≫ φ_fg) W s
      have hR_adj := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply f.base
        ((Scheme.Modules.pullback f.base).map φ_g ≫ φ_f) W s
      change (((Scheme.Modules.pullbackPushforwardAdjunction f.base).homEquiv _ _
          ((Scheme.Modules.pullbackComp f.base g.base).hom.app (M.pullback y).obj ≫ φ_fg)).app W) s =
        (((Scheme.Modules.pullbackPushforwardAdjunction f.base).homEquiv _ _
          ((Scheme.Modules.pullback f.base).map φ_g ≫ φ_f)).app W) s
      rw [hL_adj, hR_adj]
      let U : y''.base.Opens := f.base ⁻¹ᵁ W
      let βU := U.ι.pullbackSectionsLE (M.pullback y'').obj U ⊤ (by simp)
      have hβU : Function.Bijective βU :=
        Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y'').obj U ⊤ rfl
      apply hβU.1
      let y''_U : Z.toSchPseudofunctor.CoGrothendieck :=
        ⟨U.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op U.ι))).toFunctor.obj y''.fiber⟩
      let j_U : y''_U ⟶ y'' := ⟨U.ι, 𝟙 _⟩
      let y'_W : Z.toSchPseudofunctor.CoGrothendieck :=
        ⟨W.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op W.ι))).toFunctor.obj y'.fiber⟩
      let j_W : y'_W ⟶ y' := ⟨W.ι, 𝟙 _⟩
      let k : U.toScheme ⟶ W.toScheme := f.base.resLE W U le_rfl
      have hk : k ≫ W.ι = U.ι ≫ f.base := Scheme.Hom.resLE_comp_ι f.base (le_rfl : U ≤ f.base ⁻¹ᵁ W)
      have hkZ_ex : ∃ kZ : y''_U ⟶ y'_W, kZ.base = k ∧ kZ ≫ j_W = j_U ≫ f := by
        let := Z.isGroupoid y''_U.base
        let m := (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.map j_W.fiber
        let t := (Z.toSchPseudofunctor.mapComp j_W.base.op.toLoc k.op.toLoc).hom.toNatTrans.app y'.fiber
        have e : (Z.toSchPseudofunctor.map (j_U ≫ f).base.op.toLoc).toFunctor.obj y'.fiber =
            (Z.toSchPseudofunctor.map (k ≫ j_W.base).op.toLoc).toFunctor.obj y'.fiber := by
          change (Z.toSchPseudofunctor.map (U.ι ≫ f.base).op.toLoc).toFunctor.obj y'.fiber =
            (Z.toSchPseudofunctor.map (k ≫ W.ι).op.toLoc).toFunctor.obj y'.fiber
          rw [hk]
        let kZ : y''_U ⟶ y'_W := ⟨k, (j_U ≫ f).fiber ≫ eqToHom e ≫ t ≫ inv m⟩
        refine ⟨kZ, rfl, ?_⟩
        apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ hk
        dsimp [kZ, m, t]
        simp
      obtain ⟨kZ, hkZ_base, hkZ⟩ := hkZ_ex
      -- Compute LHS
      have hLHS_app :
          ((Scheme.Modules.pullbackComp f.base g.base).hom.app (M.pullback y).obj ≫ φ_fg).app U
            (f.base.pullbackSections ((Scheme.Modules.pullback g.base).obj (M.pullback y).obj) W s) =
          (stackFiniteLocallyFree_transApp M (f ≫ g) U).hom
            (((Scheme.Modules.pullbackComp f.base g.base).hom.app (M.pullback y).obj).app U
              (f.base.pullbackSections ((Scheme.Modules.pullback g.base).obj (M.pullback y).obj) W s)) := by
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        exact htrans_app (f ≫ g) U _
      have hLHS1 :
          βU (((Scheme.Modules.pullbackComp f.base g.base).hom.app (M.pullback y).obj ≫ φ_fg).app U
              (f.base.pullbackSections ((Scheme.Modules.pullback g.base).obj (M.pullback y).obj) W s)) =
            ((M.pullbackIso y'').hom.app (op (Over.mk j_U)))
              (((M.pullbackIso y).inv.app (op (Over.mk (j_U ≫ (f ≫ g)))))
                (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj U.ι rfl U ⊤ (by simp)
                  (((Scheme.Modules.pullbackComp f.base g.base).hom.app (M.pullback y).obj).app U
                    (f.base.pullbackSections ((Scheme.Modules.pullback g.base).obj (M.pullback y).obj) W s)))) := by
        rw [hLHS_app]
        change βU ((Equiv.ofBijective βU hβU).symm _) = _
        exact (Equiv.ofBijective βU hβU).apply_symm_apply _
      have hLHS_sec :
          Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj U.ι rfl U ⊤ (by simp)
              (((Scheme.Modules.pullbackComp f.base g.base).hom.app (M.pullback y).obj).app U
                (f.base.pullbackSections ((Scheme.Modules.pullback g.base).obj (M.pullback y).obj) W s)) =
            Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj (U.ι ≫ f.base) (Category.assoc _ _ _)
              W ⊤ (by rw [← hk]; simp) s := by
        have h1 := Scheme.Modules.bigSectionsRestrictLE_comp (M.pullback y).obj f.base rfl U.ι rfl
          W U ⊤ le_rfl (by simp) s
        have h2 : Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj f.base rfl W U le_rfl s =
            ((Scheme.Modules.pullbackComp f.base g.base).hom.app (M.pullback y).obj).app U
              (f.base.pullbackSections ((Scheme.Modules.pullback g.base).obj (M.pullback y).obj) W s) := by
          rw [Scheme.Modules.bigSectionsRestrictLE_apply]
          simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
            Category.comp_id]
          exact congrArg _ (Scheme.Hom.pullbackSectionsLE_self f.base _ W s)
        rw [← h2]
        exact h1
      -- Compute RHS
      have hRHS_app :
          ((Scheme.Modules.pullback f.base).map φ_g ≫ φ_f).app U
            (f.base.pullbackSections ((Scheme.Modules.pullback g.base).obj (M.pullback y).obj) W s) =
          (stackFiniteLocallyFree_transApp M f U).hom
            (f.base.pullbackSections (M.pullback y').obj W (φ_g.app W s)) := by
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Scheme.Hom.pullbackSections_naturality f.base _ W φ_g s]
        exact htrans_app f U _
      have hRHS1 :
          βU (((Scheme.Modules.pullback f.base).map φ_g ≫ φ_f).app U
              (f.base.pullbackSections ((Scheme.Modules.pullback g.base).obj (M.pullback y).obj) W s)) =
            ((M.pullbackIso y'').hom.app (op (Over.mk j_U)))
              (((M.pullbackIso y').inv.app (op (Over.mk (j_U ≫ f))))
                (Scheme.Modules.bigSectionsRestrictLE (M.pullback y').obj U.ι rfl U ⊤ (by simp)
                  (f.base.pullbackSections (M.pullback y').obj W (φ_g.app W s)))) := by
        rw [hRHS_app]
        change βU ((Equiv.ofBijective βU hβU).symm _) = _
        exact (Equiv.ofBijective βU hβU).apply_symm_apply _
      have hRHS_sec1 :
          Scheme.Modules.bigSectionsRestrictLE (M.pullback y').obj U.ι rfl U ⊤ (by simp)
              (f.base.pullbackSections (M.pullback y').obj W (φ_g.app W s)) =
            Scheme.Modules.bigSectionsRestrict (M.pullback y').obj
              (Over.homMk k hk : Over.mk (U.ι ≫ f.base) ⟶ Over.mk W.ι)
              (W.ι.pullbackSectionsLE (M.pullback y').obj W ⊤ (by simp) (φ_g.app W s)) := by
        have h1 := Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE (M.pullback y').obj
          (Over.homMk k hk : Over.mk (U.ι ≫ f.base) ⟶ Over.mk W.ι) W (by simp)
          (by rw [← hk]; simp) (φ_g.app W s)
        have h2 := Scheme.Modules.bigSectionsRestrictLE_pullbackSectionsLE (M.pullback y').obj U.ι rfl
          W U ⊤ le_rfl (by simp) (by rw [← hk]; simp) (φ_g.app W s)
        rw [Scheme.Hom.pullbackSectionsLE_self] at h2
        exact h2.trans h1.symm
      have hRHS_sec2 :
          W.ι.pullbackSectionsLE (M.pullback y').obj W ⊤ (by simp) (φ_g.app W s) =
            ((M.pullbackIso y').hom.app (op (Over.mk j_W)))
              (((M.pullbackIso y).inv.app (op (Over.mk (j_W ≫ g))))
                (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.ι rfl W ⊤ (by simp) s)) := by
        let βW := W.ι.pullbackSectionsLE (M.pullback y').obj W ⊤ (by simp)
        have hβW : Function.Bijective βW :=
          Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y').obj W ⊤ rfl
        rw [htrans_app g W s]
        change βW ((Equiv.ofBijective βW hβW).symm _) = _
        exact (Equiv.ofBijective βW hβW).apply_symm_apply _
      have hLHS_sec2 :
          Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj (U.ι ≫ f.base) (Category.assoc _ _ _)
              W ⊤ (by rw [← hk]; simp) s =
            Scheme.Modules.bigSectionsRestrict (M.pullback y).obj
              (Over.homMk k (by dsimp; rw [← Category.assoc, hk, Category.assoc]) :
                Over.mk (U.ι ≫ (f.base ≫ g.base)) ⟶ Over.mk (W.ι ≫ g.base))
              (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.ι rfl W ⊤ (by simp) s) := by
        rw [Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE]
        have hcomp := Scheme.Modules.bigSectionsRestrictLE_comp (M.pullback y).obj W.ι rfl k
          (by rw [← Category.assoc, hk, Category.assoc]) W ⊤ ⊤ (by simp) (by simp) s
        exact (Scheme.Modules.bigSectionsRestrictLE_congr (M.pullback y).obj hk _ W ⊤ _ s).symm.trans hcomp.symm
      rw [hLHS1, hLHS_sec, hLHS_sec2, hRHS1, hRHS_sec1, hRHS_sec2]
      congr 1
      let ky' : Over.mk (j_U ≫ f) ⟶ Over.mk j_W := Over.homMk kZ hkZ
      let ky : Over.mk (j_U ≫ (f ≫ g)) ⟶ Over.mk (j_W ≫ g) :=
        Over.homMk kZ (by dsimp; rw [← Category.assoc, hkZ, Category.assoc])
      have hnat_y' := congrArg (fun φ => φ.hom (((M.pullbackIso y').hom.app (op (Over.mk j_W)))
          (((M.pullbackIso y).inv.app (op (Over.mk (j_W ≫ g))))
            (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.ι rfl W ⊤ (by simp) s))))
        ((M.pullbackIso y').inv.naturality ky'.op)
      have hcancel_y' := congrArg (fun η => (η.app (op (Over.mk j_W))).hom
          (((M.pullbackIso y).inv.app (op (Over.mk (j_W ≫ g))))
            (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.ι rfl W ⊤ (by simp) s)))
        (M.pullbackIso y').hom_inv_id
      have hnat_y := congrArg (fun φ => φ.hom
          (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.ι rfl W ⊤ (by simp) s))
        ((M.pullbackIso y).inv.naturality ky.op)
      have hky'_post : (Over.post (forget Z.toSchPseudofunctor) (X := y')).map ky' =
          (Over.homMk k hk : Over.mk (U.ι ≫ f.base) ⟶ Over.mk W.ι) := by
        ext; exact hkZ_base
      have hky_post : (Over.post (forget Z.toSchPseudofunctor) (X := y)).map ky =
          (Over.homMk k (by change k ≫ W.ι ≫ g.base = U.ι ≫ f.base ≫ g.base; rw [← Category.assoc, hk, Category.assoc]) :
            Over.mk (U.ι ≫ (f.base ≫ g.base)) ⟶ Over.mk (W.ι ≫ g.base)) := by
        ext; exact hkZ_base
      have hgoal_y :
          ((M.pullbackIso y).inv.app (op (Over.mk (j_U ≫ (f ≫ g)))))
            (Scheme.Modules.bigSectionsRestrict (M.pullback y).obj
              (Over.homMk k (by dsimp; rw [← Category.assoc, hk, Category.assoc]) :
                Over.mk (U.ι ≫ (f.base ≫ g.base)) ⟶ Over.mk (W.ι ≫ g.base))
              (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.ι rfl W ⊤ (by simp) s)) =
          ((M.pullbackIso y).inv.app (op (Over.mk (j_U ≫ (f ≫ g)))))
            (Scheme.Modules.bigSectionsRestrict (M.pullback y).obj
              ((Over.post (forget Z.toSchPseudofunctor) (X := y)).map ky)
              (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.ι rfl W ⊤ (by simp) s)) :=
        congrArg (fun φ => ((M.pullbackIso y).inv.app (op (Over.mk (j_U ≫ (f ≫ g)))))
          (Scheme.Modules.bigSectionsRestrict (M.pullback y).obj φ _)) hky_post.symm
      have hgoal_y' :
          ((M.pullbackIso y').inv.app (op (Over.mk (j_U ≫ f))))
            (Scheme.Modules.bigSectionsRestrict (M.pullback y').obj
              (Over.homMk k hk : Over.mk (U.ι ≫ f.base) ⟶ Over.mk W.ι)
              (((M.pullbackIso y').hom.app (op (Over.mk j_W)))
                (((M.pullbackIso y).inv.app (op (Over.mk (j_W ≫ g))))
                  (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.ι rfl W ⊤ (by simp) s)))) =
          ((M.pullbackIso y').inv.app (op (Over.mk (j_U ≫ f))))
            (Scheme.Modules.bigSectionsRestrict (M.pullback y').obj
              ((Over.post (forget Z.toSchPseudofunctor) (X := y')).map ky')
              (((M.pullbackIso y').hom.app (op (Over.mk j_W)))
                (((M.pullbackIso y).inv.app (op (Over.mk (j_W ≫ g))))
                  (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.ι rfl W ⊤ (by simp) s)))) :=
        congrArg (fun φ => ((M.pullbackIso y').inv.app (op (Over.mk (j_U ≫ f))))
          (Scheme.Modules.bigSectionsRestrict (M.pullback y').obj φ _)) hky'_post.symm
      exact hgoal_y.trans <| (hnat_y.trans <|
        (congrArg (M.carrier.val.map kZ.op).hom hcancel_y'.symm).trans hnat_y'.symm).trans hgoal_y'.symm
    apply Iso.ext
    apply (Scheme.Modules.isFiniteLocallyFree y''.base).ι.map_injective
    have hmod' := congrArg (fun k =>
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g).base (M.pullback y)) ≫
        (Scheme.Modules.pullbackComp f.base g.base).inv.app (M.pullback y).obj ≫ k) hmod
    dsimp only [φ_fg, φ_g, φ_f] at hmod'
    change (stackFiniteLocallyFree_trans M (f ≫ g)).hom.hom =
      (((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (M.pullback y)).hom ≫
        ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans M g).hom).hom) ≫
        (stackFiniteLocallyFree_trans M f).hom.hom
    rw [FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Iso.inv_hom_id_app_assoc] at hmod' ⊢
    exact hmod'
  rw [h_comp]
  apply Iso.ext
  have h1 := FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp f.base g.base (M.pullback y)
  have h2 := FiniteLocallyFreeSheaf.pullbackDualIso_naturality f.base (stackFiniteLocallyFree_trans M g).inv
  have hL_map :
      FiniteLocallyFreeSheaf.dualFunctor.map
          ((stackFiniteLocallyFree_trans M f).inv ≫
            (FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans M g).inv ≫
            (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).hom.app (M.pullback y)).op =
        FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).hom.app (M.pullback y)).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans M g).inv).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M f).inv.op := by
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
  have hR_map :
      (FiniteLocallyFreeSheaf.pullback f.base).map
          ((FiniteLocallyFreeSheaf.pullbackDualIso g.base (M.pullback y)).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M g).inv.op) =
        (FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.pullbackDualIso g.base (M.pullback y)).hom ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M g).inv.op) :=
    (FiniteLocallyFreeSheaf.pullback f.base).map_comp _ _
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.op_inv, Iso.app_hom, Iso.app_inv]
  refine (congrArg ((FiniteLocallyFreeSheaf.pullbackDualIso (f.base ≫ g.base) (M.pullback y)).hom ≫ ·)
    hL_map).trans ?_
  calc
    (FiniteLocallyFreeSheaf.pullbackDualIso (f.base ≫ g.base) (M.pullback y)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).hom.app (M.pullback y)).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans M g).inv).op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M f).inv.op
      = ((FiniteLocallyFreeSheaf.pullbackDualIso (f.base ≫ g.base) (M.pullback y)).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).hom.app (M.pullback y)).op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans M g).inv).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M f).inv.op :=
        (Category.assoc _ _ _).symm
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (M.pullback y).dual ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.pullbackDualIso g.base (M.pullback y)).hom ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f.base
            ((FiniteLocallyFreeSheaf.pullback g.base).obj (M.pullback y))).hom) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans M g).inv).op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M f).inv.op :=
        congrArg (· ≫ _) h1
    _ = (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (M.pullback y).dual ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.pullbackDualIso g.base (M.pullback y)).hom ≫
          ((FiniteLocallyFreeSheaf.pullbackDualIso f.base
            ((FiniteLocallyFreeSheaf.pullback g.base).obj (M.pullback y))).hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map
              ((FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_trans M g).inv).op) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M f).inv.op :=
        (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
          (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
    _ = (FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (M.pullback y).dual ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.pullbackDualIso g.base (M.pullback y)).hom ≫
          ((FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M g).inv.op) ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M.pullback y')).hom) ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M f).inv.op :=
        congrArg (fun k => _ ≫ _ ≫ k ≫ _) h2.symm
    _ = ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (M.pullback y).dual ≫
          ((FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.pullbackDualIso g.base (M.pullback y)).hom ≫
          (FiniteLocallyFreeSheaf.pullback f.base).map
            (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M g).inv.op))) ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M.pullback y')).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M f).inv.op :=
        (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)).trans
          (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun k => (_ ≫ k) ≫ _) hR_map.symm

end CartesianConstructor

section CartesianConstructor


/-- The dual of a `StackFiniteLocallyFreeModule Z`, with scheme pullback `(M.pullback y).dual`
and transition isomorphisms induced by `stackFiniteLocallyFree_trans M`. -/
def stackFiniteLocallyFree_dual {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z) :
    StackFiniteLocallyFreeModule Z :=
  stackFiniteLocallyFree_ofTrans
    (fun y => (M.pullback y).dual)
    (fun f =>
      FiniteLocallyFreeSheaf.pullbackDualIso f.base (M.pullback _) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans M f).op).symm)
    (stackFiniteLocallyFree_dual_trans_id M)
    (fun f g => stackFiniteLocallyFree_dual_trans_comp M f g)

end CartesianConstructor

end HodgeAtoms.Stack

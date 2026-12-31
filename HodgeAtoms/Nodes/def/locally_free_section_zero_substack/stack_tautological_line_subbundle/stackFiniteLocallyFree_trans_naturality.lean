module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_transApp

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CartesianConstructor


theorem stackFiniteLocallyFree_trans_naturality {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
    {V W : y'.base.Opensᵒᵖ} (g : V ⟶ W) :
    ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj).val.map g ≫
        (ModuleCat.restrictScalars _).map (stackFiniteLocallyFree_transApp M f W.unop).hom =
      (stackFiniteLocallyFree_transApp M f V.unop).hom ≫
        (M.pullback y').obj.val.map g := by
  have hWV : W.unop ≤ V.unop := g.unop.le
  apply ModuleCat.hom_ext
  ext s
  let βW := W.unop.ι.pullbackSectionsLE (M.pullback y').obj W.unop ⊤ (by simp)
  have hβW : Function.Bijective βW :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y').obj W.unop ⊤ rfl
  apply hβW.1
  let y'_V : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨V.unop.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V.unop.ι))).toFunctor.obj y'.fiber⟩
  let j_V : y'_V ⟶ y' := ⟨V.unop.ι, 𝟙 _⟩
  let y'_W : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨W.unop.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op W.unop.ι))).toFunctor.obj y'.fiber⟩
  let j_W : y'_W ⟶ y' := ⟨W.unop.ι, 𝟙 _⟩
  let k : W.unop.toScheme ⟶ V.unop.toScheme := y'.base.homOfLE hWV
  have hk : k ≫ V.unop.ι = W.unop.ι := by simp [k]
  have hfib_eq : y'_W.fiber =
      (Z.toSchPseudofunctor.map ((unop V).ι.op.toLoc ≫ k.op.toLoc)).toFunctor.obj y'.fiber := by
    dsimp [y'_W]
    rw [← hk]
    exact congrArg (fun m => (Z.toSchPseudofunctor.map m).toFunctor.obj y'.fiber)
      (Quiver.Hom.comp_toLoc (unop V).ι.op k.op).symm
  let kZ : y'_W ⟶ y'_V :=
    { base := k
      fiber := eqToHom hfib_eq ≫
        (Z.toSchPseudofunctor.mapComp V.unop.ι.op.toLoc k.op.toLoc).hom.toNatTrans.app y'.fiber }
  have hkZ : kZ ≫ j_V = j_W := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hk ?_
    have hfib : (kZ ≫ j_V).fiber = eqToHom hfib_eq := by
      change (eqToHom hfib_eq ≫
            (Z.toSchPseudofunctor.mapComp V.unop.ι.op.toLoc k.op.toLoc).hom.toNatTrans.app y'.fiber) ≫
          (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.map (𝟙 _) ≫
          (Z.toSchPseudofunctor.mapComp V.unop.ι.op.toLoc k.op.toLoc).inv.toNatTrans.app y'.fiber =
        eqToHom hfib_eq
      have hinv :
          (Z.toSchPseudofunctor.mapComp V.unop.ι.op.toLoc k.op.toLoc).hom.toNatTrans.app y'.fiber ≫
            (Z.toSchPseudofunctor.mapComp V.unop.ι.op.toLoc k.op.toLoc).inv.toNatTrans.app y'.fiber =
          𝟙 _ := by
        rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
        rfl
      have hmapid :
          (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.map (𝟙 _) ≫
            (Z.toSchPseudofunctor.mapComp V.unop.ι.op.toLoc k.op.toLoc).inv.toNatTrans.app y'.fiber =
          (Z.toSchPseudofunctor.mapComp V.unop.ι.op.toLoc k.op.toLoc).inv.toNatTrans.app y'.fiber :=
        (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (eqToHom hfib_eq ≫ ·)
        ((congrArg (_ ≫ ·) hmapid).trans hinv)).trans (Category.comp_id _)
    refine hfib.trans ?_
    exact (Category.id_comp _).symm
  let ky' : Over.mk j_W ⟶ Over.mk j_V := Over.homMk kZ hkZ
  let ky : Over.mk (j_W ≫ f) ⟶ Over.mk (j_V ≫ f) :=
    Over.homMk kZ (by dsimp; rw [← Category.assoc, hkZ])
  have hLHS :
      βW (((stackFiniteLocallyFree_transApp M f W.unop).hom)
          (((Scheme.Modules.pullback f.base).obj (M.pullback y).obj).presheaf.map g s)) =
        ((M.pullbackIso y').hom.app (op (Over.mk j_W)))
          (((M.pullbackIso y).inv.app (op (Over.mk (j_W ≫ f))))
            (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.unop.ι rfl W.unop ⊤ (by simp)
              (((Scheme.Modules.pullback f.base).obj (M.pullback y).obj).presheaf.map g s))) := by
    change βW ((Equiv.ofBijective βW hβW).symm _) = _
    exact (Equiv.ofBijective βW hβW).apply_symm_apply _
  have hRHS1 :
      βW ((M.pullback y').obj.presheaf.map g ((stackFiniteLocallyFree_transApp M f V.unop).hom s)) =
        Scheme.Modules.bigSectionsRestrict (M.pullback y').obj
          (Over.homMk k hk : Over.mk W.unop.ι ⟶ Over.mk V.unop.ι)
          (V.unop.ι.pullbackSectionsLE (M.pullback y').obj V.unop ⊤ (by simp)
            ((stackFiniteLocallyFree_transApp M f V.unop).hom s)) := by
    have hmap :
        βW ((M.pullback y').obj.presheaf.map g ((stackFiniteLocallyFree_transApp M f V.unop).hom s)) =
          W.unop.ι.pullbackSectionsLE (M.pullback y').obj V.unop ⊤
            (by rw [← hk]; simp) ((stackFiniteLocallyFree_transApp M f V.unop).hom s) :=
      Scheme.Hom.pullbackSectionsLE_map W.unop.ι (M.pullback y').obj V.unop ⊤ _ g.unop (by simp) _
    rw [hmap]
    exact (Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE (M.pullback y').obj
      (Over.homMk k hk : Over.mk W.unop.ι ⟶ Over.mk V.unop.ι) V.unop (by simp) (by rw [← hk]; simp) _).symm
  have hRHS2 :
      V.unop.ι.pullbackSectionsLE (M.pullback y').obj V.unop ⊤ (by simp)
          ((stackFiniteLocallyFree_transApp M f V.unop).hom s) =
        ((M.pullbackIso y').hom.app (op (Over.mk j_V)))
          (((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f))))
            (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V.unop.ι rfl V.unop ⊤ (by simp) s)) := by
    let βV := V.unop.ι.pullbackSectionsLE (M.pullback y').obj V.unop ⊤ (by simp)
    have hβV : Function.Bijective βV :=
      Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y').obj V.unop ⊤ rfl
    change βV ((Equiv.ofBijective βV hβV).symm _) = _
    exact (Equiv.ofBijective βV hβV).apply_symm_apply _
  have hsec :
      Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj W.unop.ι rfl W.unop ⊤ (by simp)
          (((Scheme.Modules.pullback f.base).obj (M.pullback y).obj).presheaf.map g s) =
        Scheme.Modules.bigSectionsRestrict (M.pullback y).obj
          (Over.homMk k (by simp [k]) : Over.mk (W.unop.ι ≫ f.base) ⟶ Over.mk (V.unop.ι ≫ f.base))
          (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V.unop.ι rfl V.unop ⊤ (by simp) s) := by
    have h := Scheme.Modules.bigSectionsRestrict_homMk_homOfLE (M.pullback y).obj (Over.mk f.base) hWV
      rfl rfl s
    exact h.symm
  have hnat_y := congrArg (fun φ => φ.hom
      (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V.unop.ι rfl V.unop ⊤ (by simp) s))
    ((M.pullbackIso y).inv.naturality ky.op)
  have hnat_y' := congrArg (fun φ => φ.hom
      (((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f))))
        (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V.unop.ι rfl V.unop ⊤ (by simp) s)))
    ((M.pullbackIso y').hom.naturality ky'.op)
  change βW (((stackFiniteLocallyFree_transApp M f W.unop).hom)
      (((Scheme.Modules.pullback f.base).obj (M.pullback y).obj).presheaf.map g s)) =
    βW ((M.pullback y').obj.presheaf.map g ((stackFiniteLocallyFree_transApp M f V.unop).hom s))
  rw [hLHS, hRHS1, hRHS2, hsec]
  exact (congrArg (((M.pullbackIso y').hom.app (op (Over.mk j_W))).hom) hnat_y).trans hnat_y'

end CartesianConstructor

end HodgeAtoms.Stack

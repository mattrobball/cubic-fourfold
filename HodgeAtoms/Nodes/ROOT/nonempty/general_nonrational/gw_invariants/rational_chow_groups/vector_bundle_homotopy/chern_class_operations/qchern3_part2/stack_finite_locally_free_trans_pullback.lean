module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The transition isomorphism of a pulled-back Cartesian module along a morphism
is the transition isomorphism of the original module along the image morphism. -/
@[blueprint "stackFiniteLocallyFree_trans_pullback"]
theorem stackFiniteLocallyFree_trans_pullback {X' X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (M : StackFiniteLocallyFreeModule X)
    {y' y : X'.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M) f =
      stackFiniteLocallyFree_trans M
        ((Pseudofunctor.CoGrothendieck.map g).map f) := by
  have factor_over : ∀ {w₁ w₂ w₃ : X.toSchPseudofunctor.CoGrothendieck}
      (a₀ : w₁ ⟶ w₃) (g₀ : w₂ ⟶ w₃) (f₀ : w₁.base ⟶ w₂.base)
      (_ : f₀ ≫ g₀.base = a₀.base), ∃ b : w₁ ⟶ w₂, b.base = f₀ ∧ b ≫ g₀ = a₀ := by
    intro w₁ w₂ w₃ a₀ g₀ f₀ h
    let := X.isGroupoid w₁.base
    let k := (X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.map g₀.fiber
    let t := (X.toSchPseudofunctor.mapComp g₀.base.op.toLoc f₀.op.toLoc).hom.toNatTrans.app
      w₃.fiber
    have e : (X.toSchPseudofunctor.map a₀.base.op.toLoc).toFunctor.obj w₃.fiber =
        (X.toSchPseudofunctor.map (f₀ ≫ g₀.base).op.toLoc).toFunctor.obj w₃.fiber := by rw [h]
    let b : w₁ ⟶ w₂ := ⟨f₀, a₀.fiber ≫ eqToHom e ≫ t ≫ inv k⟩
    refine ⟨b, rfl, ?_⟩
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
    dsimp [b, k, t]
    simp
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Vop
  let V : y'.base.Opens := Vop.unop
  let yV1 : X'.toSchPseudofunctor.CoGrothendieck :=
    ⟨V.toScheme, (X'.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V.ι))).toFunctor.obj
      y'.fiber⟩
  let jV1 : yV1 ⟶ y' := ⟨V.ι, 𝟙 _⟩
  let yV2 : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨V.toScheme, (X.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V.ι))).toFunctor.obj
      ((Pseudofunctor.CoGrothendieck.map g).obj y').fiber⟩
  let jV2 : yV2 ⟶ (Pseudofunctor.CoGrothendieck.map g).obj y' := ⟨V.ι, 𝟙 _⟩
  let β := V.ι.pullbackSectionsLE
    (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y')).obj V ⊤ (by simp)
  have hβ : Function.Bijective β :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι
      (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y')).obj V ⊤ rfl
  obtain ⟨φl, hφbase, hφcomp⟩ := factor_over
    ((Pseudofunctor.CoGrothendieck.map g).map jV1) jV2 (𝟙 V.toScheme)
    (by change (𝟙 V.toScheme) ≫ V.ι = V.ι; simp)
  apply ModuleCat.hom_ext
  ext s
  change (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M)
      f).hom.hom.val.app (op V) s =
    (stackFiniteLocallyFree_trans M
      ((Pseudofunctor.CoGrothendieck.map g).map f)).hom.hom.val.app (op V) s
  apply hβ.1
  let t1 : Γ((Scheme.Modules.pullback f.base).obj
      (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).obj, V) :=
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
      ((stackFiniteLocallyFree_pullback g M).pullback y))).val.app (op V) s
  let t2 : Γ((Scheme.Modules.pullback
      ((Pseudofunctor.CoGrothendieck.map g).map f).base).obj
      (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).obj, V) :=
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
      ((Pseudofunctor.CoGrothendieck.map g).map f).base
      (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)))).val.app (op V) s
  let a : Γ((Scheme.Modules.pullback (V.ι ≫ f.base)).obj
      (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).obj, ⊤) :=
    Scheme.Modules.bigSectionsRestrictLE
      (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).obj V.ι rfl V ⊤ (by simp) t1
  have hN : β ((stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M)
        f).hom.hom.val.app (op V) s) =
      ((stackFiniteLocallyFree_pullback g M).pullbackIso y').hom.app (op (Over.mk jV1))
        (((stackFiniteLocallyFree_pullback g M).pullbackIso y).inv.app
          (op (Over.mk (jV1 ≫ f)))
          (Scheme.Modules.bigSectionsRestrictLE
            ((stackFiniteLocallyFree_pullback g M).pullback y).obj V.ι rfl V ⊤ (by simp) t1)) := by
    have hβN : Function.Bijective (V.ι.pullbackSectionsLE
        ((stackFiniteLocallyFree_pullback g M).pullback y').obj V ⊤ (by simp)) :=
      Scheme.Modules.bijective_pullbackSectionsLE_ι
        ((stackFiniteLocallyFree_pullback g M).pullback y').obj V ⊤ rfl
    have h1N : (V.ι.pullbackSectionsLE
          ((stackFiniteLocallyFree_pullback g M).pullback y').obj V ⊤ (by simp))
        ((stackFiniteLocallyFree_transApp (stackFiniteLocallyFree_pullback g M) f V).hom t1) =
        ((stackFiniteLocallyFree_pullback g M).pullbackIso y').hom.app (op (Over.mk jV1))
          (((stackFiniteLocallyFree_pullback g M).pullbackIso y).inv.app
            (op (Over.mk (jV1 ≫ f)))
            (Scheme.Modules.bigSectionsRestrictLE
              ((stackFiniteLocallyFree_pullback g M).pullback y).obj V.ι rfl V ⊤ (by simp)
              t1)) := by
      change (V.ι.pullbackSectionsLE
          ((stackFiniteLocallyFree_pullback g M).pullback y').obj V ⊤ (by simp))
        ((Equiv.ofBijective _ hβN).symm _) = _
      exact (Equiv.ofBijective _ hβN).apply_symm_apply _
    have hmor : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((stackFiniteLocallyFree_pullback g M).pullback y)).symm ≫
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M) f).hom.hom =
        ⟨(PresheafOfModules.isoMk
          (fun V => stackFiniteLocallyFree_transApp (stackFiniteLocallyFree_pullback g M)
            f V.unop)
          (fun {_ _} gg => stackFiniteLocallyFree_trans_naturality
            (stackFiniteLocallyFree_pullback g M) f gg)).hom⟩ := by
      change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((stackFiniteLocallyFree_pullback g M).pullback y)).symm ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((stackFiniteLocallyFree_pullback g M).pullback y)) ≫ _ = _
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hL : ∀ t : _,
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M)
            f).hom.hom.val.app (op V)
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((stackFiniteLocallyFree_pullback g M).pullback y)).symm).val.app (op V) t) =
          (stackFiniteLocallyFree_transApp (stackFiniteLocallyFree_pullback g M) f V).hom t :=
      fun t => congrArg (fun φ => φ.val.app (op V) t) hmor
    have hcomp : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((stackFiniteLocallyFree_pullback g M).pullback y)) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((stackFiniteLocallyFree_pullback g M).pullback y)).symm = 𝟙 _ := by
      simp [eqToHom_trans]
    have hx : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((stackFiniteLocallyFree_pullback g M).pullback y)).symm).val.app (op V)) t1 = s :=
      congrArg (fun φ => φ.val.app (op V) s) hcomp
    have htrans1 : (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g M)
          f).hom.hom.val.app (op V) s =
        (stackFiniteLocallyFree_transApp (stackFiniteLocallyFree_pullback g M) f V).hom t1 :=
      (congrArg (fun w => (stackFiniteLocallyFree_trans
        (stackFiniteLocallyFree_pullback g M) f).hom.hom.val.app (op V) w) hx.symm).trans
        (hL _)
    rw [htrans1]
    exact h1N
  have hM : β ((stackFiniteLocallyFree_trans M
        ((Pseudofunctor.CoGrothendieck.map g).map f)).hom.hom.val.app (op V) s) =
      (M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y')).hom.app (op (Over.mk jV2))
        ((M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y)).inv.app
          (op (Over.mk (jV2 ≫ (Pseudofunctor.CoGrothendieck.map g).map f)))
          (Scheme.Modules.bigSectionsRestrictLE
            (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).obj V.ι rfl V ⊤ (by simp)
            t2)) := by
    have h1M : β ((stackFiniteLocallyFree_transApp M
          ((Pseudofunctor.CoGrothendieck.map g).map f) V).hom t2) =
        (M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y')).hom.app
          (op (Over.mk jV2))
          ((M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y)).inv.app
            (op (Over.mk (jV2 ≫ (Pseudofunctor.CoGrothendieck.map g).map f)))
            (Scheme.Modules.bigSectionsRestrictLE
              (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).obj V.ι rfl V ⊤
              (by simp) t2)) := by
      change β ((Equiv.ofBijective β hβ).symm _) = _
      exact (Equiv.ofBijective β hβ).apply_symm_apply _
    have hmor : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          ((Pseudofunctor.CoGrothendieck.map g).map f).base
          (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y))).symm ≫
          (stackFiniteLocallyFree_trans M
            ((Pseudofunctor.CoGrothendieck.map g).map f)).hom.hom =
        ⟨(PresheafOfModules.isoMk
          (fun V => stackFiniteLocallyFree_transApp M
            ((Pseudofunctor.CoGrothendieck.map g).map f) V.unop)
          (fun {_ _} gg => stackFiniteLocallyFree_trans_naturality M
            ((Pseudofunctor.CoGrothendieck.map g).map f) gg)).hom⟩ := by
      change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          ((Pseudofunctor.CoGrothendieck.map g).map f).base
          (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y))).symm ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          ((Pseudofunctor.CoGrothendieck.map g).map f).base
          (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y))) ≫ _ = _
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hL : ∀ t : _,
        (stackFiniteLocallyFree_trans M
            ((Pseudofunctor.CoGrothendieck.map g).map f)).hom.hom.val.app (op V)
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
            ((Pseudofunctor.CoGrothendieck.map g).map f).base
            (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y))).symm).val.app
            (op V) t) =
          (stackFiniteLocallyFree_transApp M
            ((Pseudofunctor.CoGrothendieck.map g).map f) V).hom t :=
      fun t => congrArg (fun φ => φ.val.app (op V) t) hmor
    have hcomp : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
          ((Pseudofunctor.CoGrothendieck.map g).map f).base
          (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y))) ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
            ((Pseudofunctor.CoGrothendieck.map g).map f).base
            (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y))).symm = 𝟙 _ := by
      simp [eqToHom_trans]
    have hx : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
            ((Pseudofunctor.CoGrothendieck.map g).map f).base
            (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y))).symm).val.app
          (op V)) t2 = s :=
      congrArg (fun φ => φ.val.app (op V) s) hcomp
    have htrans2 : (stackFiniteLocallyFree_trans M
          ((Pseudofunctor.CoGrothendieck.map g).map f)).hom.hom.val.app (op V) s =
        (stackFiniteLocallyFree_transApp M
          ((Pseudofunctor.CoGrothendieck.map g).map f) V).hom t2 :=
      (congrArg (fun w => (stackFiniteLocallyFree_trans M
        ((Pseudofunctor.CoGrothendieck.map g).map f)).hom.hom.val.app (op V) w) hx.symm).trans
        (hL _)
    rw [htrans2]
    exact h1M
  rw [hN, hM]
  let ψ : Over.mk ((Pseudofunctor.CoGrothendieck.map g).map (jV1 ≫ f)) ⟶
      Over.mk (jV2 ≫ (Pseudofunctor.CoGrothendieck.map g).map f) :=
    Over.homMk φl (by show φl ≫ (jV2 ≫ (Pseudofunctor.CoGrothendieck.map g).map f) = (Pseudofunctor.CoGrothendieck.map g).map (jV1 ≫ f); rw [← Category.assoc, hφcomp, ← Functor.map_comp])
  let ψ' : Over.mk ((Pseudofunctor.CoGrothendieck.map g).map jV1) ⟶ Over.mk jV2 :=
    Over.homMk φl hφcomp
  have hpost : (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
      (X := (Pseudofunctor.CoGrothendieck.map g).obj y)).map ψ =
      𝟙 (Over.mk (V.ι ≫ f.base)) := by
    ext
    exact hφbase
  have hpost' : (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
      (X := (Pseudofunctor.CoGrothendieck.map g).obj y')).map ψ' =
      𝟙 (Over.mk V.ι) := by
    ext
    exact hφbase
  have hbig : (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).obj.bigPresheaf.map
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
          (X := (Pseudofunctor.CoGrothendieck.map g).obj y)).map ψ).op a =
      a := by
    have hid : (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).obj.bigPresheaf.map
          ((𝟙 (Over.mk (V.ι ≫ f.base))).op) = 𝟙 _ :=
      (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y)).obj.bigPresheaf.map_id _
    rw [hpost]
    exact congrArg (fun φ => φ.hom a) hid
  have hbig' : ∀ b, (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y')).obj.bigPresheaf.map
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
          (X := (Pseudofunctor.CoGrothendieck.map g).obj y')).map ψ').op b =
      b := by
    intro b
    have hid : (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y')).obj.bigPresheaf.map
          ((𝟙 (Over.mk V.ι)).op) = 𝟙 _ :=
      (M.pullback ((Pseudofunctor.CoGrothendieck.map g).obj y')).obj.bigPresheaf.map_id _
    rw [hpost']
    exact congrArg (fun φ => φ.hom b) hid
  have hstepInv : (M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y)).inv.app
        (op (Over.mk ((Pseudofunctor.CoGrothendieck.map g).map (jV1 ≫ f)))) a =
      M.carrier.val.map (op φl)
        ((M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y)).inv.app
          (op (Over.mk (jV2 ≫ (Pseudofunctor.CoGrothendieck.map g).map f))) a) := by
    have h1 := congrArg (fun φ => φ.hom a)
      ((M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y)).inv.naturality ψ.op)
    refine (congrArg _ hbig.symm).trans ?_
    exact h1
  have hstepHom : ∀ b, (M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y')).hom.app
        (op (Over.mk ((Pseudofunctor.CoGrothendieck.map g).map jV1)))
        (M.carrier.val.map (op φl) b) =
      (M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y')).hom.app
        (op (Over.mk jV2)) b := by
    intro b
    have h1 := congrArg (fun φ => φ.hom b)
      ((M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y')).hom.naturality ψ'.op)
    refine h1.trans ?_
    exact hbig' _
  change (M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y')).hom.app
        (op (Over.mk ((Pseudofunctor.CoGrothendieck.map g).map jV1)))
        ((M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y)).inv.app
          (op (Over.mk ((Pseudofunctor.CoGrothendieck.map g).map (jV1 ≫ f)))) a) =
      (M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y')).hom.app (op (Over.mk jV2))
        ((M.pullbackIso ((Pseudofunctor.CoGrothendieck.map g).obj y)).inv.app
          (op (Over.mk (jV2 ≫ (Pseudofunctor.CoGrothendieck.map g).map f))) a)
  rw [hstepInv]
  exact hstepHom _
  end HodgeAtoms.Stack

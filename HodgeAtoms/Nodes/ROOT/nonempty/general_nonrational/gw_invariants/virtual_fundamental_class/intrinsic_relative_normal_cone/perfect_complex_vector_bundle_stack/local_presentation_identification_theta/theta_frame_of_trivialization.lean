module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.dual_frame_of_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_local_frames

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}

/-- The `k`-th section of `(thetaPFl Z).obj N` over `c` corresponding under the realization
comparison to `e0⁻¹` of the `k`-th standard basis section of the free sheaf on `Fin n`. -/
def thetaTrivBasisSection
    (Z : thetaCharts (F := F)) (N : FiniteLocallyFreeSheaf (thetaV Z))
    {U' : AsSmall.{1} F.CoGrothendieck}
    (c : U' ⟶ (thetaQ (F := F)).obj Z)
    (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map c).left)).obj N ≅
      FiniteLocallyFreeSheaf.free
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).obj U').left) (Fin n))
    (k : Fin n) :
    ((thetaPFl (site := site) Z).obj N).val.obj (op (Over.mk c)) :=
  ((flatSlice_vectorModuleRealizationBundle F site ((thetaQ (F := F)).obj Z)).comparison.inv.app
      ((FiniteLocallyFreeSheaf.toQuasicoherent (thetaV Z)).obj N)).app (op (Over.mk c))
    (ULift.up ((e0.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj _ N)).val.app (op ⊤)
      ((SheafOfModules.freeSection
        (R := ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).obj U').left).ringCatSheaf) k).eval (op ⊤))))

/-- Under the realization comparison at `c`, `thetaTrivBasisSection` corresponds to `e0⁻¹`
applied to the `k`-th standard basis section of the free sheaf on `Fin n`. -/
theorem thetaTrivBasisSection_comparison
    (Z : thetaCharts (F := F)) (N : FiniteLocallyFreeSheaf (thetaV Z))
    {U' : AsSmall.{1} F.CoGrothendieck}
    (c : U' ⟶ (thetaQ (F := F)).obj Z)
    (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map c).left)).obj N ≅
      FiniteLocallyFreeSheaf.free
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).obj U').left) (Fin n))
    (k : Fin n) :
    ((flatSlice_vectorModuleRealizationBundle F site ((thetaQ (F := F)).obj Z)).comparison.hom.app
        ((FiniteLocallyFreeSheaf.toQuasicoherent (thetaV Z)).obj N)).app (op (Over.mk c))
      (thetaTrivBasisSection (site := site) Z N c n e0 k) =
    ULift.up ((e0.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj _ N)).val.app (op ⊤)
      ((SheafOfModules.freeSection
        (R := ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).obj U').left).ringCatSheaf) k).eval (op ⊤))) := by
  let r := flatSlice_vectorModuleRealizationBundle F site ((thetaQ (F := F)).obj Z)
  let Nqc := (FiniteLocallyFreeSheaf.toQuasicoherent (thetaV Z)).obj N
  let y := ULift.up ((e0.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj _ N)).val.app
    (op ⊤)
    ((SheafOfModules.freeSection
      (R := ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
        Pseudofunctor.CoGrothendieck.forget F).obj U').left).ringCatSheaf) k).eval (op ⊤)))
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app r.comparison.inv_hom_id Nqc) (op (Over.mk c))) y
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app] at h
  exact h

/-- Given a trivialization `e0` of the pullback of `N` along `c`, the sections
`thetaTrivBasisSection` form a basis of the sections of `(thetaPFl Z).obj N` over `c`
over `(thetaRFl Z)(c)`. -/
theorem thetaTrivBasisSection_isBasis
    (Z : thetaCharts (F := F)) (N : FiniteLocallyFreeSheaf (thetaV Z))
    {U' : AsSmall.{1} F.CoGrothendieck}
    (c : U' ⟶ (thetaQ (F := F)).obj Z)
    (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map c).left)).obj N ≅
      FiniteLocallyFreeSheaf.free
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).obj U').left) (Fin n)) :
    ∃ b : Module.Basis (ULift.{1} (Fin n))
        ((thetaRFl (site := site) Z).obj.obj (op (Over.mk c)))
        (((thetaPFl (site := site) Z).obj N).val.obj (op (Over.mk c))),
      ∀ k : ULift.{1} (Fin n),
        b k = thetaTrivBasisSection (site := site) Z N c n e0 k.down := by
  classical
  let Q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
    Pseudofunctor.CoGrothendieck.forget F
  let U := (thetaQ (F := F)).obj Z
  let V := thetaV Z
  let W' : Scheme.{0} := (Q.obj U').left
  let f : W' ⟶ V := (Q.map c).left
  let r := flatSlice_vectorModuleRealizationBundle F site U
  let Nqc := (FiniteLocallyFreeSheaf.toQuasicoherent V).obj N
  let B : (Over U)ᵒᵖ := op (Over.mk c)
  let R₁ := (thetaRFl (site := site) Z).obj.obj B
  let R₂ := W'.sheaf.obj.obj (op ⊤)
  let M₁ := ((thetaPFl (site := site) Z).obj N).val.obj B
  let M₂ := ((Scheme.Modules.pullback f).obj N.obj).val.obj (op ⊤)
  let F₂ := (SheafOfModules.free (R := W'.ringCatSheaf) (Fin n)).val.obj (op ⊤)
  let σ : R₁ ≃+* R₂ :=
    { toFun := fun a => (r.ringIso.hom.app B a).down
      invFun := fun a => r.ringIso.inv.app B (ULift.up a)
      left_inv := fun a => by
        dsimp only
        rw [ULift.up_down]
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app r.ringIso.hom_inv_id B) a
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app] at h
        exact h
      right_inv := fun a => by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app r.ringIso.inv_hom_id B) (ULift.up a)
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app] at h
        exact congrArg ULift.down h
      map_mul' := fun a₁ a₂ => congrArg ULift.down (map_mul (r.ringIso.hom.app B).hom a₁ a₂)
      map_add' := fun a₁ a₂ => congrArg ULift.down (map_add (r.ringIso.hom.app B).hom a₁ a₂) }
  let e0Mod : (Scheme.Modules.pullback f).obj N.obj ≅
      SheafOfModules.free (R := W'.ringCatSheaf) (Fin n) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f N).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree W').ι.mapIso e0 ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj W' (Fin n))
  let e0Top : F₂ ≃ₗ[R₂] M₂ :=
    { toFun := fun v => e0Mod.inv.val.app (op ⊤) v
      invFun := fun w => e0Mod.hom.val.app (op ⊤) w
      map_add' := fun v₁ v₂ => map_add (e0Mod.inv.val.app (op ⊤)).hom v₁ v₂
      map_smul' := fun a v => map_smul (e0Mod.inv.val.app (op ⊤)).hom a v
      left_inv := fun v => by
        have h := ConcreteCategory.congr_hom
          (congrArg (fun φ : SheafOfModules.free (R := W'.ringCatSheaf) (Fin n) ⟶
              SheafOfModules.free (R := W'.ringCatSheaf) (Fin n) => φ.val.app (op ⊤))
            e0Mod.inv_hom_id) v
        exact h
      right_inv := fun w => by
        have h := ConcreteCategory.congr_hom
          (congrArg (fun φ : (Scheme.Modules.pullback f).obj N.obj ⟶
              (Scheme.Modules.pullback f).obj N.obj => φ.val.app (op ⊤))
            e0Mod.hom_inv_id) w
        exact h }
  let bF : Module.Basis (Fin n) R₂ F₂ :=
    TauCeti.SheafOfModules.freeBasis (R := W'.sheaf) (Fin n) (op ⊤)
  let bM₂ : Module.Basis (Fin n) R₂ M₂ := bF.map e0Top
  have hcomp_hom_inv : ∀ y,
      (r.comparison.hom.app Nqc).app B ((r.comparison.inv.app Nqc).app B y) = y := by
    intro y
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app r.comparison.inv_hom_id Nqc) B) y
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app] at h
    exact h
  have hcomp_inv_hom : ∀ x,
      (r.comparison.inv.app Nqc).app B ((r.comparison.hom.app Nqc).app B x) = x := by
    intro x
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app r.comparison.hom_inv_id Nqc) B) x
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app] at h
    exact h
  let ψ : M₁ ≃ₗ[R₁] (ULift.{1} (Fin n) → R₁) :=
    { toFun := fun x k =>
        σ.symm (bM₂.equivFun (show M₂ from ((r.comparison.hom.app Nqc).app B x).down) k.down)
      invFun := fun v => (r.comparison.inv.app Nqc).app B
        (ULift.up (bM₂.equivFun.symm (fun j => σ (v (ULift.up j)))))
      map_add' := fun x₁ x₂ => by
        funext k
        have hadd : (show M₂ from ((r.comparison.hom.app Nqc).app B (x₁ + x₂)).down) =
            (show M₂ from ((r.comparison.hom.app Nqc).app B x₁).down) +
              (show M₂ from ((r.comparison.hom.app Nqc).app B x₂).down) := by
          rw [map_add]
          rfl
        rw [hadd, map_add, Pi.add_apply, map_add]
        rfl
      map_smul' := fun a x => by
        funext k
        have hsmul : (show M₂ from ((r.comparison.hom.app Nqc).app B (a • x)).down) =
            σ a • (show M₂ from ((r.comparison.hom.app Nqc).app B x).down) :=
          congrArg ULift.down (r.comparison_smul Nqc B a x)
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, σ.symm_apply_apply]
        rfl
      left_inv := fun x => by
        dsimp only
        have hfun : (fun j : Fin n =>
            σ (σ.symm (bM₂.equivFun (show M₂ from ((r.comparison.hom.app Nqc).app B x).down) j))) =
            bM₂.equivFun (show M₂ from ((r.comparison.hom.app Nqc).app B x).down) := by
          funext j
          exact σ.apply_symm_apply _
        rw [hfun, bM₂.equivFun.symm_apply_apply, ULift.up_down]
        exact hcomp_inv_hom x
      right_inv := fun v => by
        funext k
        dsimp only
        rw [hcomp_hom_inv, ULift.up_down, bM₂.equivFun.apply_symm_apply]
        exact σ.symm_apply_apply (v k) }
  let b : Module.Basis (ULift.{1} (Fin n)) R₁ M₁ := Module.Basis.ofEquivFun ψ
  refine ⟨b, fun k => ?_⟩
  have hψbk : ψ (b k) = Pi.single (M := fun _ => R₁) k (1 : R₁) := by
    funext i
    rw [← Module.Basis.ofEquivFun_repr_apply ψ (b k) i, Module.Basis.repr_self,
      Finsupp.single_apply, Pi.single_apply]
    simp only [eq_comm]
  have hbk : b k = ψ.symm (Pi.single (M := fun _ => R₁) k (1 : R₁)) := by
    apply ψ.injective
    rw [hψbk, ψ.apply_symm_apply]
  rw [hbk]
  have hsingle : (fun j : Fin n => σ (Pi.single (M := fun _ => R₁) k (1 : R₁) (ULift.up j))) =
      Pi.single (M := fun _ => R₂) k.down (1 : R₂) := by
    funext j
    simp only [Pi.single_apply]
    split_ifs with h1 h2 h2
    · exact map_one σ
    · exfalso; exact h2 (congrArg ULift.down h1)
    · exfalso; exact h1 (by cases k; exact congrArg ULift.up h2)
    · exact map_zero σ
  have hbm2 : bM₂.equivFun.symm (Pi.single (M := fun _ => R₂) k.down (1 : R₂)) = bM₂ k.down := by
    apply bM₂.equivFun.injective
    rw [bM₂.equivFun.apply_symm_apply]
    funext j
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    simp only [eq_comm]
  show (r.comparison.inv.app Nqc).app B
      (ULift.up (bM₂.equivFun.symm
        (fun j => σ (Pi.single (M := fun _ => R₁) k (1 : R₁) (ULift.up j))))) =
    thetaTrivBasisSection (site := site) Z N c n e0 k.down
  rw [hsingle, hbm2]
  change (r.comparison.inv.app Nqc).app B (ULift.up (e0Top (bF k.down))) = _
  rw [TauCeti.SheafOfModules.freeBasis_apply (R := W'.sheaf) (Fin n) (op ⊤) k.down]
  have he0Mod_inv : e0Mod.inv =
      e0.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f N) := by
    dsimp only [e0Mod]
    simp only [Iso.trans_inv, eqToIso.inv, eqToHom_refl,
      Category.id_comp]
    rfl
  change (r.comparison.inv.app Nqc).app B
      (ULift.up (e0Mod.inv.val.app (op ⊤)
        ((SheafOfModules.freeSection (R := W'.ringCatSheaf) k.down).eval (op ⊤)))) = _
  rw [he0Mod_inv]
  rfl

/-- Given a trivialization `e0` of the pullback of `N` along `c`, there is a free frame of
`((thetaPFl Z).obj N).over (Over.mk c)` whose `k`-th basis inclusion evaluates on `1` at
the terminal object `Over.mk (𝟙 (Over.mk c))` to `thetaTrivBasisSection`. -/
theorem exists_thetaPFl_over_frame_of_trivialization
    (Z : thetaCharts (F := F)) (N : FiniteLocallyFreeSheaf (thetaV Z))
    {U' : AsSmall.{1} F.CoGrothendieck}
    (c : U' ⟶ (thetaQ (F := F)).obj Z)
    (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map c).left)).obj N ≅
      FiniteLocallyFreeSheaf.free
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).obj U').left) (Fin n)) :
    ∃ e : SheafOfModules.free
        (R := ringCatSheaf ((thetaRFl (site := site) Z).over (Over.mk c)))
        (ULift.{1} (Fin n)) ≅
      ((thetaPFl (site := site) Z).obj N).over (Over.mk c),
      ∀ k : ULift.{1} (Fin n),
        ((SheafOfModules.ιFree
            (R := ringCatSheaf ((thetaRFl (site := site) Z).over (Over.mk c))) k ≫
          e.hom).val.app (op (Over.mk (𝟙 (Over.mk c)))))
          (1 : ((thetaRFl (site := site) Z).over (Over.mk c)).obj.obj
            (op (Over.mk (𝟙 (Over.mk c))))) =
        thetaTrivBasisSection (site := site) Z N c n e0 k.down := by
  let R_c := (thetaRFl (site := site) Z).over (Over.mk c)
  let E := (thetaPFl (site := site) Z).obj N
  let E_c : SheafOfModules.{1} (ringCatSheaf R_c) := E.over (Over.mk c)
  let X0 : Over (Over.mk c) := Over.mk (𝟙 (Over.mk c))
  obtain ⟨t⟩ := thetaPFl_over_free_of_localTrivialization (site := site) Z N c n
    (e0 ≪≫ (FiniteLocallyFreeSheaf.pullbackFreeIso _ (Fin n)).symm)
  obtain ⟨b, hb⟩ := thetaTrivBasisSection_isBasis (site := site) Z N c n e0
  let eOver : E.val.obj (op (Over.mk c)) ≃ₗ[(thetaRFl (site := site) Z).obj.obj (op (Over.mk c))]
      E_c.val.obj (op X0) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b_c : Module.Basis (ULift.{1} (Fin n)) (R_c.obj.obj (op X0)) (E_c.val.obj (op X0)) :=
    b.map eOver
  let s : ULift.{1} (Fin n) → E_c.sections :=
    fun k => (E.overSectionsEquiv (Over.mk c)).symm
      (thetaTrivBasisSection (site := site) Z N c n e0 k.down)
  have hs : ∀ k : ULift.{1} (Fin n), (s k).eval (op X0) = b_c k := by
    intro k
    calc (s k).eval (op X0)
        = E.overSectionsEquiv (Over.mk c) (s k) :=
            (SheafOfModules.overSectionsEquiv_apply E (Over.mk c) (s k)).symm
      _ = thetaTrivBasisSection (site := site) Z N c n e0 k.down :=
            (E.overSectionsEquiv (Over.mk c)).apply_symm_apply _
      _ = b k := (hb k).symm
      _ = b_c k := (Module.Basis.map_apply b eOver k).symm
  have : IsIso (E_c.freeHomEquiv.symm s) :=
    isIso_freeHomEquiv_symm_of_basis (R := R_c)
      (Over.mkIdTerminal (X := Over.mk c)) E_c t s b_c hs
  refine ⟨asIso (E_c.freeHomEquiv.symm s), fun k => ?_⟩
  have hι : SheafOfModules.ιFree (R := ringCatSheaf R_c) k ≫
      (asIso (E_c.freeHomEquiv.symm s)).hom = E_c.unitHomEquiv.symm (s k) := by
    change SheafOfModules.ιFree k ≫ E_c.freeHomEquiv.symm s = _
    rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply]
  rw [hι]
  have hval := TauCeti.SheafOfModules.unitHomEquiv_symm_val_app (s k) (op X0)
    (1 : (ringCatSheaf R_c).obj.obj (op X0))
  refine hval.trans ?_
  rw [one_smul]
  exact (SheafOfModules.overSectionsEquiv_apply E (Over.mk c) (s k)).symm.trans
    ((E.overSectionsEquiv (Over.mk c)).apply_symm_apply _)

end HodgeAtoms.Stack

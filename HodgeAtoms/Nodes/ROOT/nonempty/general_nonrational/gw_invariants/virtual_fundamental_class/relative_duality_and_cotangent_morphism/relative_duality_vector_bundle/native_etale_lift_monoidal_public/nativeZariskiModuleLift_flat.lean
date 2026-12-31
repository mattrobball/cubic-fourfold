module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- The native Zariski module lift of a flat sheaf of modules is flat over the lifted
Zariski ring sheaf: the equational criterion for flatness transports along the lift,
since sections of the lift are the universe lifts of the original sections. -/
theorem nativeZariskiModuleLift_flat_obj.{u} (T : Scheme.{u}) {M : T.Modules}
    (hM : _root_.Flat.{u} T.sheaf M) :
    _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      ((nativeZariskiModuleLift T).obj M) := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let F := nativeZariskiModuleLift T
  have hEqM := CategoryTheory.Sheaf.equationalFlat_of_flat T.sheaf M hM
  refine CategoryTheory.Sheaf.flat_of_equationalFlat R (F.obj M) ?_
  let iso : F.obj M ≅ (nativeZariskiSheafLift T).obj M :=
    TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R)
      ((nativeZariskiSheafLift T).obj M)
  obtain ⟨ψ, φ, hsmul, hadd, hrest, hrrest⟩ := nativeZariskiPresheafLift_sections T M
  have hcomp : ∀ (U' : (AsSmall.{u + 1} T.Opens)ᵒᵖ) (x : (F.obj M).val.obj U'),
      (iso.inv.val.app U').hom ((iso.hom.val.app U').hom x) = x := by
    intro U' x
    have h := congrFun (congrArg (fun α => (α.val.app U').hom) iso.hom_inv_id) x
    simp only [SheafOfModules.comp_val, NatTrans.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply, SheafOfModules.id_val, NatTrans.id_app, ModuleCat.hom_id,
      LinearMap.id_apply] at h
    exact h
  have hcompInv : ∀ (U' : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (y : ((nativeZariskiPresheafLift T).obj M).obj U'),
      (iso.hom.val.app U').hom ((iso.inv.val.app U').hom y) = y := by
    intro U' y
    have h := congrFun (congrArg (fun α => (α.val.app U').hom) iso.inv_hom_id) y
    simp only [SheafOfModules.comp_val, NatTrans.comp_app, ModuleCat.hom_comp,
      LinearMap.comp_apply, SheafOfModules.id_val, NatTrans.id_app, ModuleCat.hom_id,
      LinearMap.id_apply] at h
    exact h
  have hnatHom : ∀ {W' Z' : (AsSmall.{u + 1} T.Opens)ᵒᵖ} (g : W' ⟶ Z')
      (x : (F.obj M).val.obj W'),
      (iso.hom.val.app Z').hom ((F.obj M).val.map g x) =
        ((nativeZariskiPresheafLift T).obj M).map g ((iso.hom.val.app W').hom x) := by
    intro W' Z' g x
    have h := ConcreteCategory.congr_hom (iso.hom.val.naturality g) x
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  let Φ : ∀ W : AsSmall.{u + 1} T.Opens,
      M.val.obj (Opposite.op (AsSmall.equiv.inverse.obj W)) →+
        ((nativeZariskiPresheafLift T).obj M).obj (Opposite.op W) :=
    fun W => { toFun := fun x => φ (Opposite.op W) (ULift.up x)
               map_zero' := by
                 have h := hsmul (Opposite.op W)
                   (0 : (ringCatSheaf T.sheaf).obj.obj
                     (Opposite.op (AsSmall.equiv.inverse.obj W))) 0
                 simpa using h
               map_add' := fun x y => hadd _ x y }
  unfold CategoryTheory.Sheaf.EquationalFlat
  intro U' n a s hs0
  let U₀ : T.Opens := AsSmall.equiv.inverse.obj U'
  let a0 : Fin n → T.sheaf.obj.obj (Opposite.op U₀) :=
    fun i => (ψ (Opposite.op U')).symm (a i)
  let s0 : Fin n → M.val.obj (Opposite.op U₀) :=
    fun i => ((φ (Opposite.op U')).symm ((iso.hom.val.app (Opposite.op U')).hom (s i))).down
  have haψ : ∀ i, ψ (Opposite.op U') (a0 i) = a i :=
    fun i => (ψ (Opposite.op U')).apply_symm_apply _
  have hsφ : ∀ i, φ (Opposite.op U') (ULift.up (s0 i)) =
      (iso.hom.val.app (Opposite.op U')).hom (s i) := by
    intro i
    show φ (Opposite.op U') (ULift.up ((φ (Opposite.op U')).symm
      ((iso.hom.val.app (Opposite.op U')).hom (s i))).down) = _
    rw [ULift.up_down]
    exact (φ (Opposite.op U')).apply_symm_apply _
  have hrel0 : ∑ i, a0 i • s0 i = 0 := by
    have hinj : Function.Injective (Φ U') :=
      (φ (Opposite.op U')).injective.comp ULift.up_injective
    apply hinj
    show Φ U' (∑ i, a0 i • s0 i) = Φ U' 0
    rw [map_sum, map_zero]
    have step1 : ∀ i, Φ U' (a0 i • s0 i) =
        a i • (iso.hom.val.app (Opposite.op U')).hom (s i) := by
      intro i
      show φ (Opposite.op U') (ULift.up (a0 i • s0 i)) = _
      exact (hsmul _ _ _).trans (congrArg₂ (· • ·) (haψ i) (hsφ i))
    have step2 : ∀ i, a i • (iso.hom.val.app (Opposite.op U')).hom (s i) =
        (iso.hom.val.app (Opposite.op U')).hom (a i • s i) :=
      fun i => (map_smul _ _ _).symm
    exact (Finset.sum_congr rfl (fun i _ => step1 i)).trans
      ((Finset.sum_congr rfl (fun i _ => step2 i)).trans
        ((map_sum _ _ _).symm.trans (by rw [hs0]; exact map_zero _)))
  have hcov := hEqM U₀ n a0 s0 hrel0
  have hmem : Sieve.functorPushforward (AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).functor _ ∈
      ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.inducedTopology (Opens.grothendieckTopology T))
        ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).functor.obj U₀) :=
    CategoryTheory.Functor.IsDenseSubsite.functorPushforward_mem_iff.2 hcov
  have hmem' : Sieve.functorPushforward (AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).functor _ ∈
      ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.inducedTopology (Opens.grothendieckTopology T)) U' := hmem
  refine ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.inducedTopology (Opens.grothendieckTopology T)).superset_covering ?_ hmem'
  intro V' g' hg'
  have hg0 := (CategoryTheory.Sieve.mem_functorPushforward_functor).mp hg'
  obtain ⟨m, b0, t0, hb0, ha0⟩ := hg0
  have hg0eq : ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.map g' ≫ (AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).unitInv.app ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.obj U')) =
      (AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.map g' :=
    Subsingleton.elim _ _
  simp only [hg0eq] at hb0 ha0
  refine ⟨m, fun i k => ψ (Opposite.op V') (b0 i k),
    fun k => (iso.inv.val.app (Opposite.op V')).hom
      (φ (Opposite.op V') (ULift.up (t0 k))), ?_, ?_⟩
  · intro i
    have hkey : (iso.hom.val.app (Opposite.op V')).hom ((F.obj M).val.map g'.op (s i)) =
        (iso.hom.val.app (Opposite.op V')).hom
          (∑ k, ψ (Opposite.op V') (b0 i k) •
            (iso.inv.val.app (Opposite.op V')).hom
              (φ (Opposite.op V') (ULift.up (t0 k)))) := by
      have hb0' : (M.val.map ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.map g').op) (s0 i) =
          ∑ k, b0 i k • t0 k := hb0 i
      rw [hnatHom, ← hsφ i, hrest g'.op (s0 i)]
      show (φ (Opposite.op V')) (ULift.up ((M.val.map ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.map g').op) (s0 i))) =
          (iso.hom.val.app (Opposite.op V')).hom
            (∑ k, ψ (Opposite.op V') (b0 i k) •
              (iso.inv.val.app (Opposite.op V')).hom (φ (Opposite.op V') (ULift.up (t0 k))))
      rw [hb0']
      rw [show φ (Opposite.op V') (ULift.up (∑ k, b0 i k • t0 k)) =
          Φ V' (∑ k, b0 i k • t0 k) from rfl, map_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      show φ (Opposite.op V') (ULift.up (b0 i k • t0 k)) = _
      rw [map_smul, hcompInv, hsmul]
      rfl
    have e1 := hcomp (Opposite.op V') ((F.obj M).val.map g'.op (s i))
    have e2 := hcomp (Opposite.op V')
      (∑ k, ψ (Opposite.op V') (b0 i k) •
        (iso.inv.val.app (Opposite.op V')).hom (φ (Opposite.op V') (ULift.up (t0 k))))
    exact e1.symm.trans ((congrArg _ hkey).trans e2)
  · intro k
    have hterm : ∀ i, (ringCatSheaf R).obj.map g'.op (a i) * ψ (Opposite.op V') (b0 i k) =
        ψ (Opposite.op V')
          (T.sheaf.obj.map ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.map g').op (a0 i) * b0 i k) := by
      intro i
      have h1 : (ringCatSheaf R).obj.map g'.op (a i) =
          ψ (Opposite.op V')
            (T.sheaf.obj.map ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.map g').op (a0 i)) := by
        rw [← haψ i]
        exact hrrest g'.op (a0 i)
      rw [h1, ← map_mul]
    show ∑ i, (ringCatSheaf R).obj.map g'.op (a i) * ψ (Opposite.op V') (b0 i k) = 0
    calc ∑ i, (ringCatSheaf R).obj.map g'.op (a i) * ψ (Opposite.op V') (b0 i k)
        = ∑ i, ψ (Opposite.op V')
            (T.sheaf.obj.map ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.map g').op (a0 i) * b0 i k) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ = ψ (Opposite.op V')
            (∑ i, T.sheaf.obj.map ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.map g').op (a0 i) * b0 i k) :=
          (map_sum _ _ _).symm
      _ = ψ (Opposite.op V') 0 := congrArg _ (ha0 k)
      _ = 0 := map_zero _

end HodgeAtoms

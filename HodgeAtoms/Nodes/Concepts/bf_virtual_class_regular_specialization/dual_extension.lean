module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.LinearAlgebra.Contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.pullback_sections_bijective
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Extend an identification with a finite projective dual to a test algebra,
retaining evaluation on scalar multiples of original sections. -/
theorem regularSpecialization_dualExtension
    {R S A M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (h : IsBaseChange S f)
    (e : M ≃ₗ[R] Module.Dual R A) :
    ∃ E : N ≃+ (A →ₗ[R] S), ∀ m r a, E (r • f m) a = r * algebraMap R S (e m a) := by
  let g := (TensorProduct.comm R S M).trans (TensorProduct.congr e (LinearEquiv.refl R S))
  let l := LinearEquiv.ofBijective (dualTensorHom R A S) dualTensorHom_bijective
  refine ⟨h.equiv.symm.toAddEquiv.trans (g.trans l).toAddEquiv, ?_⟩
  intro m r a
  change dualTensorHom R A S (g (h.equiv.symm (r • f m))) a = _
  rw [show h.equiv.symm (r • f m) = r ⊗ₜ[R] m from h.equiv.symm_apply_eq.mpr
    (h.equiv_tmul r m).symm]
  change dualTensorHom R A S (e m ⊗ₜ[R] r) a = _
  rw [dualTensorHom_apply, Algebra.smul_def, mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- A dual description at an affine chart represents the carrier at every
affine test over it. The formula records the image of each marked section. -/
theorem regularSpecialization_testCarrier {X : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule X) {w z : X.toSchPseudofunctor.CoGrothendieck}
    (t : w ⟶ z) [IsAffine w.base] [IsAffine z.base]
    {A : Type u} [AddCommGroup A] [Module Γ(z.base, ⊤) A]
    [Module.Finite Γ(z.base, ⊤) A] [Module.Projective Γ(z.base, ⊤) A]
    (e : L.carrier.val.obj (op z) ≃ₗ[Γ(z.base, ⊤)] Module.Dual Γ(z.base, ⊤) A) :
    letI : Algebra Γ(z.base, ⊤) Γ(w.base, ⊤) := (Scheme.Γ.map t.base.op).hom.toAlgebra
    (∀ P : L.carrier.val.obj (op w) → Prop,
      (∀ (m : L.carrier.val.obj (op z)) (r : Γ(w.base, ⊤)),
        P (r • (show L.carrier.val.obj (op w) from L.carrier.val.map t.op m))) →
      (∀ x y, P x → P y → P (x + y)) → ∀ x, P x) ∧
    ∃ E : L.carrier.val.obj (op w) ≃+ (A →ₗ[Γ(z.base, ⊤)] Γ(w.base, ⊤)),
      ∀ (m : L.carrier.val.obj (op z)) (r : Γ(w.base, ⊤)) (a : A),
        E (r • (show L.carrier.val.obj (op w) from L.carrier.val.map t.op m)) a =
          r * t.base.appTop (e m a) := by
  -- Use the Cartesianity square from the affine carrier argument in
  -- prestable_marked_cotangent_representation/unique.lean.
  let : Algebra Γ(z.base, ⊤) Γ(w.base, ⊤) := (Scheme.Γ.map t.base.op).hom.toAlgebra
  let : Module Γ(z.base, ⊤) (L.carrier.val.obj (op w)) :=
    Module.compHom (L.carrier.val.obj (op w)) (Scheme.Γ.map t.base.op).hom
  have : IsScalarTower Γ(z.base, ⊤) Γ(w.base, ⊤) (L.carrier.val.obj (op w)) :=
    IsScalarTower.of_compHom _ _ _
  let M : z.base.Modules := (L.pullback z).obj
  have : M.IsLocallyFree := (L.pullback z).property.1
  have : M.IsQuasicoherent := inferInstance
  let : Module Γ(z.base, ⊤) Γ((Scheme.Modules.pullback t.base).obj M, ⊤) :=
    Module.compHom Γ((Scheme.Modules.pullback t.base).obj M, ⊤) (algebraMap Γ(z.base, ⊤) Γ(w.base, ⊤))
  have : IsScalarTower Γ(z.base, ⊤) Γ(w.base, ⊤) Γ((Scheme.Modules.pullback t.base).obj M, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let hA : ∀ r : Γ(z.base, ⊤), algebraMap Γ(z.base, ⊤) Γ(w.base, ⊤) r =
      t.base.appLE ⊤ ⊤ le_top r := by
    intro r
    have h : t.base.app ⊤ = t.base.appLE ⊤ ⊤ le_top := (Scheme.Hom.appLE_eq_app t.base (U := ⊤)).symm
    exact congrArg (fun m => m.hom r) h
  let ψ : Γ(M, ⊤) →ₗ[Γ(z.base, ⊤)] Γ((Scheme.Modules.pullback t.base).obj M, ⊤) :=
    { toFun := t.base.pullbackSectionsLE M ⊤ ⊤ le_top
      map_add' := map_add _
      map_smul' := fun r s =>
        ((t.base.pullbackSectionsLE M ⊤ ⊤ le_top).map_smulₛₗ r s).trans
          (congrArg (· • _) (hA r).symm) }
  have hbc : IsBaseChange Γ(w.base, ⊤) ψ :=
    t.base.isBaseChange_pullbackSectionsLE M (isAffineOpen_top z.base) (isAffineOpen_top w.base)
      le_top hA ψ (fun _ => rfl)
  let hbij0 := bijective_pullbackSectionsLE_top (𝟙 z.base) M le_top
  let e0Lin : Γ(M, ⊤) →ₗ[Γ(z.base, ⊤)] Γ((Scheme.Modules.pullback (𝟙 z.base)).obj M, ⊤) :=
    { toFun := Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top
      map_add' := map_add _
      map_smul' := fun r s => by
        have h1 := (Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top).map_smulₛₗ r s
        have h2 : (Scheme.Hom.appLE (𝟙 z.base) ⊤ ⊤ le_top).hom r = r := by
          rw [Scheme.Hom.appLE_eq_id_of_eq_id rfl ⊤ le_top]
          rfl
        exact h1.trans (congrArg (· • _) h2) }
  let e0 : Γ(M, ⊤) ≃ₗ[Γ(z.base, ⊤)] Γ((Scheme.Modules.pullback (𝟙 z.base)).obj M, ⊤) :=
    LinearEquiv.ofBijective e0Lin hbij0
  let isoZHom := (L.pullbackIso z).hom.app (op (Over.mk (𝟙 z)))
  let isoZInv := (L.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))
  let isoWHom := (L.pullbackIso z).hom.app (op (Over.mk t))
  let isoWInv := (L.pullbackIso z).inv.app (op (Over.mk t))
  let eZ : Γ((Scheme.Modules.pullback (𝟙 z.base)).obj M, ⊤) ≃ₗ[Γ(z.base, ⊤)]
      L.carrier.val.obj (op z) :=
    { toFun := isoZInv.hom
      invFun := isoZHom.hom
      map_add' := isoZInv.hom.map_add
      map_smul' := isoZInv.hom.map_smul
      left_inv := fun s => congrArg (fun η => (η.app (op (Over.mk (𝟙 z)))).hom s)
        (L.pullbackIso z).inv_hom_id
      right_inv := fun s => congrArg (fun η => (η.app (op (Over.mk (𝟙 z)))).hom s)
        (L.pullbackIso z).hom_inv_id }
  let eW : Γ((Scheme.Modules.pullback t.base).obj M, ⊤) ≃ₗ[Γ(w.base, ⊤)]
      L.carrier.val.obj (op w) :=
    { toFun := isoWInv.hom
      invFun := isoWHom.hom
      map_add' := isoWInv.hom.map_add
      map_smul' := isoWInv.hom.map_smul
      left_inv := fun s => congrArg (fun η => (η.app (op (Over.mk t))).hom s)
        (L.pullbackIso z).inv_hom_id
      right_inv := fun s => congrArg (fun η => (η.app (op (Over.mk t))).hom s)
        (L.pullbackIso z).hom_inv_id }
  let e₁ : Γ(M, ⊤) ≃ₗ[Γ(z.base, ⊤)] L.carrier.val.obj (op z) := e0.trans eZ
  let φ : (L.carrier.val.obj (op z)) →ₗ[Γ(z.base, ⊤)] (L.carrier.val.obj (op w)) :=
    { toFun := fun s => L.carrier.val.map t.op s
      map_add' := fun s₁ s₂ => map_add (L.carrier.val.map t.op).hom s₁ s₂
      map_smul' := fun r s => (L.carrier.val.map t.op).hom.map_smul r s }
  have hcomm : φ.comp e₁.toLinearMap =
      (eW.toLinearMap.restrictScalars Γ(z.base, ⊤)).comp ψ := by
    ext s
    change (L.carrier.val.map t.op).hom
        (isoZInv.hom (Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top s)) =
      isoWInv.hom (t.base.pullbackSectionsLE M ⊤ ⊤ le_top s)
    let fOver : Over.mk t ⟶ Over.mk (𝟙 z) := Over.homMk t (Category.comp_id t)
    have hnat := (L.pullbackIso z).inv.naturality fOver.op
    have happ := congrArg (fun k => k.hom (Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top s)) hnat
    have hrestrict : M.bigPresheaf.map
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).map fOver).op
        (Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top s) =
        t.base.pullbackSectionsLE M ⊤ ⊤ le_top s := by
      rw [Scheme.Modules.bigPresheaf_map_apply]
      exact Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE M _ ⊤ le_top le_top s
    exact happ.symm.trans (congrArg isoWInv.hom hrestrict)
  have hφ := (IsBaseChange.iff_of_equiv_comm e₁ eW hcomm).mp hbc
  refine ⟨?_, regularSpecialization_dualExtension hφ e⟩
  intro P gen add x
  suffices ∀ r : Γ(w.base, ⊤), P (r • x) by simpa using this 1
  induction x using hφ.inductionOn with
  | tmul m => exact gen m
  | smul s y ih =>
    intro r
    rw [smul_smul]
    exact ih _
  | add y z iy iz =>
    intro r
    rw [smul_add]
    exact add _ _ (iy r) (iz r)

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.field_ratio
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section
public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Q : StackInGroupoids.{u}}

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "fib" K:max => Q.toSchPseudofunctor.obj (LocallyDiscrete.mk (op (pt K)))
local notation "tot" => Q.toSchPseudofunctor.CoGrothendieck
local notation "ringQ" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)

set_option backward.isDefEq.respectTransparency false in
/-- Nonvanishing of a line vector persists under any field arrow.
This applies to the character and to powers of the marked line alike. -/
theorem stackLine_field_ne_zero (P : StackFiniteLocallyFreeModule Q)
    {K F : Type u} [Field K] [Field F] (x : fib K) (z : fib F)
    (hP : ∀ t, (P.pullback ⟨pt K,x⟩).rank t = 1)
    (s : P.carrier.val.obj (op (⟨pt K,x⟩ : tot))) (hs : s ≠ 0)
    (f : (⟨pt F,z⟩ : tot) ⟶ ⟨pt K,x⟩) :
    P.carrier.val.map f.op s ≠ 0 := by
  let w : tot := ⟨pt F,z⟩
  let y : tot := ⟨pt K,x⟩
  obtain ⟨e'⟩ := nonempty_trivial_iso_of_rank_one_spec_field (P.pullback y) hP
  let e : 𝟙_ y.base.Modules ≅ (P.pullback y).obj := (InvertibleSheaf.trivialObjIsoUnit y.base).symm ≪≫ (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso e'

  let sec : ∀ (N : StackFiniteLocallyFreeModule Q) (u : Q.toSchPseudofunctor.CoGrothendieck),
      (𝟙_ u.base.Modules ⟶ (N.pullback u).obj) → N.carrier.val.obj (op u) :=
    fun N u φ =>
      (N.pullbackIso u).inv.app (op (Over.mk (𝟙 u)))
        (((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤)
          (Scheme.Modules.unitHomEquivTop (N.pullback u).obj φ))
  have hsec_inj : ∀ (N : StackFiniteLocallyFreeModule Q) (u : Q.toSchPseudofunctor.CoGrothendieck),
      Function.Injective (sec N u) := by
    intro N u φ₁ φ₂ h
    have h1 :
        (((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤)
          (Scheme.Modules.unitHomEquivTop (N.pullback u).obj φ₁)) =
        (((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤)
          (Scheme.Modules.unitHomEquivTop (N.pullback u).obj φ₂)) := by
      have hL := congrArg ((N.pullbackIso u).hom.app (op (Over.mk (𝟙 u)))) h
      have hid : ∀ s₀, ((N.pullbackIso u).hom.app (op (Over.mk (𝟙 u))))
          (((N.pullbackIso u).inv.app (op (Over.mk (𝟙 u)))) s₀) = s₀ :=
        fun s₀ => congrArg (fun α => α.app (op (Over.mk (𝟙 u))) s₀) (N.pullbackIso u).inv_hom_id
      exact ((hid _).symm.trans hL).trans (hid _)
    have h2 : Scheme.Modules.unitHomEquivTop (N.pullback u).obj φ₁ =
        Scheme.Modules.unitHomEquivTop (N.pullback u).obj φ₂ := by
      have hL := congrArg
        (((Scheme.Modules.pullbackId u.base).hom.app (N.pullback u).obj).val.app (op ⊤)) h1
      have hid : ∀ s₀,
          (((Scheme.Modules.pullbackId u.base).hom.app (N.pullback u).obj).val.app (op ⊤))
            ((((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤)) s₀) =
          s₀ :=
        fun s₀ => congrArg (fun α => α.val.app (op ⊤) s₀)
          ((Scheme.Modules.pullbackId u.base).inv_hom_id_app (N.pullback u).obj)
      exact ((hid _).symm.trans hL).trans (hid _)
    exact (Scheme.Modules.unitHomEquivTop (N.pullback u).obj).injective h2
  have hsec_zero : ∀ (N : StackFiniteLocallyFreeModule Q) (u : Q.toSchPseudofunctor.CoGrothendieck),
      sec N u 0 = 0 := by
    intro N u
    have h0 : Scheme.Modules.unitHomEquivTop (N.pullback u).obj
        (0 : 𝟙_ u.base.Modules ⟶ (N.pullback u).obj) = 0 :=
      Scheme.Modules.unitHomEquivTop_zero (M := (N.pullback u).obj)
    have h1 : (((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤))
        (Scheme.Modules.unitHomEquivTop (N.pullback u).obj
          (0 : 𝟙_ u.base.Modules ⟶ (N.pullback u).obj)) = 0 :=
      (congrArg (((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤)) h0).trans
        (((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤)).hom.map_zero
    exact (congrArg ((N.pullbackIso u).inv.app (op (Over.mk (𝟙 u)))) h1).trans
      ((N.pullbackIso u).inv.app (op (Over.mk (𝟙 u)))).hom.map_zero
  let eF : 𝟙_ w.base.Modules ≅ (P.pullback w).obj :=
    (Scheme.Modules.pullbackObjUnitIso f.base).symm ≪≫
      (Scheme.Modules.pullback f.base).mapIso e ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (P.pullback y)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree w.base).ι.mapIso (stackFiniteLocallyFree_trans P f)
  have he : P.carrier.val.map f.op (sec P y e.hom) = sec P w eF.hom :=
    stackFiniteLocallyFree_carrier_map_unitHom P f e.hom
  intro hz
  obtain ⟨c,hc⟩ := stackLine_field_smul_surjective P x hP s hs (sec P y e.hom)
  change c • s = sec P y e.hom at hc
  have hs0 : sec P w eF.hom = 0 := by
    rw [← he, ← hc, P.carrier.val.map_smul, hz, smul_zero]
  have hhom0 : eF.hom = 0 := hsec_inj P w (hs0.trans (hsec_zero P w).symm)
  have hid0 : 𝟙 (𝟙_ w.base.Modules) = 0 := by
    calc
      𝟙 (𝟙_ w.base.Modules) = eF.hom ≫ eF.inv := eF.hom_inv_id.symm
      _ = 0 ≫ eF.inv := by rw [hhom0]
      _ = 0 := Limits.zero_comp
  have h10 : (1 : Γ(w.base, ⊤)) = 0 :=
    congrArg (fun (α : 𝟙_ w.base.Modules ⟶ 𝟙_ w.base.Modules) =>
      α.val.app (op ⊤) (1 : Γ(w.base, ⊤))) hid0
  have hk10 : (1 : F) = 0 := by
    have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).hom h10
    simpa only [map_one, map_zero] using h
  exact one_ne_zero hk10

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_locus_identity_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smoothLocusIso.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
import StacksFrontier.AlgebraicGeometry.Divisors.ConormalZeroScheme
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.SymGenNatural

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- For an isomorphism `e : N ≅ 𝟙_ C` in a monoidal closed category, evaluating `N ⊗ (N ⟹ 𝟙_ C) ⟶ 𝟙_ C`
on `e.inv` agrees with the left unitor followed by the induced dual trivialization `N ⟹ 𝟙_ C ≅ 𝟙_ C`. -/
theorem monoidalClosed_ev_unitIso {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    {N : C} (e : N ≅ 𝟙_ C) :
    let eDual : (ihom N).obj (𝟙_ C) ≅ 𝟙_ C :=
      (MonoidalClosed.internalHom.mapIso e.symm.op).app (𝟙_ C) ≪≫
        (MonoidalClosed.unitNatIso.app (𝟙_ C)).symm
    e.inv ▷ (ihom N).obj (𝟙_ C) ≫ (ihom.ev N).app (𝟙_ C) =
      (λ_ ((ihom N).obj (𝟙_ C))).hom ≫ eDual.hom := by
  intro eDual
  have h1 : e.inv ▷ (ihom N).obj (𝟙_ C) ≫ (ihom.ev N).app (𝟙_ C) =
      𝟙_ C ◁ (MonoidalClosed.pre e.inv).app (𝟙_ C) ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) :=
    (MonoidalClosed.id_tensor_pre_app_comp_ev e.inv (𝟙_ C)).symm
  have h2 : (λ_ ((ihom N).obj (𝟙_ C))).hom ≫ eDual.hom =
      (λ_ ((ihom N).obj (𝟙_ C))).hom ≫ (MonoidalClosed.pre e.inv).app (𝟙_ C) ≫
        (λ_ ((ihom (𝟙_ C)).obj (𝟙_ C))).inv ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) := by
    change (λ_ ((ihom N).obj (𝟙_ C))).hom ≫
        ((MonoidalClosed.pre e.inv).app (𝟙_ C) ≫ (MonoidalClosed.unitNatIso.inv.app (𝟙_ C))) = _
    rw [MonoidalClosed.unitNatIso_inv_app]
  rw [h1, h2]
  have hnat : 𝟙_ C ◁ (MonoidalClosed.pre e.inv).app (𝟙_ C) ≫ (λ_ ((ihom (𝟙_ C)).obj (𝟙_ C))).hom =
      (λ_ ((ihom N).obj (𝟙_ C))).hom ≫ (MonoidalClosed.pre e.inv).app (𝟙_ C) :=
    (MonoidalCategory.leftUnitor_naturality ((MonoidalClosed.pre e.inv).app (𝟙_ C)))
  calc
    𝟙_ C ◁ (MonoidalClosed.pre e.inv).app (𝟙_ C) ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C)
      = 𝟙_ C ◁ (MonoidalClosed.pre e.inv).app (𝟙_ C) ≫
          ((λ_ ((ihom (𝟙_ C)).obj (𝟙_ C))).hom ≫ (λ_ ((ihom (𝟙_ C)).obj (𝟙_ C))).inv) ≫
          (ihom.ev (𝟙_ C)).app (𝟙_ C) := by
        simp only [Iso.hom_inv_id, Category.id_comp]
    _ = (𝟙_ C ◁ (MonoidalClosed.pre e.inv).app (𝟙_ C) ≫ (λ_ ((ihom (𝟙_ C)).obj (𝟙_ C))).hom) ≫
          (λ_ ((ihom (𝟙_ C)).obj (𝟙_ C))).inv ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) := by
        simp only [Category.assoc]
    _ = (λ_ ((ihom N).obj (𝟙_ C))).hom ≫ (MonoidalClosed.pre e.inv).app (𝟙_ C) ≫
          (λ_ ((ihom (𝟙_ C)).obj (𝟙_ C))).inv ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) := by
        rw [hnat, Category.assoc]

/-- Pairing `e.inv` with the inverse of the dual trivialization under internal-hom evaluation gives
the left unitor on the tensor unit. -/
theorem monoidalClosed_ev_unitIso_inv {C : Type*} [Category C] [MonoidalCategory C]
    [MonoidalClosed C] {N : C} (e : N ≅ 𝟙_ C) :
    let eDual : (ihom N).obj (𝟙_ C) ≅ 𝟙_ C :=
      (MonoidalClosed.internalHom.mapIso e.symm.op).app (𝟙_ C) ≪≫
        (MonoidalClosed.unitNatIso.app (𝟙_ C)).symm
    (e.inv ⊗ₘ eDual.inv) ≫ (ihom.ev N).app (𝟙_ C) = (λ_ (𝟙_ C)).hom := by
  intro eDual
  rw [MonoidalCategory.tensorHom_def', Category.assoc, monoidalClosed_ev_unitIso e,
    ← Category.assoc, MonoidalCategory.leftUnitor_naturality, Category.assoc, eDual.inv_hom_id,
    Category.comp_id]

/-- In a symmetric monoidal closed category, contracting `detE ⊗ (detN ⟹ 𝟙_ C) ⟶ Ω` via an
isomorphism `w : detN ⊗ Ω ≅ detE` that equals `(e₀ ⊗ e₁⁻¹) ≫ λ` reduces to `(e₁ ⊗ eDual) ≫ ρ`. -/
theorem monoidalClosed_unit_contraction_eq {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] {detN detE Ω : C}
    (e₀ : detN ≅ 𝟙_ C) (e₁ : detE ≅ Ω) (w : detN ⊗ Ω ≅ detE)
    (hw : w.hom = (e₀.hom ⊗ₘ e₁.inv) ≫ (λ_ detE).hom) :
    let dualN := (ihom detN).obj (𝟙_ C)
    let eDual : dualN ≅ 𝟙_ C :=
      (MonoidalClosed.internalHom.mapIso e₀.symm.op).app (𝟙_ C) ≪≫
        (MonoidalClosed.unitNatIso.app (𝟙_ C)).symm
    (e₁.hom ⊗ₘ eDual.hom) ≫ (ρ_ Ω).hom =
      (w.inv ⊗ₘ 𝟙 dualN) ≫ ((β_ detN Ω).hom ⊗ₘ 𝟙 dualN) ≫ (α_ Ω detN dualN).hom ≫
        (𝟙 Ω ⊗ₘ (ihom.ev detN).app (𝟙_ C)) ≫ (ρ_ Ω).hom := by
  intro dualN eDual
  have hwinv : w.inv = (λ_ detE).inv ≫ (e₀.inv ⊗ₘ e₁.hom) := by
    apply (cancel_epi w.hom).mp
    rw [w.hom_inv_id, hw, Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, e₀.hom_inv_id, e₁.inv_hom_id,
      MonoidalCategory.id_tensorHom_id]
  have hbr : w.inv ≫ (β_ detN Ω).hom = (e₁.hom ≫ (ρ_ Ω).inv) ≫ (𝟙 Ω ⊗ₘ e₀.inv) := by
    rw [hwinv, Category.assoc, BraidedCategory.braiding_naturality,
      ← Category.assoc, leftUnitor_inv_braiding,
      MonoidalCategory.tensorHom_def, ← Category.assoc,
      ← MonoidalCategory.rightUnitor_inv_naturality]
    simp only [Category.assoc, MonoidalCategory.id_tensorHom]
  have htri : ((ρ_ Ω).inv ▷ dualN) ≫ (α_ Ω (𝟙_ C) dualN).hom ≫ (Ω ◁ (λ_ dualN).hom) =
      𝟙 (Ω ⊗ dualN) := by
    rw [← Category.assoc, MonoidalCategory.triangle_assoc_comp_right_inv,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  calc
    (e₁.hom ⊗ₘ eDual.hom) ≫ (ρ_ Ω).hom
      = (e₁.hom ▷ dualN) ≫ (Ω ◁ eDual.hom) ≫ (ρ_ Ω).hom := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc]
    _ = (e₁.hom ▷ dualN) ≫ (((ρ_ Ω).inv ▷ dualN) ≫ (α_ Ω (𝟙_ C) dualN).hom ≫
          (Ω ◁ (λ_ dualN).hom)) ≫ (Ω ◁ eDual.hom) ≫ (ρ_ Ω).hom := by
        rw [htri, Category.id_comp]
    _ = ((e₁.hom ≫ (ρ_ Ω).inv) ▷ dualN) ≫ (α_ Ω (𝟙_ C) dualN).hom ≫
          (Ω ◁ ((λ_ dualN).hom ≫ eDual.hom)) ≫ (ρ_ Ω).hom := by
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
    _ = ((e₁.hom ≫ (ρ_ Ω).inv) ▷ dualN) ≫ (α_ Ω (𝟙_ C) dualN).hom ≫
          (Ω ◁ (e₀.inv ▷ dualN ≫ (ihom.ev detN).app (𝟙_ C))) ≫ (ρ_ Ω).hom := by
        rw [monoidalClosed_ev_unitIso e₀]
    _ = ((e₁.hom ≫ (ρ_ Ω).inv) ▷ dualN) ≫ ((Ω ◁ e₀.inv) ▷ dualN) ≫
          (α_ Ω detN dualN).hom ≫ (Ω ◁ (ihom.ev detN).app (𝟙_ C)) ≫ (ρ_ Ω).hom := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← MonoidalCategory.associator_naturality_middle_assoc]
    _ = (w.inv ⊗ₘ 𝟙 dualN) ≫ ((β_ detN Ω).hom ⊗ₘ 𝟙 dualN) ≫ (α_ Ω detN dualN).hom ≫
          (𝟙 Ω ⊗ₘ (ihom.ev detN).app (𝟙_ C)) ≫ (ρ_ Ω).hom := by
        have h1 : ((e₁.hom ≫ (ρ_ Ω).inv) ▷ dualN) ≫ ((Ω ◁ e₀.inv) ▷ dualN) =
            (w.inv ⊗ₘ 𝟙 dualN) ≫ ((β_ detN Ω).hom ⊗ₘ 𝟙 dualN) := by
          rw [← MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_id,
            MonoidalCategory.tensorHom_id, ← MonoidalCategory.comp_whiskerRight,
            ← MonoidalCategory.id_tensorHom, hbr]
        rw [← Category.assoc ((e₁.hom ≫ (ρ_ Ω).inv) ▷ dualN), h1, Category.assoc,
          MonoidalCategory.id_tensorHom]

/-- On the identity LCI chart of the relative smooth locus, `schemeNodalDualizingLine_smoothLocusIso`
agrees with the chart isomorphism followed by the canonical smooth-chart differential contraction
from `smooth_chart_differential_identification`. -/
theorem smoothLocusIso_eq_chartIso_comp_sigma
    {B S C : Scheme.{u}} (sS : S ⟶ B) (sC : C ⟶ B)
    (f : C ⟶ S) (hf_comm : f ≫ sS = sC) [TauCeti.AlgebraicGeometry.PrestableFamily f] :
    let V := f.smoothLocus
    let g := V.ι ≫ f
    let h := smoothLocus_identityChartData f
    let hi := h.2.choose
    let A : LCICurveChart f :=
      { W := V.toScheme
        e := V.ι
        etale := inferInstance
        P := V.toScheme
        p := g
        d := 1
        positive := le_rfl
        smooth := h.1
        i := 𝟙 V.toScheme
        regular := hi
        comm := Category.id_comp g
        conormalRank := h.2.choose_spec }
    schemeNodalDualizingLine_smoothLocusIso sS sC f hf_comm =
      schemeNodalDualizingLine_chartIso sS sC f hf_comm A ≪≫
        (smooth_chart_differential_identification f).choose A (fun x => x.2) := by
  intro V g h hi A
  have : IsClosedImmersion (𝟙 V.toScheme) := hi.1
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 V.toScheme)
  let F : V.toScheme.Modules := (schemeDifferentialPair g).1
  let E : V.toScheme.Modules := (Scheme.Modules.pullback (𝟙 V.toScheme)).obj F
  let N : V.toScheme.Modules := (Scheme.Hom.conormal (𝟙 V.toScheme)).obj
  let Ω : V.toScheme.Modules := (schemeDifferentialPair g).1
  let detN : V.toScheme.Modules := (SheafOfModules.exteriorPower V.toScheme.sheaf 0).obj N
  let detE : V.toScheme.Modules := (SheafOfModules.exteriorPower V.toScheme.sheaf 1).obj E
  let dualN : V.toScheme.Modules := (ihom detN).obj (𝟙_ V.toScheme.Modules)
  set σ := (smooth_chart_differential_identification f).choose A (fun x => x.2)
  obtain ⟨a, b, hab, w, hse, _, _, hb, hw, hσ⟩ :=
    (smooth_chart_differential_identification f).choose_spec.1 A (fun x => x.2)
  dsimp only at σ a b hab w hse hb hw hσ
  let e₀ : detN ≅ 𝟙_ V.toScheme.Modules :=
    (SheafOfModules.exteriorPowerZeroIso V.toScheme.sheaf).app N
  let e₁ : detE ≅ Ω :=
    (SheafOfModules.exteriorPowerOneIso V.toScheme.sheaf).app E ≪≫
      (Scheme.Modules.pullbackId V.toScheme).app Ω
  let eDual : dualN ≅ 𝟙_ V.toScheme.Modules :=
    (MonoidalClosed.internalHom.mapIso e₀.symm.op).app (𝟙_ V.toScheme.Modules) ≪≫
      (MonoidalClosed.unitNatIso.app (𝟙_ V.toScheme.Modules)).symm
  -- First identify `b` with `(pullbackId V.toScheme).hom.app Ω`.
  have hNzero : IsZero N := Scheme.Hom.isZero_conormal_obj (𝟙 V.toScheme)
  have : Epi b := hse.epi_g
  have : Mono (ShortComplex.mk a b hab).f := hse.mono_f
  have : Mono b := (Preadditive.mono_iff_cancel_zero b).mpr fun Z u hu => by
    obtain ⟨v, hv⟩ := hse.exact.lift' u hu
    have hv0 : v = 0 := hNzero.eq_of_tgt v 0
    rw [← hv, hv0, zero_comp]
  have : IsIso b := isIso_of_mono_of_epi b
  have hb_eq : b = (Scheme.Modules.pullbackId V.toScheme).hom.app Ω := by
    have huniq := schemeDifferentialPair_etaleComparison g g (𝟙 V.toScheme) (𝟙 S)
      (by simp only [Category.id_comp, Category.comp_id])
    have hpid : ∀ (U : V.toScheme.Opens) (s : V.toScheme.sheaf.obj.obj (op U)),
        ((adj.homEquiv F Ω ((Scheme.Modules.pullbackId V.toScheme).hom.app Ω)).app U)
            ((schemeDifferentialPair g).2.d s) =
          (schemeDifferentialPair g).2.d (A.i.c.app (op U) s) := by
      intro U s
      have h1 := Stacks.Chow.GenuineChern.homEquiv_pullbackId_comp_apply (X := V.toScheme)
        (E₁ := Ω) (E₂ := Ω) (g := 𝟙 Ω) U ((schemeDifferentialPair g).2.d s)
      have h1' : (Scheme.Modules.pullbackId V.toScheme).hom.app Ω ≫ 𝟙 Ω =
          (Scheme.Modules.pullbackId V.toScheme).hom.app Ω := Category.comp_id _
      rw [h1'] at h1
      exact h1
    have hiso : asIso b = (Scheme.Modules.pullbackId V.toScheme).app Ω :=
      huniq.unique hb hpid
    exact congrArg Iso.hom hiso
  -- Next identify `w.hom` using `exteriorPowerMul_one_mul` and naturality of `exteriorPowerZeroIso`.
  have hw_eq : w.hom = (e₀.hom ⊗ₘ e₁.inv) ≫ (λ_ detE).hom := by
    let e0E : (SheafOfModules.exteriorPower V.toScheme.sheaf 0).obj E ≅ 𝟙_ V.toScheme.Modules :=
      (SheafOfModules.exteriorPowerZeroIso V.toScheme.sheaf).app E
    let e1E : detE ≅ E := (SheafOfModules.exteriorPowerOneIso V.toScheme.sheaf).app E
    let a0 : detN ⟶ (SheafOfModules.exteriorPower V.toScheme.sheaf 0).obj E :=
      (SheafOfModules.exteriorPower V.toScheme.sheaf 0).map a
    have h0nat : a0 ≫ e0E.hom = e₀.hom := by
      have hn := (SheafOfModules.exteriorPowerZeroIso V.toScheme.sheaf).hom.naturality a
      exact hn.trans (Category.comp_id _)
    have h0a : a0 = e₀.hom ≫ e0E.inv := by
      calc
        a0 = a0 ≫ 𝟙 _ := (Category.comp_id a0).symm
        _ = a0 ≫ (e0E.hom ≫ e0E.inv) := congrArg (a0 ≫ ·) e0E.hom_inv_id.symm
        _ = (a0 ≫ e0E.hom) ≫ e0E.inv := (Category.assoc a0 e0E.hom e0E.inv).symm
        _ = e₀.hom ≫ e0E.inv := congrArg (· ≫ e0E.inv) h0nat
    let mul01 : (SheafOfModules.exteriorPower V.toScheme.sheaf 0).obj E ⊗ detE ⟶ detE :=
      SheafOfModules.exteriorPowerMul E 0 1
    have hmul : (e0E.inv ▷ detE) ≫ mul01 = (λ_ detE).hom := by
      have hm := SheafOfModules.exteriorPowerMul_one_mul (R := V.toScheme.sheaf) E 1
      exact hm.trans (Category.comp_id _)
    have hw' : (𝟙 detN ⊗ₘ b) ≫ w.hom = (a0 ⊗ₘ e1E.inv) ≫ mul01 := by
      rw [eqToHom_refl, Category.comp_id] at hw
      exact hw
    have hw'' : (𝟙 detN ⊗ₘ b) ≫ w.hom = (e₀.hom ⊗ₘ e1E.inv) ≫ (λ_ detE).hom := by
      have hsplit : (e₀.hom ≫ e0E.inv) ⊗ₘ e1E.inv =
          (e₀.hom ⊗ₘ e1E.inv) ≫ (e0E.inv ▷ detE) := by
        symm
        calc
          (e₀.hom ⊗ₘ e1E.inv) ≫ (e0E.inv ▷ detE)
            = (e₀.hom ⊗ₘ e1E.inv) ≫ (e0E.inv ⊗ₘ 𝟙 detE) :=
              congrArg ((e₀.hom ⊗ₘ e1E.inv) ≫ ·) (MonoidalCategory.tensorHom_id e0E.inv detE).symm
          _ = (e₀.hom ≫ e0E.inv) ⊗ₘ (e1E.inv ≫ 𝟙 detE) :=
              MonoidalCategory.tensorHom_comp_tensorHom e₀.hom e1E.inv e0E.inv (𝟙 detE)
          _ = (e₀.hom ≫ e0E.inv) ⊗ₘ e1E.inv :=
              congrArg ((e₀.hom ≫ e0E.inv) ⊗ₘ ·) (Category.comp_id e1E.inv)
      calc
        (𝟙 detN ⊗ₘ b) ≫ w.hom = (a0 ⊗ₘ e1E.inv) ≫ mul01 := hw'
        _ = ((e₀.hom ≫ e0E.inv) ⊗ₘ e1E.inv) ≫ mul01 :=
            congrArg (fun f => (f ⊗ₘ e1E.inv) ≫ mul01) h0a
        _ = ((e₀.hom ⊗ₘ e1E.inv) ≫ (e0E.inv ▷ detE)) ≫ mul01 :=
            congrArg (· ≫ mul01) hsplit
        _ = (e₀.hom ⊗ₘ e1E.inv) ≫ ((e0E.inv ▷ detE) ≫ mul01) := Category.assoc _ _ _
        _ = (e₀.hom ⊗ₘ e1E.inv) ≫ (λ_ detE).hom := congrArg ((e₀.hom ⊗ₘ e1E.inv) ≫ ·) hmul
    have hbInv : e₁.inv = (Scheme.Modules.pullbackId V.toScheme).inv.app Ω ≫ e1E.inv := rfl
    have hcomp1 : (𝟙 detN ⊗ₘ (Scheme.Modules.pullbackId V.toScheme).inv.app Ω) ≫
        (𝟙 detN ⊗ₘ b) = 𝟙 (detN ⊗ Ω) := by
      have h : ∀ {X₁ X₂ : V.toScheme.Modules} (e : X₁ ≅ X₂),
          (𝟙 detN ⊗ₘ e.inv) ≫ (𝟙 detN ⊗ₘ e.hom) = 𝟙 (detN ⊗ X₂) := by
        intro _ _ e
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, e.inv_hom_id,
          MonoidalCategory.id_tensorHom_id]
      rw [hb_eq]
      exact h ((Scheme.Modules.pullbackId V.toScheme).app Ω)
    have hcomp2 : (𝟙 detN ⊗ₘ (Scheme.Modules.pullbackId V.toScheme).inv.app Ω) ≫
        (e₀.hom ⊗ₘ e1E.inv) = (e₀.hom ⊗ₘ e₁.inv) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hbInv]
    calc
      w.hom = 𝟙 (detN ⊗ Ω) ≫ w.hom := (Category.id_comp w.hom).symm
      _ = ((𝟙 detN ⊗ₘ (Scheme.Modules.pullbackId V.toScheme).inv.app Ω) ≫
          (𝟙 detN ⊗ₘ b)) ≫ w.hom := by rw [hcomp1]
      _ = (𝟙 detN ⊗ₘ (Scheme.Modules.pullbackId V.toScheme).inv.app Ω) ≫
          ((𝟙 detN ⊗ₘ b) ≫ w.hom) := Category.assoc _ _ _
      _ = (𝟙 detN ⊗ₘ (Scheme.Modules.pullbackId V.toScheme).inv.app Ω) ≫
          ((e₀.hom ⊗ₘ e1E.inv) ≫ (λ_ detE).hom) := by rw [hw'']
      _ = ((𝟙 detN ⊗ₘ (Scheme.Modules.pullbackId V.toScheme).inv.app Ω) ≫
          (e₀.hom ⊗ₘ e1E.inv)) ≫ (λ_ detE).hom := (Category.assoc _ _ _).symm
      _ = (e₀.hom ⊗ₘ e₁.inv) ≫ (λ_ detE).hom := by rw [hcomp2]
  -- Now compare `σ.hom` with the formula in `schemeNodalDualizingLine_smoothLocusIso_eq`.
  have hmc := @monoidalClosed_unit_contraction_eq V.toScheme.Modules _
    (Scheme.Modules.instMonoidalCategory V.toScheme)
    (Scheme.Modules.instSymmetricCategory V.toScheme)
    (Scheme.Modules.instMonoidalClosed V.toScheme)
    detN detE Ω e₀ e₁ w hw_eq
  have hσ' : σ.hom =
      (eqToIso (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
        A.conormalRank)).hom ≫
      ((MonoidalCategory.tensorIso e₁ eDual).hom ≫ (MonoidalCategory.rightUnitor Ω).hom) :=
    hσ.trans (congrArg (fun φ : detE ⊗ dualN ⟶ Ω =>
      (eqToIso (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
        A.conormalRank)).hom ≫ φ) hmc.symm)
  rw [schemeNodalDualizingLine_smoothLocusIso_eq sS sC f hf_comm]
  apply Iso.ext
  have hcomp : ∀ {X₁ X₂ X₃ X₄ X₅ : V.toScheme.Modules}
      (f1 : X₁ ≅ X₂) (f2 : X₂ ≅ X₃) (f3 : X₃ ≅ X₄) (f4 : X₄ ≅ X₅) (g0 : X₂ ≅ X₅),
      f2.hom ≫ f3.hom ≫ f4.hom = g0.hom →
      (f1 ≪≫ f2 ≪≫ f3 ≪≫ f4).hom = (f1 ≪≫ g0).hom := by
    intro _ _ _ _ _ f1 f2 f3 f4 g0 h0
    simp only [Iso.trans_hom, h0]
  refine hcomp (schemeNodalDualizingLine_chartIso sS sC f hf_comm A)
    (eqToIso (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular A.conormalRank))
    (MonoidalCategory.tensorIso e₁ eDual) (MonoidalCategory.rightUnitor Ω) σ ?_
  exact hσ'.symm

end HodgeAtoms

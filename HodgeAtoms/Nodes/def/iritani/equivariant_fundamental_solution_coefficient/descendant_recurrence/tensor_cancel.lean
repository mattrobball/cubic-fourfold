module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections.api
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Vectors that transform by reciprocal scalars on field overlaps give a
nonzero vector of the tensor product with equal pullbacks on all field overlaps. -/
theorem stackFiniteLocallyFree_tensor_field_cancel
    (Q : StackInGroupoids.{0}) (P L : StackFiniteLocallyFreeModule Q)
    (hP : ∀ (y : Q.toSchPseudofunctor.CoGrothendieck) (t : y.base), (P.pullback y).rank t = 1)
    (hL : ∀ (y : Q.toSchPseudofunctor.CoGrothendieck) (t : y.base), (L.pullback y).rank t = 1)
    (K : Type) [Field K] (x : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩) :
    let y : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of K), x⟩
    let R := TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)
    ∀ (b : P.carrier.val.obj (op y)) (v : L.carrier.val.obj (op y)), b ≠ 0 → v ≠ 0 →
      (∀ (F : Type) [Field F] (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
        let w : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
        ∀ f g : w ⟶ y, ∃ t : (R.obj.obj (op w))ˣ,
          P.carrier.val.map g.op b = t.val • P.carrier.val.map f.op b ∧
          L.carrier.val.map g.op v = (t⁻¹).val • L.carrier.val.map f.op v) →
      let M := stackFiniteLocallyFree_tensor P L
      ∃ s : M.carrier.val.obj (op y), s ≠ 0 ∧
        ∀ (F : Type) [Field F] (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          let w : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
          ∀ f g : w ⟶ y, M.carrier.val.map f.op s = M.carrier.val.map g.op s := by
  intro y R b v hb hv hcancel M
  let toGamma : ∀ (u : Q.toSchPseudofunctor.CoGrothendieck), R.obj.obj (op u) → Γ(u.base, ⊤) :=
    fun _ r => r
  let fromGamma : ∀ (u : Q.toSchPseudofunctor.CoGrothendieck), Γ(u.base, ⊤) → R.obj.obj (op u) :=
    fun _ r => r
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
  have hsmul_unit_top : ∀ {X : Scheme.{0}} (r : Γ(X, ⊤)),
      ((Scheme.Modules.globalSectionsSmul (𝟙_ X.Modules) r).val.app (op ⊤)) (1 : Γ(X, ⊤)) = r := by
    intro X r
    have h := ConcreteCategory.congr_hom
      (Scheme.Modules.globalSectionsSmul_app (𝟙_ X.Modules) r ⊤) (1 : Γ(X, ⊤))
    refine h.trans ?_
    have hle : (⊤ : X.Opens).leTop = 𝟙 (⊤ : X.Opens) := rfl
    have hmap : X.presheaf.map (⊤ : X.Opens).leTop.op r = r := by
      rw [hle, op_id, X.presheaf.map_id]
      rfl
    rw [hmap]
    exact mul_one r
  have hsec_smul : ∀ (N : StackFiniteLocallyFreeModule Q) (u : Q.toSchPseudofunctor.CoGrothendieck)
      (r : R.obj.obj (op u)) (φ : 𝟙_ u.base.Modules ⟶ (N.pullback u).obj),
      r • sec N u φ =
        sec N u (Scheme.Modules.globalSectionsSmul (𝟙_ u.base.Modules) (toGamma u r) ≫ φ) := by
    intro N u r φ
    let r' : Γ(u.base, ⊤) := toGamma u r
    have hunit : Scheme.Modules.unitHomEquivTop (N.pullback u).obj
          (Scheme.Modules.globalSectionsSmul (𝟙_ u.base.Modules) r' ≫ φ) =
        r' • Scheme.Modules.unitHomEquivTop (N.pullback u).obj φ := by
      have ha1 := Scheme.Modules.unitHomEquivTop_apply (N.pullback u).obj
        (Scheme.Modules.globalSectionsSmul (𝟙_ u.base.Modules) r' ≫ φ)
      have ha2 := Scheme.Modules.unitHomEquivTop_apply (N.pullback u).obj φ
      have hstep : (φ.val.app (op ⊤))
          ((Scheme.Modules.globalSectionsSmul (𝟙_ u.base.Modules) r').val.app (op ⊤)
            (1 : Γ(u.base, ⊤))) = r' • (φ.val.app (op ⊤)) (1 : Γ(u.base, ⊤)) := by
        rw [hsmul_unit_top r']
        let oneTop : (𝟙_ u.base.Modules).val.obj (op ⊤) := (1 : Γ(u.base, ⊤))
        have hm := (φ.val.app (op ⊤)).hom.map_smul r' oneTop
        have hmul1 : r' • oneTop = (r' : Γ(u.base, ⊤)) := mul_one r'
        exact (congrArg (φ.val.app (op ⊤)) hmul1.symm).trans hm
      exact ha1.trans (hstep.trans (congrArg (r' • ·) ha2.symm))
    have h1 := (((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤)).hom.map_smul
      r' (Scheme.Modules.unitHomEquivTop (N.pullback u).obj φ)
    have h2 := ((N.pullbackIso u).inv.app (op (Over.mk (𝟙 u)))).hom.map_smul r'
      (((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤)
        (Scheme.Modules.unitHomEquivTop (N.pullback u).obj φ))
    exact h2.symm.trans (congrArg ((N.pullbackIso u).inv.app (op (Over.mk (𝟙 u))))
      (h1.symm.trans (congrArg
        (((Scheme.Modules.pullbackId u.base).inv.app (N.pullback u).obj).val.app (op ⊤))
        hunit.symm)))
  have hexists_iso : ∀ (N : StackFiniteLocallyFreeModule Q)
      (hN : ∀ t : y.base, (N.pullback y).rank t = 1)
      (a : N.carrier.val.obj (op y)), a ≠ 0 →
      ∃ e : 𝟙_ y.base.Modules ≅ (N.pullback y).obj, sec N y e.hom = a := by
    intro N hN a ha
    obtain ⟨eN⟩ := nonempty_trivial_iso_of_rank_one_spec_field (N.pullback y) hN
    let e0 : 𝟙_ y.base.Modules ≅ (N.pullback y).obj :=
      (InvertibleSheaf.trivialObjIsoUnit (Spec (CommRingCat.of K))).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of K))).ι.mapIso eN
    let r : Γ(y.base, ⊤) :=
      e0.inv.val.app (op ⊤)
        (((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤)
          ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a))
    let rR : R.obj.obj (op y) := fromGamma y r
    have hra : rR • sec N y e0.hom = a := by
      refine (hsec_smul N y rR e0.hom).trans ?_
      have htop : Scheme.Modules.unitHomEquivTop (N.pullback y).obj
          (Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ e0.hom) =
          e0.hom.val.app (op ⊤) r := by
        have ha1 := Scheme.Modules.unitHomEquivTop_apply (N.pullback y).obj
          (Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ e0.hom)
        exact ha1.trans (congrArg (e0.hom.val.app (op ⊤)) (hsmul_unit_top r))
      have h_e0 : e0.hom.val.app (op ⊤) r =
          ((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤)
            ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a) :=
        congrArg (fun α => α.val.app (op ⊤)
          (((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤)
            ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a))) e0.inv_hom_id
      have h_pb :
          (((Scheme.Modules.pullbackId y.base).inv.app (N.pullback y).obj).val.app (op ⊤))
            ((((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤))
              ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a)) =
          (N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a :=
        congrArg (fun α => α.val.app (op ⊤)
          ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) a))
          ((Scheme.Modules.pullbackId y.base).hom_inv_id_app (N.pullback y).obj)
      have h_iso :
          ((N.pullbackIso y).inv.app (op (Over.mk (𝟙 y))))
            (((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))) a) = a :=
        congrArg (fun α => α.app (op (Over.mk (𝟙 y))) a) (N.pullbackIso y).hom_inv_id
      exact (congrArg ((N.pullbackIso y).inv.app (op (Over.mk (𝟙 y))))
        ((congrArg (((Scheme.Modules.pullbackId y.base).inv.app (N.pullback y).obj).val.app (op ⊤))
          (htop.trans h_e0)).trans h_pb)).trans h_iso
    have hr0 : r ≠ 0 := by
      intro h0
      apply ha
      have hrR0 : rR = 0 := h0
      rw [← hra, hrR0, zero_smul]
    let γ := Scheme.ΓSpecIso (CommRingCat.of K)
    let k : K := γ.hom r
    have hk0 : k ≠ 0 := by
      intro h0
      apply hr0
      have h1 : γ.inv (γ.hom r) = r := ConcreteCategory.congr_hom γ.hom_inv_id r
      rw [← h1]
      change γ.inv k = 0
      rw [h0, map_zero]
    let rinv : Γ(y.base, ⊤) := γ.inv k⁻¹
    have hmul : r * rinv = 1 := by
      have h1 : γ.inv (γ.hom r) = r := ConcreteCategory.congr_hom γ.hom_inv_id r
      rw [← h1]
      change γ.inv k * γ.inv k⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hk0, map_one]
    let ru : Γ(y.base, ⊤)ˣ := ⟨r, rinv, hmul, by rw [mul_comm]; exact hmul⟩
    have : IsIso (Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) ru.val) :=
      Scheme.Modules.isIso_globalSectionsSmul_units (𝟙_ y.base.Modules) ru
    refine ⟨asIso (Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) ru.val) ≪≫ e0, ?_⟩
    exact (hsec_smul N y rR e0.hom).symm.trans hra
  obtain ⟨sb, hsb⟩ := hexists_iso P (hP y) b hb
  obtain ⟨sv, hsv⟩ := hexists_iso L (hL y) v hv
  let sIso : 𝟙_ y.base.Modules ≅ (M.pullback y).obj :=
    (λ_ (𝟙_ y.base.Modules)).symm ≪≫ (sb ⊗ᵢ sv)
  let s : M.carrier.val.obj (op y) := sec M y sIso.hom
  refine ⟨s, ?_, ?_⟩
  · intro hs0
    have hhom0 : sIso.hom = 0 := hsec_inj M y (hs0.trans (hsec_zero M y).symm)
    have hid0 : 𝟙 (𝟙_ y.base.Modules) = 0 := by
      calc
        𝟙 (𝟙_ y.base.Modules) = sIso.hom ≫ sIso.inv := sIso.hom_inv_id.symm
        _ = 0 ≫ sIso.inv := by rw [hhom0]
        _ = 0 := Limits.zero_comp
    have h10 : (1 : Γ(y.base, ⊤)) = 0 :=
      congrArg (fun (α : 𝟙_ y.base.Modules ⟶ 𝟙_ y.base.Modules) =>
        α.val.app (op ⊤) (1 : Γ(y.base, ⊤))) hid0
    have hk10 : (1 : K) = 0 := by
      have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom h10
      simpa only [map_one, map_zero] using h
    exact one_ne_zero hk10
  · have unit_inv_comp_tensorHom : ∀ {C : Type 1} [Category.{0} C] [MonoidalCategory C]
        (a₁ a₂ : 𝟙_ C ⟶ 𝟙_ C),
        (λ_ (𝟙_ C)).inv ≫ (a₁ ⊗ₘ a₂) = a₁ ≫ a₂ ≫ (λ_ (𝟙_ C)).inv := by
      intro C _ _ a₁ a₂
      have heq : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv :=
        congrArg Iso.inv (Iso.ext MonoidalCategory.unitors_equal)
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc, heq,
        ← MonoidalCategory.rightUnitor_inv_naturality, ← heq, Category.assoc,
        ← MonoidalCategory.leftUnitor_inv_naturality]
    have oplax_unit_inv : ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D]
        [MonoidalCategory C] [MonoidalCategory D]
        (F : C ⥤ D) [F.OplaxMonoidal] (u : F.obj (𝟙_ C) ≅ 𝟙_ D),
        Functor.OplaxMonoidal.η F = u.hom →
        u.inv ≫ F.map (λ_ (𝟙_ C)).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) (𝟙_ C) =
          (λ_ (𝟙_ D)).inv ≫ (u.inv ⊗ₘ u.inv) := by
      intro C D _ _ _ _ F _ u hu
      have hlu := Functor.OplaxMonoidal.left_unitality F (𝟙_ C)
      rw [hu] at hlu
      have h1 : F.map (λ_ (𝟙_ C)).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) (𝟙_ C) =
          (λ_ (F.obj (𝟙_ C))).inv ≫ (u.inv ▷ F.obj (𝟙_ C)) := by
        rw [hlu, Category.assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight,
          u.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.comp_id]
      rw [h1, ← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality,
        Category.assoc, ← MonoidalCategory.tensorHom_def']
    have hpb_tensor : ∀ {w : Q.toSchPseudofunctor.CoGrothendieck} (f : w ⟶ y),
        (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
            (Scheme.Modules.pullback f.base).map sIso.hom ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
            (stackFiniteLocallyFree_trans M f).hom.hom =
          (λ_ (𝟙_ w.base.Modules)).inv ≫
            (((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
                (Scheme.Modules.pullback f.base).map sb.hom ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (P.pullback y)).symm ≫
                (stackFiniteLocallyFree_trans P f).hom.hom) ⊗ₘ
              ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
                (Scheme.Modules.pullback f.base).map sv.hom ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)).symm ≫
                (stackFiniteLocallyFree_trans L f).hom.hom)) := by
      intro w f
      have htrans :
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
              (stackFiniteLocallyFree_trans M f).hom.hom =
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f.base)
                (P.pullback y).obj (L.pullback y).obj ≫
              ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (P.pullback y)).symm ≫
                  (stackFiniteLocallyFree_trans P f).hom.hom) ⊗ₘ
                (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)).symm ≫
                  (stackFiniteLocallyFree_trans L f).hom.hom)) := by
        rw [stackFiniteLocallyFree_trans_tensor P L f,
          stackProjectiveBundlePullbackTensorIso_eq_μIso f.base (P.pullback y) (L.pullback y)]
        change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (P.pullback y ⊗ L.pullback y)).symm ≫
            ((Functor.OplaxMonoidal.δ (FiniteLocallyFreeSheaf.pullback f.base)
                (P.pullback y) (L.pullback y)).hom ≫
              ((stackFiniteLocallyFree_trans P f).hom.hom ⊗ₘ
                (stackFiniteLocallyFree_trans L f).hom.hom)) = _
        rw [finiteLocallyFree_pullback_delta_hom f.base (P.pullback y) (L.pullback y),
          ← Category.assoc, ← Category.assoc, ← Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.id_comp, Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom]
      rw [htrans]
      change (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
          (Scheme.Modules.pullback f.base).map ((λ_ (𝟙_ y.base.Modules)).inv ≫ (sb.hom ⊗ₘ sv.hom)) ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f.base)
            (P.pullback y).obj (L.pullback y).obj ≫
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (P.pullback y)).symm ≫
              (stackFiniteLocallyFree_trans P f).hom.hom) ⊗ₘ
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)).symm ≫
              (stackFiniteLocallyFree_trans L f).hom.hom)) = _
      rw [(Scheme.Modules.pullback f.base).map_comp, Category.assoc,
        ← Category.assoc ((Scheme.Modules.pullback f.base).map (sb.hom ⊗ₘ sv.hom)),
        ← Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback f.base) sb.hom sv.hom,
        Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        ← Category.assoc ((Scheme.Modules.pullback f.base).map (λ_ (𝟙_ y.base.Modules)).inv)
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f.base)
            (𝟙_ y.base.Modules) (𝟙_ y.base.Modules)),
        ← Category.assoc ((Scheme.Modules.pullbackObjUnitIso f.base).inv),
        oplax_unit_inv (Scheme.Modules.pullback f.base) (Scheme.Modules.pullbackObjUnitIso f.base)
          (Scheme.Modules.pullback_η f.base),
        Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    intro F _ z w f g
    obtain ⟨t, htP, htL⟩ := hcancel F z f g
    let pf : 𝟙_ w.base.Modules ⟶ (P.pullback w).obj :=
      (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
        (Scheme.Modules.pullback f.base).map sb.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (P.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans P f).hom.hom
    let pg : 𝟙_ w.base.Modules ⟶ (P.pullback w).obj :=
      (Scheme.Modules.pullbackObjUnitIso g.base).inv ≫
        (Scheme.Modules.pullback g.base).map sb.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (P.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans P g).hom.hom
    let lf : 𝟙_ w.base.Modules ⟶ (L.pullback w).obj :=
      (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
        (Scheme.Modules.pullback f.base).map sv.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans L f).hom.hom
    let lg : 𝟙_ w.base.Modules ⟶ (L.pullback w).obj :=
      (Scheme.Modules.pullbackObjUnitIso g.base).inv ≫
        (Scheme.Modules.pullback g.base).map sv.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (L.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans L g).hom.hom
    have hpg : pg = Scheme.Modules.globalSectionsSmul (𝟙_ w.base.Modules) (toGamma w t.val) ≫ pf := by
      apply hsec_inj P w
      have h1 : P.carrier.val.map g.op b = sec P w pg := by
        rw [← hsb]
        exact stackFiniteLocallyFree_carrier_map_unitHom P g sb.hom
      have h2 : P.carrier.val.map f.op b = sec P w pf := by
        rw [← hsb]
        exact stackFiniteLocallyFree_carrier_map_unitHom P f sb.hom
      exact h1.symm.trans (htP.trans ((congrArg (t.val • ·) h2).trans (hsec_smul P w t.val pf)))
    have hlg : lg = Scheme.Modules.globalSectionsSmul (𝟙_ w.base.Modules) (toGamma w (t⁻¹).val) ≫ lf := by
      apply hsec_inj L w
      have h1 : L.carrier.val.map g.op v = sec L w lg := by
        rw [← hsv]
        exact stackFiniteLocallyFree_carrier_map_unitHom L g sv.hom
      have h2 : L.carrier.val.map f.op v = sec L w lf := by
        rw [← hsv]
        exact stackFiniteLocallyFree_carrier_map_unitHom L f sv.hom
      exact h1.symm.trans (htL.trans ((congrArg ((t⁻¹).val • ·) h2).trans (hsec_smul L w (t⁻¹).val lf)))
    have hfg : (λ_ (𝟙_ w.base.Modules)).inv ≫ (pf ⊗ₘ lf) =
        (λ_ (𝟙_ w.base.Modules)).inv ≫ (pg ⊗ₘ lg) := by
      symm
      rw [hpg, hlg, ← MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc,
        unit_inv_comp_tensorHom,
        ← Category.assoc (Scheme.Modules.globalSectionsSmul (𝟙_ w.base.Modules) (toGamma w t.val)),
        ← Scheme.Modules.globalSectionsSmul_mul]
      have hinv : toGamma w (t⁻¹).val * toGamma w t.val = 1 := Units.inv_mul t
      rw [hinv, Scheme.Modules.globalSectionsSmul_one, Category.id_comp]
    have hmf : M.carrier.val.map f.op s =
        sec M w ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
          (Scheme.Modules.pullback f.base).map sIso.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
          (stackFiniteLocallyFree_trans M f).hom.hom) :=
      stackFiniteLocallyFree_carrier_map_unitHom M f sIso.hom
    have hmg : M.carrier.val.map g.op s =
        sec M w ((Scheme.Modules.pullbackObjUnitIso g.base).inv ≫
          (Scheme.Modules.pullback g.base).map sIso.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback y)).symm ≫
          (stackFiniteLocallyFree_trans M g).hom.hom) :=
      stackFiniteLocallyFree_carrier_map_unitHom M g sIso.hom
    exact hmf.trans
      ((congrArg (sec M w) ((hpb_tensor f).trans (hfg.trans (hpb_tensor g).symm))).trans hmg.symm)

end HodgeAtoms.Stack

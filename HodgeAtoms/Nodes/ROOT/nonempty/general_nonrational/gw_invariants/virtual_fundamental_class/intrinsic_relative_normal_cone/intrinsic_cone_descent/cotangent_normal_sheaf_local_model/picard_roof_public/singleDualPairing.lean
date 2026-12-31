module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation

import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.twoTermPullback
public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w
open CategoryTheory.Limits HomologicalComplex

section
variable {A : Type*} [Category* A] [Abelian A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalClosed A] [BraidedCategory A]

omit [MonoidalPreadditive A] [BraidedCategory A] in
private theorem singlePairingComponent {P P' D T : A} (e : P ≅ P')
    (a : D ≅ (ihom P').obj T) (m : ℕ) (Z : A) :
    Function.Bijective (fun f : Z ⟶ D => (P ◁ f) ≫
      (((-1 : ℤ) ^ m) • ((e.hom ⊗ₘ a.hom) ≫ (ihom.ev P').app T))) := by
  have h := ((asIso (e.hom ▷ Z)).symm.homCongr (Iso.refl T)).bijective.comp
    (((ihom.adjunction P').homEquiv Z T).symm.bijective.comp
      ((Iso.refl Z).homCongr a).bijective)
  have hb : Function.Bijective (fun f : Z ⟶ D =>
      (P ◁ f) ≫ (e.hom ⊗ₘ a.hom) ≫ (ihom.ev P').app T) := by
    have hh : Function.Bijective (fun f : Z ⟶ D =>
        (e.hom ▷ Z) ≫ uncurry (f ≫ a.hom)) := by
      simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
        Category.id_comp, Category.comp_id] using! h
    simpa only [uncurry_eq, tensorHom_def, whiskerLeft_comp, Category.assoc,
      whisker_exchange_assoc] using! hh
  rcases neg_one_pow_eq_or (R := ℤ) m with hm|hm
  · simpa only [hm, one_smul] using hb
  · simpa only [hm, neg_smul, one_smul, Preadditive.comp_neg, Function.comp_def]
      using! (Equiv.neg _).bijective.comp hb

variable (n : ℤ) {K P Y : CochainComplex A ℤ}
  [K.IsStrictlyLE n] [P.IsStrictlyLE n] [P.IsStrictlyGE n] [Y.IsStrictlyLE (-n)]

private theorem tensorTopDescent (p : K ⟶ P) [QuasiIso p] (Z : A) :
    Epi (p.f n ▷ Z) ∧ ∀ (T : A) (g : K.X n ⊗ Z ⟶ T),
      (K.d (n-1) n ▷ Z) ≫ g = 0 → ∃ l : P.X n ⊗ Z ⟶ T, (p.f n ▷ Z) ≫ l = g := by
  have hi (i : ℤ) (h : n < i) : IsIso (p.f i) :=
    (K.isZero_of_isStrictlyLE n i h).isIso (P.isZero_of_isStrictlyLE n i h) _
  have := isIso_opcyclesMap_of_quasiIsoAbove p n (hi _ (by omega)) (hi _ (by omega))
  have := P.isIso_pOpcycles (n-1) n (by simp)
    ((P.isZero_of_isStrictlyGE n _ (by omega)).eq_of_src _ _)
  let e := asIso (opcyclesMap p n) ≪≫ (asIso (P.pOpcycles n)).symm
  have he : p.f n = K.pOpcycles n ≫ e.hom := by
    simp [e, ← Category.assoc, p_opcyclesMap]
  let F := tensorRight Z
  have hc := isColimitCoforkMapOfIsColimit' F (K.d_pOpcycles (n-1) n)
    (K.opcyclesIsCokernel (n-1) n (by simp))
  rw [he, comp_whiskerRight]
  constructor
  · infer_instance
  · intro T g hg
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hc g hg
    refine ⟨(e.inv ▷ Z) ≫ l, ?_⟩
    rw [Category.assoc, ← Category.assoc (e.hom ▷ Z), ← comp_whiskerRight,
      e.hom_inv_id, id_whiskerRight, Category.id_comp]
    exact hl

variable [K.HasTensor Y]

omit [MonoidalClosed A] [BraidedCategory A] in
private theorem tensorTopBoundaries {T : A} (g : (HomologicalComplex.tensorObj K Y).X 0 ⟶ T)
    (hg : (HomologicalComplex.tensorObj K Y).d (-1) 0 ≫ g = 0) :
    let t := ιTensorObj K Y n (-n) 0 (by omega) ≫ g
    (K.d (n-1) n ▷ Y.X (-n)) ≫ t = 0 ∧ (K.X n ◁ Y.d (-n-1) (-n)) ≫ t = 0 := by
  have hx : K.d n (n+1) = 0 := (K.isZero_of_isStrictlyLE n _ (by omega)).eq_of_tgt _ _
  have hy : Y.d (-n) (-n+1) = 0 := (Y.isZero_of_isStrictlyLE (-n) _ (by omega)).eq_of_tgt _ _
  constructor
  · have h := ιTensorObj_d_of_rel_assoc K Y (p := n-1) (q := -n) (j := -1)
      (p' := n) (q' := -n+1) (j' := 0) (by omega)
      (ComplexShape.up_mk _ _ (by omega)) (ComplexShape.up_mk _ _ rfl) (by omega) g
    simpa [hg, hy] using h.symm
  · have h := ιTensorObj_d_of_rel_assoc K Y (p := n) (q := -n-1) (j := -1)
      (p' := n+1) (q' := -n) (j' := 0) (by omega)
      (ComplexShape.up_mk _ _ rfl) (ComplexShape.up_mk _ _ (by omega)) (by omega) g
    apply (smul_eq_zero_iff_eq n.negOnePow).mp; simpa [hg, hx, Linear.units_smul_comp] using h.symm

omit [MonoidalClosed A] [BraidedCategory A] in
private theorem tensorTopExt {T : A} {g h : (HomologicalComplex.tensorObj K Y).X 0 ⟶ T}
    (he : ιTensorObj K Y n (-n) 0 (by omega) ≫ g = ιTensorObj K Y n (-n) 0 (by omega) ≫ h) :
    g = h := by
  apply mapBifunctor.hom_ext
  intro i j hij
  change i + j = 0 at hij
  rcases lt_trichotomy i n with hi|rfl|hi
  · exact ((tensorLeft _).map_isZero (Y.isZero_of_isStrictlyLE (-n) j (by omega))).eq_of_src _ _
  · obtain rfl : j = -i := by omega
    exact he
  · exact ((tensorRight _).map_isZero (K.isZero_of_isStrictlyLE n i hi)).eq_of_src _ _

private theorem singleDualPairingAux {D : CochainComplex A ℤ} [P.HasTensor D]
    (hd : ∀ i : ℤ, i ≠ -n → IsZero (D.X i))
    (p : K ⟶ P) [QuasiIso p]
    (ev : HomologicalComplex.tensorObj P D ⟶ HomologicalComplex.tensorUnit A (ComplexShape.up ℤ))
    (hb : ∀ Z : A, Function.Bijective (fun f : Z ⟶ D.X (-n) =>
      (P.X n ◁ f) ≫ ιTensorObj P D n (-n) 0 (by omega) ≫ ev.f 0 ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)).hom)) :
    Function.Bijective (fun f : Y ⟶ D => HomologicalComplex.tensorHom p f ≫ ev) := by
  let u := singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
  let v := ιTensorObj P D n (-n) 0 (by omega) ≫ ev.f 0 ≫ u.hom
  let i := ιTensorObj K Y n (-n) 0 (by omega)
  have hc (f : Y ⟶ D) :
      i ≫ (HomologicalComplex.tensorHom p f ≫ ev).f 0 ≫ u.hom =
        (p.f n ▷ Y.X (-n)) ≫ (P.X n ◁ f.f (-n)) ≫ v := by
    dsimp only [i, v, HomologicalComplex.tensorHom, ιTensorObj, comp_f]
    rw [Category.assoc, ι_mapBifunctorMap_assoc]
    rfl
  have hp (Z : A) := (tensorTopDescent n p Z).1
  constructor
  · intro f g h
    have e := hc f
    change HomologicalComplex.tensorHom p f ≫ ev = HomologicalComplex.tensorHom p g ≫ ev at h
    rw [h, hc g, cancel_epi] at e
    apply HomologicalComplex.hom_ext
    intro j
    by_cases hj : j = -n
    · subst j
      exact (hb _).1 e.symm
    · exact (hd j hj).eq_of_tgt _ _
  · intro g
    have hg : (HomologicalComplex.tensorObj K Y).d (-1) 0 ≫ g.f 0 ≫ u.hom = 0 := by
      rw [← Category.assoc, ← g.comm]
      simp [HomologicalComplex.tensorUnit]
    obtain ⟨hl, hr⟩ := tensorTopBoundaries n _ hg
    obtain ⟨l, el⟩ := (tensorTopDescent n p (Y.X (-n))).2 _ _ hl
    obtain ⟨a, ea⟩ := (hb _).2 l
    change (P.X n ◁ a) ≫ v = l at ea
    have ha : Y.d (-n-1) (-n) ≫ a = 0 := by
      apply (hb _).1
      change (P.X n ◁ (Y.d (-n-1) (-n) ≫ a)) ≫ v = (P.X n ◁ (0 : _ ⟶ _)) ≫ v
      apply (cancel_epi (p.f n ▷ Y.X (-n-1))).mp
      rw [whiskerLeft_comp, Category.assoc, ea, ← whisker_exchange_assoc, el]
      simpa using hr
    let f : Y ⟶ D := mkHomToSingle a (by
      intro j hj
      change j + 1 = -n at hj
      obtain rfl : j = -n-1 := by omega
      exact ha) ≫ mkHomFromSingle (𝟙 _) (by
        intro j hj
        change -n + 1 = j at hj
        exact (hd j (by omega)).eq_of_tgt _ _)
    have hf : f.f (-n) = a := by
      simp only [f, comp_f, mkHomToSingle_f, mkHomFromSingle_f, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    refine ⟨f, ?_⟩
    apply HomologicalComplex.hom_ext
    intro j
    by_cases hj : j = 0
    · subst j
      apply (cancel_mono u.hom).mp
      apply tensorTopExt n
      change i ≫ (HomologicalComplex.tensorHom p f ≫ ev).f 0 ≫ u.hom = _
      rw [hc, hf, ea]
      exact el
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) j hj).eq_of_tgt _ _
end

/-- Pairing against a resolution of a module in degree n represents
maps to the signed dual on test complexes supported in degrees at most -n. -/
theorem bijective_singleDualPairing
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (n : ℤ) (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) [P.IsStrictlyLE n] [P.IsStrictlyGE n] :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op P)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    ∀ (K Y : CochainComplex A ℤ) [K.IsStrictlyLE n] [Y.IsStrictlyLE (-n)]
      (p : K ⟶ P) [QuasiIso p],
      ∀ (ev : HomologicalComplex.tensorObj P D ⟶ I),
        (∀ i : ℤ,
          let e : P.X i ⟶ P.X (-(-i)) := eqToHom (congrArg P.X (neg_neg i).symm)
          let dualTerm : D.X (-i) ≅ (ihom (P.X (-(-i)))).obj (𝟙_ A) :=
            CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)
          HomologicalComplex.ιTensorObj P D i (-i) 0 (add_neg_cancel i) ≫
              ev.f 0 ≫ unit₀.hom =
            (((-1 : ℤ) ^ i.natAbs) • ((e ⊗ₘ dualTerm.hom) ≫
              (ihom.ev (P.X (-(-i)))).app (𝟙_ A)))) →
        Function.Bijective (fun f : Y ⟶ D => HomologicalComplex.tensorHom p f ≫ ev) := by
  intro A D I u K Y _ _ p _ ev hev
  let : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  refine singleDualPairingAux n (Y := Y) (D := D) ?_ p ev ?_
  swap
  · intro Z
    rw [hev n]
    let a : D.X (-n) ≅ (ihom (P.X (-(-n)))).obj (𝟙_ A) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-n)
    exact singlePairingComponent (A := A) (P := P.X n) (P' := P.X (-(-n)))
      (D := D.X (-n)) (T := 𝟙_ A) (eqToIso (congrArg P.X (neg_neg n).symm)) a n.natAbs Z
  · intro i hi
    let a : D.X i ≅ (ihom (P.X (-i))).obj (𝟙_ A) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
    apply IsZero.of_iso _ a
    rw [IsZero.iff_id_eq_zero]
    apply uncurry_injective
    have hz : IsZero (P.X (-i)) := by
      rcases lt_or_gt_of_ne (show -i ≠ n by omega) with h|h
      · exact P.isZero_of_isStrictlyGE n _ h
      · exact P.isZero_of_isStrictlyLE n _ h
    exact ((tensorRight _).map_isZero hz).eq_of_src _ _

end HodgeAtoms.Stack

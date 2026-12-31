module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_commutes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_tensor_frame_of_pair
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_power_frame_of_cartier.api
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Scheme.Modules
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

open Functor.Monoidal Functor.OplaxMonoidal MonoidalCategory
variable {E C U V : Scheme.{u}}

theorem contactPowerCongr {f g : U ⟶ C} (h : f = g) :
    NatTrans.IsMonoidal (pullbackCongr h).hom := by
  cases h
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom]
  infer_instance

def contactPowerSplit (f : U ⟶ C) {A B D : C.Modules} (m : A ≅ B ⊗ D) :
    (pullback f).obj A ≅ (pullback f).obj B ⊗ (pullback f).obj D :=
  (pullback f).mapIso m ≪≫ (μIso (pullback f) B D).symm

theorem contactPowerCompare (s : E ⟶ C) (t : U ⟶ V) {a : U ⟶ E} {p : V ⟶ C}
    (h : t ≫ p = a ≫ s) {A B D : C.Modules} (m : A ≅ B ⊗ D) :
    let c := pullbackComp a s ≪≫ pullbackCongr h.symm ≪≫ (pullbackComp t p).symm
    (pullback a).map (contactPowerSplit s m).hom ≫ δ (pullback a) _ _ ≫
        (c.hom.app B ⊗ₘ c.hom.app D) =
      c.hom.app A ≫ (pullback t).map (contactPowerSplit p m).hom ≫ δ (pullback t) _ _ := by
  intro c
  have := contactPowerCongr h.symm
  have : NatTrans.IsMonoidal c.hom := by
    dsimp only [c, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have hc := NatTrans.IsMonoidal.δ_comp_tensorHom_app c.hom B D
  have hn := c.hom.naturality m.hom
  simp only [comp_δ, Functor.comp_obj, Category.assoc] at hc
  simp only [Functor.comp_map] at hn
  simp only [contactPowerSplit, Iso.trans_hom, Iso.symm_hom, μIso_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [hc, ← Category.assoc, hn, Category.assoc]

theorem contactPowerMark (s : E ⟶ C) (t : U ⟶ V) {a b : U ⟶ E}
    {p q : V ⟶ C} (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s)
    {A B D : C.Modules} (m : A ≅ B ⊗ D)
    (i : (pullback p).obj B ≅ (pullback q).obj B)
    (j : (pullback p).obj D ≅ (pullback q).obj D) :
    let r := contactPowerSplit p m ≪≫ (i ⊗ᵢ j) ≪≫ (contactPowerSplit q m).symm
    (contactAlongMark s t ha hb r).hom ≫ (pullback b).map (contactPowerSplit s m).hom ≫
        δ (pullback b) _ _ =
      (pullback a).map (contactPowerSplit s m).hom ≫ δ (pullback a) _ _ ≫
        ((contactAlongMark s t ha hb i).hom ⊗ₘ (contactAlongMark s t ha hb j).hom) := by
  intro r
  let c := pullbackComp a s ≪≫ pullbackCongr ha.symm ≪≫ (pullbackComp t p).symm
  let e := pullbackComp b s ≪≫ pullbackCongr hb.symm ≪≫ (pullbackComp t q).symm
  have h₁ := contactPowerCompare s t ha m
  have h₂ := contactPowerCompare s t hb m
  apply (cancel_mono (e.hom.app B ⊗ₘ e.hom.app D)).mp
  simp only [Category.assoc, tensorHom_comp_tensorHom]
  have hh {X : C.Modules} (u : (pullback p).obj X ≅ (pullback q).obj X) :
      (contactAlongMark s t ha hb u).hom ≫ e.hom.app X =
        c.hom.app X ≫ (pullback t).map u.hom := by
    rw [contactPowerMark_eq]
    change (c.hom.app X ≫ (pullback t).map u.hom ≫ e.inv.app X) ≫ _ = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
  rw [hh, hh, ← tensorHom_comp_tensorHom, ← Category.assoc (δ _ _ _),
    ← Category.assoc _ (_ ≫ _), h₁, h₂, ← Category.assoc, hh]
  simp only [c, r, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, Category.comp_id, δ_natural]

theorem contactPowerMul (f : U ⟶ C) (I J : C.IdealSheafData) [IsIso (I.sheafMul J)] :
    (pullback f).map (I * J).sheafι ≫ (pullbackObjUnitIso f).hom =
      (contactPowerSplit f (asIso (I.sheafMul J)).symm).hom ≫
        (((pullback f).map I.sheafι ≫ (pullbackObjUnitIso f).hom) ⊗ₘ
         ((pullback f).map J.sheafι ≫ (pullbackObjUnitIso f).hom)) ≫
        (λ_ (𝟙_ U.Modules)).hom := by
  apply (cancel_epi ((pullback f).map (I.sheafMul J))).mp
  simp only [contactPowerSplit, Iso.trans_hom, Iso.symm_hom, μIso_inv, Functor.mapIso_hom,
    asIso_inv, Category.assoc]
  erw [← Functor.map_comp_assoc, Scheme.IdealSheafData.sheafMul_sheafι, ← Functor.map_comp_assoc,
    IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Functor.map_comp, Category.assoc, ← tensorHom_comp_tensorHom_assoc, δ_natural_assoc,
    ← pullback_η, δ_comp_η_tensorHom_assoc,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem contactPowerTensor {Q : StackInGroupoids.{u}} (N M : StackFiniteLocallyFreeModule Q)
    {w y : Q.toSchPseudofunctor.CoGrothendieck} (a : w ⟶ y) {B D : y.base.Modules}
    (i : B ≅ (N.pullback y).obj) (j : D ≅ (M.pullback y).obj) :
    let m : ∀ z : Q.toSchPseudofunctor.CoGrothendieck, (N.pullback z).obj ⊗ (M.pullback z).obj ≅
      ((stackFiniteLocallyFree_tensor N M).pullback z).obj :=
      fun z => μIso (Scheme.Modules.isFiniteLocallyFree z.base).ι (N.pullback z) (M.pullback z)
    (pullback a.base).map ((i ⊗ᵢ j) ≪≫ m y).hom ≫ (contactTransIso (stackFiniteLocallyFree_tensor N M) a).hom =
      δ (pullback a.base) B D ≫
        (((pullback a.base).map i.hom ≫ (contactTransIso N a).hom) ⊗ₘ
         ((pullback a.base).map j.hom ≫ (contactTransIso M a).hom)) ≫ (m w).hom := by
  intro m
  simp only [m, Iso.trans_hom, tensorIso_hom, Functor.map_comp, Category.assoc]
  rw [contactTransIso_tensor N M a, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem contactPowerTop (s : E ⟶ C) (t : U ⟶ V) {a b : U ⟶ E}
    {p q : V ⟶ C} (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s)
    (I : C.IdealSheafData) [IsIso I.sheafι] :
    let z {X : Scheme.{u}} (f : X ⟶ C) :=
      (pullback f).mapIso (asIso I.sheafι) ≪≫ pullbackObjUnitIso f
    (pullback a).map (z s).hom ≫ (pullbackObjUnitIso a).hom =
      (contactAlongMark s t ha hb (z p ≪≫ (z q).symm)).hom ≫
        (pullback b).map (z s).hom ≫ (pullbackObjUnitIso b).hom := by
  intro z
  have form (a : U ⟶ E) (p : V ⟶ C) (h : t ≫ p = a ≫ s) :
      let c := pullbackComp a s ≪≫ pullbackCongr h.symm ≪≫ (pullbackComp t p).symm
      (pullback a).map (z s).hom ≫ (pullbackObjUnitIso a).hom =
        c.hom.app I.sheaf ≫ (pullback t).map (z p).hom ≫ (pullbackObjUnitIso t).hom := by
    intro c
    have := contactPowerCongr h.symm
    have : NatTrans.IsMonoidal c.hom := by
      dsimp only [c, Iso.trans_hom, Iso.symm_hom]
      infer_instance
    have hu : c.hom.app (𝟙_ C.Modules) ≫ η (pullback p ⋙ pullback t) =
        η (pullback s ⋙ pullback a) := by
      rw [← cancel_epi (Functor.LaxMonoidal.ε (pullback s ⋙ pullback a)),
        NatTrans.IsMonoidal.unit_assoc, ε_η, ε_η]
    have hn := c.hom.naturality I.sheafι
    simp only [Functor.comp_map] at hn
    simp only [comp_η, pullback_η] at hu
    simp only [z, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Functor.map_comp, Category.assoc]
    erw [← hu, ← Category.assoc, hn, Category.assoc]
  rw [form a p ha, form b q hb, contactPowerMark_eq]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have hz : (z p ≪≫ (z q).symm).hom ≫ (z q).hom = (z p).hom := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [← Functor.map_comp_assoc, hz]

set_option backward.isDefEq.respectTransparency false in
theorem contactPowerBase {Q : StackInGroupoids.{u}} {w y : Q.toSchPseudofunctor.CoGrothendieck}
    (a : w ⟶ y) {A : y.base.Modules} (z : A ≅ 𝟙_ y.base.Modules) :
    (pullback a.base).map (z ≪≫ (InvertibleSheaf.trivialObjIsoUnit y.base).symm).hom ≫
        (contactTransIso (stackFiniteLocallyFree_unit Q) a).hom =
      ((pullback a.base).map z.hom ≫ (pullbackObjUnitIso a.base).hom) ≫
        (InvertibleSheaf.trivialObjIsoUnit w.base).inv := by
  rw [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((pullback a.base).map z.hom ≫ ·) (contactPowerUnit a)

set_option backward.isDefEq.respectTransparency false in
theorem contact_power_frame_of_cartier {Q : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Q)
    (y : Q.toSchPseudofunctor.CoGrothendieck) {C : Scheme.{u}} (s : y.base ⟶ C)
    (J : C.IdealSheafData) (hJ : J.IsEffectiveCartier)
    (d : (pullback s).obj J.sheaf ≅ (L.pullback y).obj) (k : ℕ) :
    ∃ D : (pullback s).obj (J ^ k).sheaf ≅ ((stackLineNatPow L k).pullback y).obj,
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y)
      (V : Scheme.{u}) (t : w.base ⟶ V) (p q : V ⟶ C)
      (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s)
      (l : (pullback p).obj J.sheaf ≅ (pullback q).obj J.sheaf),
      l.hom ≫ (pullback q).map J.sheafι ≫ (pullbackObjUnitIso q).hom =
        (pullback p).map J.sheafι ≫ (pullbackObjUnitIso p).hom →
      (pullback a.base).map d.hom ≫ (contactTransIso L a).hom =
        (contactAlongMark s t ha hb l).hom ≫ (pullback b.base).map d.hom ≫ (contactTransIso L b).hom →
      ∃ r : (pullback p).obj (J ^ k).sheaf ≅ (pullback q).obj (J ^ k).sheaf,
        r.hom ≫ (pullback q).map (J ^ k).sheafι ≫ (pullbackObjUnitIso q).hom =
          (pullback p).map (J ^ k).sheafι ≫ (pullbackObjUnitIso p).hom ∧
        (pullback a.base).map D.hom ≫ (contactTransIso (stackLineNatPow L k) a).hom =
          (contactAlongMark s t ha hb r).hom ≫
            (pullback b.base).map D.hom ≫ (contactTransIso (stackLineNatPow L k) b).hom := by
  induction k with
  | zero =>
    rw [pow_zero, stackLineNatPow_zero]
    let I : C.IdealSheafData := ⊤
    let z {X : Scheme.{u}} (f : X ⟶ C) :=
      (pullback f).mapIso (asIso I.sheafι) ≪≫ pullbackObjUnitIso f
    refine ⟨z s ≪≫ (InvertibleSheaf.trivialObjIsoUnit y.base).symm, ?_⟩
    intro w a b V t p q ha hb l _ _
    refine ⟨z p ≪≫ (z q).symm, ?_, ?_⟩
    · change ((z p).hom ≫ (z q).inv) ≫ (z q).hom = (z p).hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h := contactPowerTop s t ha hb I
    change (pullback a.base).map (z s).hom ≫ (pullbackObjUnitIso a.base).hom =
      (contactAlongMark s t ha hb (z p ≪≫ (z q).symm)).hom ≫
        (pullback b.base).map (z s).hom ≫ (pullbackObjUnitIso b.base).hom at h
    erw [contactPowerBase a (z s), contactPowerBase b (z s), h, Category.assoc]
  | succ k ih =>
    obtain ⟨D, hD⟩ := ih
    rw [pow_succ, stackLineNatPow_succ]
    have := (J ^ k).isIso_sheafMul hJ
    let m := (asIso ((J ^ k).sheafMul J)).symm
    let N := stackLineNatPow L k
    let n := μIso (Scheme.Modules.isFiniteLocallyFree y.base).ι (N.pullback y) (L.pullback y)
    refine ⟨contactPowerSplit s m ≪≫ (D ⊗ᵢ d) ≪≫ n, ?_⟩
    intro w a b V t p q ha hb l hl hd
    obtain ⟨i, hi, hD'⟩ := hD w a b V t p q ha hb l hl hd
    let r := contactPowerSplit p m ≪≫ (i ⊗ᵢ l) ≪≫ (contactPowerSplit q m).symm
    refine ⟨r, ?_, ?_⟩
    · rw [contactPowerMul q, contactPowerMul p]
      simp only [r, m, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
        tensorIso_hom, tensorHom_comp_tensorHom_assoc, hi, hl]
    · have fa := contactPowerTensor N L a D d
      have fb := contactPowerTensor N L b D d
      rw [Iso.trans_hom, Functor.map_comp, Functor.map_comp,
        Category.assoc, Category.assoc, fa, fb, hD', hd]
      have hr := contactPowerMark s t ha hb m i l
      rw [← Category.assoc ((pullback b.base).map (contactPowerSplit s m).hom),
        ← Category.assoc (contactAlongMark _ _ _ _ r).hom, hr]
      simp only [N, Category.assoc, tensorHom_comp_tensorHom_assoc]

end HodgeAtoms

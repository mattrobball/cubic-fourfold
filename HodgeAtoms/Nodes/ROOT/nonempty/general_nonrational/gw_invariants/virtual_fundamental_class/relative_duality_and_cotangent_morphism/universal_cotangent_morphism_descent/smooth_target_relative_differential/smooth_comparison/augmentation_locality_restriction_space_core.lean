module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingle_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.homologyMap_isIso_of_preservesIsLE
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.AlgebraicGeometry.WeilDeRham.StructureSheafRetraction

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w

/-- Core degree-zero comparison: an isomorphism of the top homology of a derived
pullback determines a unique isomorphism of the degree-zero objects making the
augmentation square commute. -/
theorem augmentation_compatibility_core
    {CY CV : Type*} [Category CY] [Category CV] [Abelian CY] [Abelian CV]
    [HasDerivedCategory CY] [HasDerivedCategory CV]
    (F : DerivedCategory CY ⥤ DerivedCategory CV)
    [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ (m : ℤ) (K : DerivedCategory CY), K.IsLE m → (F.obj K).IsLE m)
    (Kp : DerivedCategory CY) (Kr : DerivedCategory CV)
    (hKp : Kp.IsLE 0) (hKr : Kr.IsLE 0)
    (Ωp : CY) (Ωr : CV)
    (ep : Kp ⟶ (DerivedCategory.singleFunctor CY 0).obj Ωp)
    (er : Kr ⟶ (DerivedCategory.singleFunctor CV 0).obj Ωr)
    (hep : IsIso ((DerivedCategory.homologyFunctor CY 0).map ep))
    (her : IsIso ((DerivedCategory.homologyFunctor CV 0).map er))
    (A0 : CY) (B0 B1 : CV)
    (a : Ωp ≅ A0) (b : B0 ≅ B1) (v : Ωr ≅ B1)
    (α : F.obj Kp ≅ Kr)
    (hXge : (F.obj ((DerivedCategory.singleFunctor CY 0).obj A0)).IsGE 0) :
    ∃! dV : F.obj ((DerivedCategory.singleFunctor CY 0).obj A0) ≅
        (DerivedCategory.singleFunctor CV 0).obj B0,
      ∃ β : F.obj ((DerivedCategory.singleFunctor CY 0).obj Ωp) ≅
          (DerivedCategory.singleFunctor CV 0).obj Ωr,
        β.hom = F.map ((DerivedCategory.singleFunctor CY 0).map a.hom) ≫ dV.hom ≫
          (DerivedCategory.singleFunctor CV 0).map b.hom ≫
          (DerivedCategory.singleFunctor CV 0).map v.inv ∧
        α.hom ≫ er = F.map ep ≫ β.hom := by
  let S_Y := DerivedCategory.singleFunctor CY 0
  let S_V := DerivedCategory.singleFunctor CV 0
  let H_V := DerivedCategory.homologyFunctor CV 0
  let s := DerivedCategory.singleFunctorCompHomologyFunctorIso CV 0
  have hSY_le : (S_Y.obj A0).IsLE 0 := inferInstance
  have hSYΩ_le : (S_Y.obj Ωp).IsLE 0 := inferInstance
  have hSV_le : (S_V.obj B0).IsLE 0 := inferInstance
  have hX_le : (F.obj (S_Y.obj A0)).IsLE 0 := hF 0 _ hSY_le
  have hX_van : ∀ n : ℤ, n ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor CV n).obj (F.obj (S_Y.obj A0))) := by
    intro n hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact DerivedCategory.isZero_of_isGE _ 0 n h
    · exact DerivedCategory.isZero_of_isLE _ 0 n h
  have hSV_van : ∀ n : ℤ, n ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor CV n).obj (S_V.obj B0)) := by
    intro n hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact DerivedCategory.isZero_of_isGE _ 0 n h
    · exact DerivedCategory.isZero_of_isLE _ 0 n h
  have hep' : IsIso (H_V.map (F.map ep)) := by
    apply HodgeAtoms.Stack.homologyMap_isIso_of_preservesIsLE F hF Kp (S_Y.obj Ωp) 0
      hKp hSYΩ_le ep
    · have hz : IsZero ((DerivedCategory.homologyFunctor CY (-1)).obj (S_Y.obj Ωp)) :=
        DerivedCategory.isZero_of_isGE _ 0 (-1) (by omega)
      exact hz.epi _
    · exact hep
  letI : IsIso (H_V.map (F.map ep)) := hep'
  letI : IsIso (H_V.map er) := her
  let e1 : H_V.obj (F.obj (S_Y.obj A0)) ≅ H_V.obj (F.obj (S_Y.obj Ωp)) :=
    H_V.mapIso (F.mapIso (S_Y.mapIso a.symm))
  let e2 : H_V.obj (F.obj (S_Y.obj Ωp)) ≅ H_V.obj (F.obj Kp) :=
    (asIso (H_V.map (F.map ep))).symm
  let e3 : H_V.obj (F.obj Kp) ≅ H_V.obj Kr := H_V.mapIso α
  let e4 : H_V.obj Kr ≅ H_V.obj (S_V.obj Ωr) := asIso (H_V.map er)
  let e5 : H_V.obj (S_V.obj Ωr) ≅ Ωr := s.app Ωr
  let e6 : Ωr ≅ B0 := v ≪≫ b.symm
  let e : H_V.obj (F.obj (S_Y.obj A0)) ≅ B0 := e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6
  have hbij := HodgeAtoms.Stack.homologyToSingle_bijective (F.obj (S_Y.obj A0)) 0 hX_le B0
  let dV0 : F.obj (S_Y.obj A0) ⟶ S_V.obj B0 :=
    (Equiv.ofBijective _ hbij).symm e.hom
  have hdV0 : H_V.map dV0 ≫ s.hom.app B0 = e.hom :=
    (Equiv.ofBijective _ hbij).apply_symm_apply e.hom
  have hHdV0 : IsIso (H_V.map dV0) := by
    have hcomp : IsIso (H_V.map dV0 ≫ s.hom.app B0) := by
      rw [hdV0]
      infer_instance
    exact IsIso.of_isIso_comp_right (H_V.map dV0) (s.hom.app B0)
  have hdV0_iso : IsIso dV0 :=
    Stacks.WeilDeRham.isIso_of_isIso_homologyFunctor_zero dV0 hHdV0 hX_van hSV_van
  letI : IsIso dV0 := hdV0_iso
  let dV : F.obj (S_Y.obj A0) ≅ S_V.obj B0 := asIso dV0
  have hdVH : H_V.map dV.hom ≫ s.hom.app B0 = e.hom := hdV0
  let β : F.obj (S_Y.obj Ωp) ≅ S_V.obj Ωr :=
    F.mapIso (S_Y.mapIso a) ≪≫ dV ≪≫ S_V.mapIso b ≪≫ (S_V.mapIso v).symm
  have hβ : β.hom = F.map (S_Y.map a.hom) ≫ dV.hom ≫ S_V.map b.hom ≫ S_V.map v.inv := by
    simp [β]
  have hnat (X Y : CV) (f : X ⟶ Y) :
      H_V.map (S_V.map f) ≫ s.hom.app Y = s.hom.app X ≫ f :=
    s.hom.naturality f
  have hbv : H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv) =
      s.hom.app B0 ≫ b.hom ≫ v.inv ≫ s.inv.app Ωr := by
    have h1 : H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv) ≫ s.hom.app Ωr =
        s.hom.app B0 ≫ b.hom ≫ v.inv := by
      calc H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv) ≫ s.hom.app Ωr
          = H_V.map (S_V.map b.hom) ≫ (H_V.map (S_V.map v.inv) ≫ s.hom.app Ωr) := by
              simp only [Category.assoc]
        _ = H_V.map (S_V.map b.hom) ≫ (s.hom.app B1 ≫ v.inv) := by rw [hnat]
        _ = (H_V.map (S_V.map b.hom) ≫ s.hom.app B1) ≫ v.inv := by
              simp only [Category.assoc]
        _ = (s.hom.app B0 ≫ b.hom) ≫ v.inv := by rw [hnat]
        _ = s.hom.app B0 ≫ b.hom ≫ v.inv := by simp only [Category.assoc]
    calc H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv)
        = (H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv) ≫ s.hom.app Ωr) ≫
            s.inv.app Ωr := by
          have hid : s.hom.app Ωr ≫ s.inv.app Ωr = 𝟙 _ := by
            rw [← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
          simp only [Category.assoc, hid]
          change H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv) =
            H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv) ≫ 𝟙 (H_V.obj (S_V.obj Ωr))
          rw [Category.comp_id]
      _ = (s.hom.app B0 ≫ b.hom ≫ v.inv) ≫ s.inv.app Ωr := by rw [h1]
      _ = s.hom.app B0 ≫ b.hom ≫ v.inv ≫ s.inv.app Ωr := by simp only [Category.assoc]
  have hkey : H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫ H_V.map dV.hom ≫
      H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv) = H_V.map α.hom ≫ H_V.map er := by
    calc H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫ H_V.map dV.hom ≫
          H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv)
        = H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫ H_V.map dV.hom ≫
            (H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv)) := by
          simp only [Category.assoc]
      _ = H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫ H_V.map dV.hom ≫
            (s.hom.app B0 ≫ b.hom ≫ v.inv ≫ s.inv.app Ωr) := by rw [hbv]
      _ = H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫
            (H_V.map dV.hom ≫ s.hom.app B0) ≫ b.hom ≫ v.inv ≫ s.inv.app Ωr := by
          simp only [Category.assoc]
      _ = H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫ e.hom ≫
            b.hom ≫ v.inv ≫ s.inv.app Ωr := by rw [hdVH]
      _ = H_V.map α.hom ≫ H_V.map er := by
          simp only [e, e1, e2, e3, e4, e5, e6, Iso.trans_hom, Iso.symm_hom,
            Functor.mapIso_hom, asIso_hom, Category.assoc]
          simp [← Functor.map_inv, Functor.comp_obj, IsIso.Iso.inv_hom]
          change H_V.map α.hom ≫ H_V.map er ≫ 𝟙 (H_V.obj (S_V.obj Ωr)) = _
          rw [Category.comp_id]
  letI : (F.obj Kp).IsLE 0 := hF 0 Kp hKp
  have hsquare : α.hom ≫ er = F.map ep ≫ β.hom := by
    apply DerivedCategory.hom_ext_of_isLE (q := 0)
    simp only [Functor.map_comp]
    rw [hβ]
    simp only [Functor.map_comp]
    exact hkey.symm
  refine ⟨dV, ⟨β, hβ, hsquare⟩, ?_⟩
  intro dV' hprop
  obtain ⟨β', hβ', hsquare'⟩ := hprop
  have hs := congrArg (fun f => H_V.map f) hsquare'
  simp only [Functor.map_comp] at hs
  rw [hβ'] at hs
  simp only [Functor.map_comp] at hs
  have hs2 : H_V.map α.hom ≫ H_V.map er =
      H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫ H_V.map dV'.hom ≫
        s.hom.app B0 ≫ b.hom ≫ v.inv ≫ s.inv.app Ωr := by
    calc H_V.map α.hom ≫ H_V.map er
        = H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫ H_V.map dV'.hom ≫
            (H_V.map (S_V.map b.hom) ≫ H_V.map (S_V.map v.inv)) := hs
      _ = H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫ H_V.map dV'.hom ≫
            (s.hom.app B0 ≫ b.hom ≫ v.inv ≫ s.inv.app Ωr) := by rw [hbv]
      _ = H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫ H_V.map dV'.hom ≫
            s.hom.app B0 ≫ b.hom ≫ v.inv ≫ s.inv.app Ωr := by simp only [Category.assoc]
  let Kiso : H_V.obj (F.obj Kp) ≅ H_V.obj (F.obj (S_Y.obj A0)) :=
    asIso (H_V.map (F.map ep)) ≪≫ asIso (H_V.map (F.map (S_Y.map a.hom)))
  let Tiso : B0 ≅ H_V.obj (S_V.obj Ωr) := b ≪≫ v.symm ≪≫ (s.app Ωr).symm
  have hs3 : (H_V.map dV'.hom ≫ s.hom.app B0) ≫ Tiso.hom =
      Kiso.inv ≫ (H_V.map α.hom ≫ H_V.map er) := by
    calc (H_V.map dV'.hom ≫ s.hom.app B0) ≫ Tiso.hom
        = Kiso.inv ≫ Kiso.hom ≫ (H_V.map dV'.hom ≫ s.hom.app B0) ≫ Tiso.hom := by
          rw [← Category.assoc Kiso.inv Kiso.hom, Iso.inv_hom_id, Category.id_comp]
      _ = Kiso.inv ≫ (H_V.map (F.map ep) ≫ H_V.map (F.map (S_Y.map a.hom)) ≫
            H_V.map dV'.hom ≫ s.hom.app B0 ≫ b.hom ≫ v.inv ≫ s.inv.app Ωr) := by
          simp only [Kiso, Tiso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Iso.app_hom,
            Iso.app_inv, Functor.comp_obj, Category.assoc]
      _ = Kiso.inv ≫ (H_V.map α.hom ≫ H_V.map er) := by rw [← hs2]
  have hs4 : H_V.map dV'.hom ≫ s.hom.app B0 =
      (Kiso.inv ≫ (H_V.map α.hom ≫ H_V.map er)) ≫ Tiso.inv := by
    have h := congrArg (fun f => f ≫ Tiso.inv) hs3
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  have hEq : H_V.map dV'.hom ≫ s.hom.app B0 = e.hom := by
    rw [hs4]
    simp only [e, e1, e2, e3, e4, e5, e6, Kiso, Tiso, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, asIso_hom, asIso_inv, Functor.mapIso_hom, Iso.app_hom,
      Iso.app_inv, Functor.comp_obj, ← Functor.map_inv, IsIso.Iso.inv_hom, Category.assoc]
  have hinj := (Equiv.ofBijective _ hbij).injective
  apply Iso.ext
  apply hinj
  change H_V.map dV'.hom ≫ s.hom.app B0 = H_V.map dV.hom ≫ s.hom.app B0
  rw [hEq, hdVH]

end HodgeAtoms.Stack
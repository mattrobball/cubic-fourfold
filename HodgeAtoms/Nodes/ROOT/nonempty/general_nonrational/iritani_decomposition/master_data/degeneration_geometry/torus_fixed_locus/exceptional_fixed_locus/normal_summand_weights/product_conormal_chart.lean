module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.affine_chart_conormal_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_center_affine_cotangent_b_desc_iso
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.AffineReflexivePowerTilde
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped AlgebraicGeometry Polynomial
namespace HodgeAtoms

private theorem productChartConst {A : Type} [CommRing A] {X Y : Scheme.{0}}
    (p : Y ⟶ X) (a : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion a]
    (b : Spec (CommRingCat.of A[X]) ⟶ Y) [IsOpenImmersion b]
    (hp : b ≫ p = Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])) ≫ a)
    (hl : b ''ᵁ ⊤ ≤ p ⁻¹ᵁ (a ''ᵁ ⊤)) (y : A) :
    (b.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A[X])).commRingCatIsoToRingEquiv.symm
        (Polynomial.C y) =
      p.appLE _ _ hl ((a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm y) := by
  let c := CommRingCat.ofHom (Polynomial.C : A →+* A[X])
  let s := (a.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of A)).inv y)
  have h : p.appLE _ _ hl ≫ (b.appIso ⊤).hom =
      (a.appIso ⊤).hom ≫ (Spec.map c).appTop := by
    erw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE,
      ← Stacks.Smooth.appLE_top_top, Scheme.Hom.appLE_comp_appLE]
    exact Stacks.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom hp _ _ _ _
  apply (ConcreteCategory.bijective_of_isIso (b.appIso ⊤).hom).1
  change (b.appIso ⊤).hom ((b.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv (c y))) =
    (p.appLE _ _ hl ≫ (b.appIso ⊤).hom) s
  rw [h]
  simp only [s, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality c) y

private theorem productChartTime {C Y : Scheme.{0}} (j : C ⟶ Y) [IsClosedImmersion j]
    {V W : Y.Opens} (hw : W ≤ V) (ht : ⊤ ≤ j ⁻¹ᵁ V)
    (g : Γ(j.ker.sheaf, V)) (g' : Γ(j.ker.sheaf, W))
    (hg : j.ker.sheafι.app W g' = Y.presheaf.map (homOfLE hw).op (j.ker.sheafι.app V g)) :
    (Scheme.Modules.presheaf j.conormal.obj).map (homOfLE (show j ⁻¹ᵁ W ≤ ⊤ from le_top)).op
      (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSectionsLE j.ker.sheaf V ⊤ ht g)) =
      Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv (j ⁻¹ᵁ W)
        (j.pullbackSections j.ker.sheaf W g') := by
  have he : j.ker.sheaf.presheaf.map (homOfLE hw).op g = g' := by
    apply j.ker.sheafι_app_injective W
    exact (PresheafOfModules.naturality_apply j.ker.sheafι.val (homOfLE hw).op g).trans hg.symm
  rw [← he]
  erw [← PresheafOfModules.naturality_apply j.conormalObjIsoPullbackKer.inv.val, Scheme.Hom.presheaf_map_pullbackSectionsLE,
    ← Scheme.Hom.pullbackSectionsLE_map j j.ker.sheaf V _ _ (homOfLE hw) le_rfl,
    Scheme.Hom.pullbackSectionsLE_self]
  rfl

private theorem productChartOne {C : Scheme.{0}} {B : CommRingCat.{0}} (v : Spec B ⟶ C) :
    ((tildeSelf (R := B)) ≪≫ (Scheme.Modules.pullbackObjUnitIso v).symm).hom.app ⊤
      (tilde.toOpen (ModuleCat.of B B) ⊤ (1 : B)) =
      v.pullbackSectionsLE (𝟙_ C.Modules) ⊤ ⊤ le_top (1 : Γ(C, ⊤)) := by
  let e := Scheme.Modules.pullbackObjUnitIso v
  have he : e.hom.app ⊤ (v.pullbackSectionsLE (𝟙_ C.Modules) ⊤ ⊤ le_top (1 : Γ(C, ⊤))) =
      (1 : Γ(Spec B, ⊤)) :=
    (pullbackObjUnitIso_pullbackSectionsLE v ⊤ ⊤ le_top (1 : Γ(C, ⊤))).trans
      (map_one (v.appLE ⊤ ⊤ le_top).hom)
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1
  rw [he]
  change ((tildeSelf (R := B)).hom ≫ e.inv ≫ e.hom).app ⊤ _ = _
  erw [e.inv_hom_id]
  exact Stacks.AlgebraicGeometry.toOpen_one (R := B)

set_option backward.isDefEq.respectTransparency false in
/-- On a polynomial chart a square of closed immersions and the time section
give the two standard inclusions of the conormal module. -/
@[blueprint "product_conormal_chart"]
theorem productConormalChart {A : Type} [CommRing A] (I : Ideal A)
    {Z X C Y : Scheme.{0}} {i : Z ⟶ X} {j : C ⟶ Y}
    [IsClosedImmersion i] [IsClosedImmersion j] {h : C ⟶ Z} {p : Y ⟶ X}
    (comm : j ≫ p = h ≫ i)
    (a : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion a]
    (b : Spec (CommRingCat.of A[X]) ⟶ Y) [IsOpenImmersion b]
    (v : Spec (CommRingCat.of (A ⧸ I)) ⟶ C)
    (hp : b ≫ p = Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])) ≫ a)
    (ha : IsPullback (v ≫ h) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) i a)
    (hb : IsPullback v (Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I).toRingHom)) j b)
    (V : Y.Opens) (ht : ⊤ ≤ j ⁻¹ᵁ V) (g : Γ(j.ker.sheaf, V))
    (hl : b ''ᵁ ⊤ ≤ V)
    (hg : b.appLE V ⊤ ((b.preimage_image_eq ⊤).ge.trans (Set.preimage_mono hl))
      (j.ker.sheafι.app V g) = (Scheme.ΓSpecIso (CommRingCat.of A[X])).inv Polynomial.X) :
    let t := (Scheme.Modules.unitHomEquivTop j.conormal.obj).symm
      (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSectionsLE j.ker.sheaf V ⊤ ht g))
    IsIso ((Scheme.Modules.pullback v).map (biprod.desc (Stack.conormalSquareMap comm) t)) := by
  intro t
  let E : Algebra.Extension A (A ⧸ I) :=
    Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ A I) (Ideal.Quotient.mk_surjective)
  let E' : Algebra.Extension A (A ⧸ I) :=
    Algebra.Extension.ofSurjective (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I) (by
      intro x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨Polynomial.C r, by simp⟩)
  let U := a ''ᵁ ⊤
  let W := b ''ᵁ ⊤
  have hm : W ≤ p ⁻¹ᵁ U := by
    rintro _ ⟨y, _, rfl⟩
    exact ⟨_, trivial, (congrArg (fun f : Spec (CommRingCat.of A[X]) ⟶ X => f y) hp).symm⟩
  have ho : j ⁻¹ᵁ W ≤ h ⁻¹ᵁ (i ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← comm, Scheme.Hom.comp_preimage]
    exact Set.preimage_mono hm
  have hw : ⊤ ≤ v ⁻¹ᵁ (j ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, hb.w, Scheme.Hom.comp_preimage,
      show b ⁻¹ᵁ W = ⊤ from b.preimage_image_eq ⊤, Scheme.Hom.preimage_top]
  have hu : ⊤ ≤ (v ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ U) := hw.trans (Set.preimage_mono ho)
  have hid : a ≫ 𝟙 X = Spec.map (CommRingCat.ofHom (algebraMap A E.Ring)) ≫ a := by
    change a ≫ 𝟙 X = Spec.map (𝟙 _) ≫ a
    simp
  obtain ⟨e, he⟩ := affineChartConormalGenerator (i := i) (𝟙 X) a E a (v ≫ h) hid ha hu
  obtain ⟨e', he'⟩ := affineChartConormalGenerator (i := j) p a E' b v hp hb hw
  let F := Scheme.Modules.pullback v
  let d := Stack.conormalSquareMap comm
  let l := e.symm ≪≫ (Scheme.Modules.pullbackComp v h).symm.app i.conormal.obj
  let r := (tildeSelf (R := CommRingCat.of (A ⧸ I))) ≪≫ (Scheme.Modules.pullbackObjUnitIso v).symm
  let fM := l.hom ≫ F.map d ≫ e'.hom
  let fB := r.hom ≫ F.map t ≫ e'.hom
  have hi : IsIso (biprod.desc fM fB) := by
    apply productCenterAffineCotangentBDescIso I fM fB
    · intro y x hxy
      let sy := i.ker.sectionMk _ (affineChartCotangentConormalIdealSection (i := i)
        (𝟙 X) a E a (v ≫ h) hid ha y)
      let sx := j.ker.sectionMk _ (affineChartCotangentConormalIdealSection (i := j)
        p a E' b v hp hb x)
      have hs : j.ker.sheafι.app W sx = p.appLE U W hm (i.ker.sheafι.app U sy) := by
        dsimp only [sx, sy]
        erw [Scheme.IdealSheafData.sheafι_app_sectionMk, Scheme.IdealSheafData.sheafι_app_sectionMk]
        rw [hxy]
        exact productChartConst p a b hp hm y.val
      have hd := conormalSquareMap_app_pullbackSectionsLE comm U W hm sy sx hs
        (j ⁻¹ᵁ W) ho le_rfl
      rw [Scheme.Hom.pullbackSectionsLE_self] at hd
      refine Eq.trans ?_ (he' x)
      erw [← he y]
      change e'.hom.app ⊤ ((F.map d).app ⊤
        (((Scheme.Modules.pullbackComp v h).inv.app i.conormal.obj).app ⊤
        (e.inv.app ⊤ (e.hom.app ⊤ _)))) = _
      have ec (s : Γ((Scheme.Modules.pullback (v ≫ h)).obj i.conormal.obj, ⊤)) :
          e.inv.app ⊤ (e.hom.app ⊤ s) = s := by
        change (e.hom ≫ e.inv).app ⊤ s = s
        rw [e.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      erw [ec,
        Scheme.Hom.pullbackSectionsLE_comp h _ _ v _ ho hw,
        Scheme.Hom.pullbackSectionsLE_naturality, hd]
    · intro x hx
      let sx := j.ker.sectionMk _ (affineChartCotangentConormalIdealSection (i := j)
        p a E' b v hp hb x)
      have hs : j.ker.sheafι.app W sx = Y.presheaf.map (homOfLE hl).op (j.ker.sheafι.app V g) := by
        apply (ConcreteCategory.bijective_of_isIso (b.appIso ⊤).hom).1
        dsimp only [sx]
        erw [Scheme.IdealSheafData.sheafι_app_sectionMk, hx]
        change (b.appIso ⊤).hom ((b.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv Polynomial.X)) =
          (Y.presheaf.map (homOfLE hl).op ≫ (b.appIso ⊤).hom) _
        rw [Iso.inv_hom_id_apply, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
        exact hg.symm
      have hr := productChartOne (B := CommRingCat.of (A ⧸ I)) v
      have ht' : Scheme.Modules.Hom.app t ⊤ (1 : Γ(C, ⊤)) = Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
          (j.pullbackSectionsLE j.ker.sheaf V ⊤ ht g) :=
        (Scheme.Modules.unitHomEquivTop_apply _ t).symm.trans (Equiv.apply_symm_apply _ _)
      refine Eq.trans ?_ (he' x)
      change e'.hom.app ⊤ ((F.map t).app ⊤ (r.hom.app ⊤ _)) = _
      erw [hr, Scheme.Hom.pullbackSectionsLE_naturality, ht',
        ← Scheme.Hom.pullbackSectionsLE_map v j.conormal.obj ⊤ ⊤ le_top (homOfLE le_top) hw,
        productChartTime j hl ht g sx hs]
  let L := biprod.mapIso l r
  have hi' : IsIso (L.hom ≫ biprod.desc (F.map d) (F.map t) ≫ e'.hom) := by
    have eq : L.hom ≫ biprod.desc (F.map d) (F.map t) ≫ e'.hom = biprod.desc fM fB := by
      apply biprod.hom_ext' <;>
        simp only [L, fM, fB, biprod.mapIso_hom, ← Category.assoc, biprod.inl_map, biprod.inr_map,
          biprod.inl_desc, biprod.inr_desc] <;> simp only [Category.assoc, biprod.inl_desc, biprod.inr_desc]
    rw [eq]
    exact hi
  have hmid : IsIso (biprod.desc (F.map d) (F.map t) ≫ e'.hom) := IsIso.of_isIso_comp_left L.hom (biprod.desc (F.map d) (F.map t) ≫ e'.hom)
  have hdesc : IsIso (biprod.desc (F.map d) (F.map t)) := IsIso.of_isIso_comp_right (biprod.desc (F.map d) (F.map t)) e'.hom
  change IsIso (F.map (biprod.desc d t))
  have : F.IsLeftAdjoint := ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction v⟩⟩
  have : PreservesBinaryBiproduct ((Scheme.Modules.pullback h).obj i.conormal.obj) (𝟙_ C.Modules) F :=
    preservesBinaryBiproduct_of_preservesBinaryCoproduct F
  erw [← biprod.mapBiprod_hom_desc]
  infer_instance

end HodgeAtoms

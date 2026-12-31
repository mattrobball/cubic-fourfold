module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.restrictedChartData
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_sections_etale
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Transporting a pulled-back section across a commutative square of schemes via the pullback
composition, congruence, and morphism comparisons. -/
theorem pullback_square_pullbackSectionsLE
    {Z Y C P X : Scheme.{u}} {v : Z ⟶ Y} {k : Y ⟶ C} {i : C ⟶ P} {q : Y ⟶ X} {a : X ⟶ P}
    (hw : k ≫ i = q ≫ a) (M : P.Modules) (N : X.Modules) (φ : (pullback a).obj M ⟶ N)
    (U_U : P.Opens) (U_V : X.Opens) (hU : U_V ≤ a ⁻¹ᵁ U_U) (hV : (⊤ : Z.Opens) ≤ (v ≫ q) ⁻¹ᵁ U_V)
    (hW : (⊤ : Z.Opens) ≤ ((v ≫ k) ≫ i) ⁻¹ᵁ U_U) (s : Γ(M, U_U)) :
    ((pullbackComp v k).inv.app ((pullback i).obj M) ≫
      (pullback v).map ((pullbackComp k i).hom.app M ≫ (pullbackCongr hw).hom.app M ≫
        (pullbackComp q a).inv.app M ≫ (pullback q).map φ)).app ⊤
      (((pullbackComp (v ≫ k) i).inv.app M).app ⊤ (((v ≫ k) ≫ i).pullbackSectionsLE M U_U ⊤ hW s)) =
    ((pullbackComp v q).inv.app N).app ⊤
      ((v ≫ q).pullbackSectionsLE N U_V ⊤ hV (φ.app U_V (a.pullbackSectionsLE M U_U U_V hU s))) := by
  let ψ : (pullback k).obj ((pullback i).obj M) ⟶ (pullback q).obj N :=
    (pullbackComp k i).hom.app M ≫ (pullbackCongr hw).hom.app M ≫
      (pullbackComp q a).inv.app M ≫ (pullback q).map φ
  have hWvk : (⊤ : Z.Opens) ≤ (v ≫ k) ⁻¹ᵁ (i ⁻¹ᵁ U_U) := hW
  have hWv : (⊤ : Z.Opens) ≤ v ⁻¹ᵁ (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) := hW
  have h1 := Scheme.Hom.pullbackSectionsLE_comp (f := v ≫ k) (g := i) M U_U (i ⁻¹ᵁ U_U) le_rfl
    (W := ⊤) hWvk s
  have h2 := Scheme.Hom.pullbackSectionsLE_comp (f := v) (g := k) ((pullback i).obj M)
    (i ⁻¹ᵁ U_U) (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) le_rfl (W := ⊤) hWv
    (i.pullbackSectionsLE M U_U (i ⁻¹ᵁ U_U) le_rfl s)
  have hqV : q ⁻¹ᵁ U_V ≤ k ⁻¹ᵁ (i ⁻¹ᵁ U_U) := by
    have : (q ≫ a) ⁻¹ᵁ U_U = k ⁻¹ᵁ (i ⁻¹ᵁ U_U) := by rw [← hw]; rfl
    rw [← this]
    exact Set.preimage_mono hU
  have h5 := Scheme.Hom.pullbackSectionsLE_comp (f := q) (g := a) M U_U U_V hU
    (W := q ⁻¹ᵁ U_V) le_rfl s
  have htop_qV : (⊤ : Z.Opens) ≤ v ⁻¹ᵁ (q ⁻¹ᵁ U_V) := hV
  let t0 := k.pullbackSectionsLE ((pullback i).obj M) (i ⁻¹ᵁ U_U) (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) le_rfl
    (i.pullbackSectionsLE M U_U (i ⁻¹ᵁ U_U) le_rfl s)
  have hrest_inner :
      v.pullbackSectionsLE ((pullback q).obj N) (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) ⊤ hWv
        (ψ.app (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) t0) =
      v.pullbackSectionsLE ((pullback q).obj N) (q ⁻¹ᵁ U_V) ⊤ htop_qV
        (q.pullbackSectionsLE N U_V (q ⁻¹ᵁ U_V) le_rfl
          (φ.app U_V (a.pullbackSectionsLE M U_U U_V hU s))) := by
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
    have hr := Scheme.Hom.pullbackSections_restrict v ((pullback q).obj N)
      (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) (homOfLE hqV) (ψ.app (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) t0)
    have hcomp_map : (((pullback v).obj ((pullback q).obj N)).presheaf.map (homOfLE hWv).op)
        (v.pullbackSections ((pullback q).obj N) (k ⁻¹ᵁ (i ⁻¹ᵁ U_U))
          (ψ.app (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) t0)) =
        (((pullback v).obj ((pullback q).obj N)).presheaf.map (homOfLE htop_qV).op)
          ((((pullback v).obj ((pullback q).obj N)).presheaf.map
              ((TopologicalSpace.Opens.map v.base).map (homOfLE hqV)).op)
            (v.pullbackSections ((pullback q).obj N) (k ⁻¹ᵁ (i ⁻¹ᵁ U_U))
              (ψ.app (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) t0))) := by
      have hm := (((pullback v).obj ((pullback q).obj N)).presheaf.map_comp
        ((TopologicalSpace.Opens.map v.base).map (homOfLE hqV)).op (homOfLE htop_qV).op)
      exact congrArg (fun f => f (v.pullbackSections ((pullback q).obj N) (k ⁻¹ᵁ (i ⁻¹ᵁ U_U))
        (ψ.app (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) t0))) hm
    rw [hcomp_map, hr]
    congr 1
    congr 1
    have hnat1 := Scheme.Modules.Hom.naturality_apply ψ (homOfLE hqV) t0
    rw [← hnat1]
    have hstep1 : (((pullback k).obj ((pullback i).obj M)).presheaf.map (homOfLE hqV).op) t0 =
        k.pullbackSectionsLE ((pullback i).obj M) (i ⁻¹ᵁ U_U) (q ⁻¹ᵁ U_V) hqV
          (i.pullbackSectionsLE M U_U (i ⁻¹ᵁ U_U) le_rfl s) := by
      let si := i.pullbackSectionsLE M U_U (i ⁻¹ᵁ U_U) le_rfl s
      change (((pullback k).obj ((pullback i).obj M)).presheaf.map (homOfLE hqV).op)
          (k.pullbackSectionsLE ((pullback i).obj M) (i ⁻¹ᵁ U_U) (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) le_rfl si) =
        k.pullbackSectionsLE ((pullback i).obj M) (i ⁻¹ᵁ U_U) (q ⁻¹ᵁ U_V) hqV si
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
      have hm := (((pullback k).obj ((pullback i).obj M)).presheaf.map_comp
        (homOfLE (le_rfl : k ⁻¹ᵁ (i ⁻¹ᵁ U_U) ≤ k ⁻¹ᵁ (i ⁻¹ᵁ U_U))).op (homOfLE hqV).op)
      exact (congrArg (fun f => f (k.pullbackSections ((pullback i).obj M) (i ⁻¹ᵁ U_U) si)) hm).symm
    rw [hstep1]
    dsimp only [ψ]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom (f := k) (g := i) M U_U (i ⁻¹ᵁ U_U) le_rfl hqV s,
      Scheme.Hom.pullbackSectionsLE_congr (g := k ≫ i) (g' := q ≫ a) M U_U (q ⁻¹ᵁ U_V) hqV hw s,
      h5, Scheme.Hom.pullbackSectionsLE_naturality]
  have h6 := Scheme.Hom.pullbackSectionsLE_comp (f := v) (g := q) N U_V (q ⁻¹ᵁ U_V) le_rfl
    htop_qV (φ.app U_V (a.pullbackSectionsLE M U_U U_V hU s))
  change ((pullback v).map ψ).app ⊤
      (((pullbackComp v k).inv.app ((pullback i).obj M)).app ⊤
        (((pullbackComp (v ≫ k) i).inv.app M).app ⊤
          (((v ≫ k) ≫ i).pullbackSectionsLE M U_U ⊤ hW s))) = _
  rw [h1, h2]
  change ((pullback v).map ψ).app ⊤
      (v.pullbackSectionsLE ((pullback k).obj ((pullback i).obj M)) (k ⁻¹ᵁ (i ⁻¹ᵁ U_U)) ⊤ hWv t0) = _
  rw [Scheme.Hom.pullbackSectionsLE_naturality, hrest_inner, ← h6]

set_option backward.isDefEq.respectTransparency false in
/-- For an open restriction of LCI charts with `B.p = a ≫ A.p`, the ambient cotangent factor from
`affineChartCotangentFactors` on the larger chart is transported by `restrictedAmbientDiffIso` to
the one on the restricted chart. -/
theorem openRestriction_affineFactor_ambient
    {S C : Scheme.{u}} {f : C ⟶ S} (A : LCICurveChart f)
    (W : Scheme.{u}) (e : W ⟶ C) (et : Etale e) (P : Scheme.{u}) (a : P ⟶ A.P)
    [IsOpenImmersion a] (pos : 1 ≤ A.d) (sm : SmoothOfRelativeDimension A.d (a ≫ A.p))
    (i : W ⟶ P) (reg : IsRegularClosedImmersion i) (comm : i ≫ (a ≫ A.p) = e ≫ f)
    (rank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (A.d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ reg.1)).obj).over U))
    (k : W ⟶ A.W) [IsOpenImmersion k] (sq : IsPullback k i A.i a)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (V : AffineLCIChartPresentation
      ({ W := W, e := e, etale := et, P := P, p := a ≫ A.p, d := A.d, positive := pos,
         smooth := sm, i := i, regular := reg, comm := comm, conormalRank := rank } : LCICurveChart f)
      (B := K) base) :
    let B : LCICurveChart f := ⟨W, e, et, P, a ≫ A.p, A.d, pos, sm, i, reg, comm, rank⟩
    letI := V.ambientOpen
    letI := V.sourceOpen
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion B.i := B.regular.1
    let U : AffineLCIChartPresentation A (B := K) base :=
      ⟨V.extension, V.smooth, V.ambient ≫ a, inferInstance, V.source ≫ k, inferInstance,
        by rw [Category.assoc, V.overBase], V.cartesian.paste_horiz sq⟩
    let aP := affineChartCotangentFactors A.p base U.extension U.ambient U.source U.overBase U.cartesian
    let aQ := affineChartCotangentFactors B.p base V.extension V.ambient V.source V.overBase V.cartesian
    aP.1.exists.choose =
      ((pullbackComp V.source k).app ((pullback A.i).obj (schemeDifferentialPair A.p).1)).symm ≪≫
        (pullback V.source).mapIso (restrictedAmbientDiffIso A.p sq) ≪≫ aQ.1.exists.choose := by
  intro B U aP aQ
  let := V.ambientOpen
  let := V.sourceOpen
  let := U.ambientOpen
  let := U.sourceOpen
  let : IsClosedImmersion A.i := A.regular.1
  let : IsClosedImmersion B.i := B.regular.1
  symm
  refine aP.1.unique ?_ aP.1.exists.choose_spec
  intro x
  let U_U := U.ambient ''ᵁ (⊤ : (Spec (CommRingCat.of U.extension.Ring)).Opens)
  let U_V := V.ambient ''ᵁ (⊤ : (Spec (CommRingCat.of V.extension.Ring)).Opens)
  have hU_le : U_V ≤ a ⁻¹ᵁ U_U := by
    rintro z ⟨y, -, rfl⟩
    exact ⟨y, trivial, rfl⟩
  have hV_le : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (V.source ≫ B.i) ⁻¹ᵁ U_V := by
    rw [V.cartesian.w]
    change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring K))) ⁻¹ᵁ
      (V.ambient ⁻¹ᵁ (V.ambient ''ᵁ ⊤))
    rw [V.ambient.preimage_image_eq, Scheme.Hom.preimage_top]
  have hW_le : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ ((V.source ≫ k) ≫ A.i) ⁻¹ᵁ U_U := by
    rw [U.cartesian.w]
    change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap U.extension.Ring K))) ⁻¹ᵁ
      (U.ambient ⁻¹ᵁ (U.ambient ''ᵁ ⊤))
    rw [U.ambient.preimage_image_eq, Scheme.Hom.preimage_top]
  let e_a := (schemeDifferentialPair_etaleComparison A.p (a ≫ A.p) a (𝟙 S)
    (Category.comp_id _).symm).exists.choose
  have he_a := (schemeDifferentialPair_etaleComparison A.p (a ≫ A.p) a (𝟙 S)
    (Category.comp_id _).symm).exists.choose_spec
  let eAU := (U.ambient.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of U.extension.Ring)).commRingCatIsoToRingEquiv
  let eAV := (V.ambient.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of V.extension.Ring)).commRingCatIsoToRingEquiv
  have hring : a.appLE U_U U_V hU_le (eAU.symm x) = eAV.symm x := by
    apply (ConcreteCategory.bijective_of_isIso (V.ambient.appIso ⊤).hom).1
    have hcomp := Scheme.Hom.appLE_comp_appLE V.ambient a U_U U_V ⊤ hU_le
      (V.ambient.preimage_image_eq ⊤).ge
    have h1 := congrArg (fun φ => φ (eAU.symm x)) hcomp
    rw [ConcreteCategory.comp_apply] at h1
    have happV : V.ambient.appLE U_V ⊤ (V.ambient.preimage_image_eq ⊤).ge = (V.ambient.appIso ⊤).hom := by
      rw [Scheme.Hom.appIso_hom]; rfl
    have happU : (V.ambient ≫ a).appLE U_U ⊤ (U.ambient.preimage_image_eq ⊤).ge =
        (U.ambient.appIso ⊤).hom := by
      rw [Scheme.Hom.appIso_hom]; rfl
    rw [happV, happU] at h1
    rw [h1]
    have hcancelU : (U.ambient.appIso ⊤).hom ((U.ambient.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv x)) =
        (Scheme.ΓSpecIso _).inv x :=
      congrArg (fun φ => φ ((Scheme.ΓSpecIso _).inv x)) (U.ambient.appIso ⊤).inv_hom_id
    have hcancelV : (V.ambient.appIso ⊤).hom ((V.ambient.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv x)) =
        (Scheme.ΓSpecIso _).inv x :=
      congrArg (fun φ => φ ((Scheme.ΓSpecIso _).inv x)) (V.ambient.appIso ⊤).inv_hom_id
    exact hcancelU.trans hcancelV.symm
  have hsq := pullback_square_pullbackSectionsLE (v := V.source) sq.w
    (schemeDifferentialPair A.p).1 (schemeDifferentialPair (a ≫ A.p)).1 e_a.hom
    U_U U_V hU_le hV_le hW_le ((schemeDifferentialPair A.p).2.d (eAU.symm x))
  have hed := etaleComparison_pullbackSectionsLE_d a A.p (a ≫ A.p) (Category.comp_id _).symm
    e_a he_a U_U U_V hU_le (eAU.symm x)
  rw [hed, hring] at hsq
  have hspec := aQ.1.exists.choose_spec x
  have hsq' : (((pullback V.source).map (restrictedAmbientDiffIso A.p sq).hom).app ⊤)
      ((((pullbackComp V.source k).inv.app ((pullback A.i).obj (schemeDifferentialPair A.p).1)).app ⊤)
        (((pullbackComp (V.source ≫ k) A.i).inv.app (schemeDifferentialPair A.p).1).app ⊤
          (((V.source ≫ k) ≫ A.i).pullbackSectionsLE (schemeDifferentialPair A.p).1 U_U ⊤ hW_le
            ((schemeDifferentialPair A.p).2.d (eAU.symm x))))) =
      ((pullbackComp V.source B.i).inv.app (schemeDifferentialPair B.p).1).app ⊤
        ((V.source ≫ B.i).pullbackSectionsLE (schemeDifferentialPair B.p).1 U_V ⊤ hV_le
          ((schemeDifferentialPair B.p).2.d (eAV.symm x))) := by
    rw [restrictedAmbientDiffIso_eq]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hsq
    exact hsq
  simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply] at hsq'
  exact (congrArg (aQ.1.exists.choose.hom.app ⊤) hsq').trans hspec

set_option backward.isDefEq.respectTransparency false in
/-- For an open restriction of LCI charts, the conormal factor from `affineChartCotangentFactors`
on the larger chart is transported by `restrictedConormalIso` to the one on the restricted chart. -/
theorem openRestriction_affineFactor_conormal
    {S C : Scheme.{u}} {f : C ⟶ S} (A : LCICurveChart f)
    (W : Scheme.{u}) (e : W ⟶ C) (et : Etale e) (P : Scheme.{u}) (a : P ⟶ A.P)
    [IsOpenImmersion a] (pos : 1 ≤ A.d) (sm : SmoothOfRelativeDimension A.d (a ≫ A.p))
    (i : W ⟶ P) (reg : IsRegularClosedImmersion i) (comm : i ≫ (a ≫ A.p) = e ≫ f)
    (rank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (A.d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ reg.1)).obj).over U))
    (k : W ⟶ A.W) [IsOpenImmersion k] (sq : IsPullback k i A.i a)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (V : AffineLCIChartPresentation
      ({ W := W, e := e, etale := et, P := P, p := a ≫ A.p, d := A.d, positive := pos,
         smooth := sm, i := i, regular := reg, comm := comm, conormalRank := rank } : LCICurveChart f)
      (B := K) base) :
    let B : LCICurveChart f := ⟨W, e, et, P, a ≫ A.p, A.d, pos, sm, i, reg, comm, rank⟩
    letI := V.ambientOpen
    letI := V.sourceOpen
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion B.i := B.regular.1
    let U : AffineLCIChartPresentation A (B := K) base :=
      ⟨V.extension, V.smooth, V.ambient ≫ a, inferInstance, V.source ≫ k, inferInstance,
        by rw [Category.assoc, V.overBase], V.cartesian.paste_horiz sq⟩
    let aP := affineChartCotangentFactors A.p base U.extension U.ambient U.source U.overBase U.cartesian
    let aQ := affineChartCotangentFactors B.p base V.extension V.ambient V.source V.overBase V.cartesian
    aP.2.choose_spec.exists.choose =
      ((pullbackComp V.source k).app A.i.conormal.obj).symm ≪≫
        (pullback V.source).mapIso (restrictedConormalIso sq) ≪≫ aQ.2.choose_spec.exists.choose := by
  intro B U aP aQ
  let := V.ambientOpen
  let := V.sourceOpen
  let := U.ambientOpen
  let := U.sourceOpen
  let : IsClosedImmersion A.i := A.regular.1
  let : IsClosedImmersion B.i := B.regular.1
  symm
  refine aP.2.choose_spec.unique ?_ aP.2.choose_spec.exists.choose_spec
  intro x
  let U_U := U.ambient ''ᵁ (⊤ : (Spec (CommRingCat.of U.extension.Ring)).Opens)
  let U_V := V.ambient ''ᵁ (⊤ : (Spec (CommRingCat.of V.extension.Ring)).Opens)
  have hU_le : U_V ≤ a ⁻¹ᵁ U_U := by
    rintro z ⟨y, -, rfl⟩
    exact ⟨y, trivial, rfl⟩
  have hV_le : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (V.source ≫ B.i) ⁻¹ᵁ U_V := by
    rw [V.cartesian.w]
    change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring K))) ⁻¹ᵁ
      (V.ambient ⁻¹ᵁ (V.ambient ''ᵁ ⊤))
    rw [V.ambient.preimage_image_eq, Scheme.Hom.preimage_top]
  have hW_le : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ ((V.source ≫ k) ≫ A.i) ⁻¹ᵁ U_U := by
    rw [U.cartesian.w]
    change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap U.extension.Ring K))) ⁻¹ᵁ
      (U.ambient ⁻¹ᵁ (U.ambient ''ᵁ ⊤))
    rw [U.ambient.preimage_image_eq, Scheme.Hom.preimage_top]
  let eAU := (U.ambient.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of U.extension.Ring)).commRingCatIsoToRingEquiv
  let eAV := (V.ambient.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of V.extension.Ring)).commRingCatIsoToRingEquiv
  have hring : a.appLE U_U U_V hU_le (eAU.symm x.1) = eAV.symm x.1 := by
    apply (ConcreteCategory.bijective_of_isIso (V.ambient.appIso ⊤).hom).1
    have hcomp := Scheme.Hom.appLE_comp_appLE V.ambient a U_U U_V ⊤ hU_le
      (V.ambient.preimage_image_eq ⊤).ge
    have h1 := congrArg (fun φ => φ (eAU.symm x.1)) hcomp
    rw [ConcreteCategory.comp_apply] at h1
    have happV : V.ambient.appLE U_V ⊤ (V.ambient.preimage_image_eq ⊤).ge = (V.ambient.appIso ⊤).hom := by
      rw [Scheme.Hom.appIso_hom]; rfl
    have happU : (V.ambient ≫ a).appLE U_U ⊤ (U.ambient.preimage_image_eq ⊤).ge =
        (U.ambient.appIso ⊤).hom := by
      rw [Scheme.Hom.appIso_hom]; rfl
    rw [happV, happU] at h1
    rw [h1]
    have hcancelU : (U.ambient.appIso ⊤).hom ((U.ambient.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv x.1)) =
        (Scheme.ΓSpecIso _).inv x.1 :=
      congrArg (fun φ => φ ((Scheme.ΓSpecIso _).inv x.1)) (U.ambient.appIso ⊤).inv_hom_id
    have hcancelV : (V.ambient.appIso ⊤).hom ((V.ambient.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv x.1)) =
        (Scheme.ΓSpecIso _).inv x.1 :=
      congrArg (fun φ => φ ((Scheme.ΓSpecIso _).inv x.1)) (V.ambient.appIso ⊤).inv_hom_id
    exact hcancelU.trans hcancelV.symm
  have hker : B.i.ker = A.i.ker.comap a :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback A.i sq.flip
  let φ : (pullback a).obj A.i.ker.sheaf ⟶ B.i.ker.sheaf :=
    A.i.ker.pullbackSheafHom a ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf hker.symm)
  have heq_sheafι : ∀ {I₁ I₂ : B.P.IdealSheafData} (h : I₁ = I₂),
      eqToHom (congrArg Scheme.IdealSheafData.sheaf h) ≫ I₂.sheafι = I₁.sheafι := by
    rintro I₁ _ rfl
    exact Category.id_comp _
  have hφ_sheafι : φ ≫ B.i.ker.sheafι =
      (pullback a).map A.i.ker.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso a).hom := by
    dsimp only [φ]
    rw [Category.assoc, heq_sheafι hker.symm, A.i.ker.pullbackSheafHom_sheafι a]
  have hφ_sec : φ.app U_V (a.pullbackSectionsLE A.i.ker.sheaf U_U U_V hU_le
      (A.i.ker.sectionMk (eAU.symm x.1) (aP.2.choose x))) =
      B.i.ker.sectionMk (eAV.symm x.1) (aQ.2.choose x) := by
    rw [← B.i.ker.sectionMk_sheafι_app (U := U_V)
      (φ.app U_V (a.pullbackSectionsLE A.i.ker.sheaf U_U U_V hU_le
        (A.i.ker.sectionMk (eAU.symm x.1) (aP.2.choose x))))]
    rw [B.i.ker.sectionMk_inj]
    have h1 := congrArg (fun ψ => ψ.app U_V
      (a.pullbackSectionsLE A.i.ker.sheaf U_U U_V hU_le
        (A.i.ker.sectionMk (eAU.symm x.1) (aP.2.choose x)))) hφ_sheafι
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
    rw [h1, Scheme.Hom.pullbackSectionsLE_naturality, A.i.ker.sheafι_app_sectionMk]
    erw [pullbackObjUnitIso_pullbackSectionsLE]
    exact hring
  have hsq := pullback_square_pullbackSectionsLE (v := V.source) sq.w
    A.i.ker.sheaf B.i.ker.sheaf φ U_U U_V hU_le hV_le hW_le
    (A.i.ker.sectionMk (eAU.symm x.1) (aP.2.choose x))
  rw [hφ_sec] at hsq
  have hcancel :
      (pullback (V.source ≫ k)).map A.i.conormalObjIsoPullbackKer.inv ≫
        (pullbackComp V.source k).inv.app A.i.conormal.obj ≫
        (pullback V.source).map (restrictedConormalIso sq).hom =
      ((pullbackComp V.source k).inv.app ((pullback A.i).obj A.i.ker.sheaf) ≫
        (pullback V.source).map ((pullbackComp k A.i).hom.app A.i.ker.sheaf ≫
          (pullbackCongr sq.w).hom.app A.i.ker.sheaf ≫
          (pullbackComp B.i a).inv.app A.i.ker.sheaf ≫ (pullback B.i).map φ)) ≫
        (pullback V.source).map B.i.conormalObjIsoPullbackKer.inv := by
    have hnat := (pullbackComp V.source k).inv.naturality A.i.conormalObjIsoPullbackKer.inv
    rw [← Category.assoc, hnat, Category.assoc]
    change (pullbackComp V.source k).inv.app ((pullback A.i).obj A.i.ker.sheaf) ≫
      (pullback V.source).map ((pullback k).map A.i.conormalObjIsoPullbackKer.inv) ≫
      (pullback V.source).map (restrictedConormalIso sq).hom = _
    rw [← (pullback V.source).map_comp, restrictedConormalIso_eq]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc,
      ← (pullback k).map_comp_assoc, Iso.inv_hom_id, (pullback k).map_id, Category.id_comp,
      (pullback V.source).map_comp]
    rfl
  have hspec := aQ.2.choose_spec.exists.choose_spec x
  have hstep := congrArg (fun ψ => ψ.app ⊤ (((pullbackComp (V.source ≫ k) A.i).inv.app A.i.ker.sheaf).app ⊤
    (((V.source ≫ k) ≫ A.i).pullbackSectionsLE A.i.ker.sheaf U_U ⊤ hW_le
      (A.i.ker.sectionMk (eAU.symm x.1) (aP.2.choose x))))) hcancel
  have hstep' : (((pullback V.source).map (restrictedConormalIso sq).hom).app ⊤)
      ((((pullbackComp V.source k).inv.app A.i.conormal.obj).app ⊤)
        ((((pullback (V.source ≫ k)).map A.i.conormalObjIsoPullbackKer.inv).app ⊤)
          (((pullbackComp (V.source ≫ k) A.i).inv.app A.i.ker.sheaf).app ⊤
            (((V.source ≫ k) ≫ A.i).pullbackSectionsLE A.i.ker.sheaf U_U ⊤ hW_le
              (A.i.ker.sectionMk (eAU.symm x.1) (aP.2.choose x)))))) =
      (((pullback V.source).map B.i.conormalObjIsoPullbackKer.inv).app ⊤)
        (((pullbackComp V.source B.i).inv.app B.i.ker.sheaf).app ⊤
          ((V.source ≫ B.i).pullbackSectionsLE B.i.ker.sheaf U_V ⊤ hV_le
            (B.i.ker.sectionMk (eAV.symm x.1) (aQ.2.choose x)))) := by
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hstep
    exact hstep.trans (congrArg (((pullback V.source).map B.i.conormalObjIsoPullbackKer.inv).app ⊤) hsq)
  simp only [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply] at hstep' hspec
  exact (congrArg (aQ.2.choose_spec.exists.choose.hom.app ⊤) hstep').trans hspec

end HodgeAtoms

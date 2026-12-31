module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.restrictedChartData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.nodalFrame.smooth.restrictedChartFactors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.hom_ext_of_pullback_eq_on_cover
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackExteriorPowerComparison)
open TauCeti.AlgebraicGeometry (PrestableFamily)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

local notation "lineEq[" A "]" =>
  localDeterminantLine_eq (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

local notation "identify[" A "]" =>
  affineLocalDeterminantIdentification (LCICurveChart.p A) (LCICurveChart.i A)
    (LCICurveChart.d A) (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

set_option backward.isDefEq.respectTransparency.types false in
/-- The affine orientation comparison from a presentation `U` to itself along the identity chart
map with the identity lift equals the pullback congruence transport. -/
private lemma openRestriction_self_transport
    {S C : Scheme.{u}} {f : C ⟶ S} (X : LCICurveChart f)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation X (B := K) base)
    (h : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ U.source = U.source) :
    affCompTheta U U (𝟙 X.W) (h.trans (Category.comp_id U.source).symm)
      (Algebra.Extension.Hom.id U.extension) = (pullbackCongr h).app Line[X] := by
  let h' := h.trans (Category.comp_id U.source).symm
  let e := affCompTheta U U (𝟙 X.W) h' (Algebra.Extension.Hom.id U.extension)
  have hcomp := affCompTheta_comp U U U (𝟙 X.W) (𝟙 X.W) h' h'
    (by rw [Category.id_comp]; exact h') (Category.id_comp _) (Category.id_comp _)
    (Algebra.Extension.Hom.id U.extension) (Algebra.Extension.Hom.id U.extension)
  have heq := affCompTheta_irrel_r' U U (𝟙 X.W ≫ 𝟙 X.W) (𝟙 X.W)
    (by rw [Category.id_comp]; exact h') h' (Algebra.Extension.Hom.id U.extension)
  let ii := Algebra.Extension.Hom.id U.extension
  have hL := affCompTheta_lift_indep U U (𝟙 X.W ≫ 𝟙 X.W)
    (by rw [Category.id_comp]; exact h') ii (ii.comp ii)
  have hid {X₁ X₂ : Scheme.{u}} {a b : X₁ ⟶ X₂} (q : a = b) (M : X₂.Modules) :
      (pullbackCongr q.symm).app M = ((pullbackCongr q).app M).symm := by
    subst b
    rfl
  have cancel {X₁ Y₁ : (Spec (CommRingCat.of K)).Modules} (i j : X₁ ≅ Y₁)
      (hij : i = i ≪≫ j.symm ≪≫ i) : i = j := by
    have hh := congrArg (fun u => j ≪≫ i.symm ≪≫ u) hij
    simp only [Iso.symm_self_id, Iso.trans_refl, Iso.symm_self_id_assoc,
      Iso.self_symm_id_assoc] at hh
    exact hh.symm
  have hmid := congrArg (fun j => e ≪≫ j ≪≫ e) (hid h Line[X])
  exact cancel e ((pullbackCongr h).app Line[X])
    (heq.symm.trans (hL.trans (hcomp.trans hmid)))

set_option backward.isDefEq.respectTransparency.types false in
/-- Exterior-power coherence triangle for a pullback composition `v ≫ k` with an isomorphism `t`. -/
private lemma openRestriction_ext_triangle {X W W' : Scheme.{u}} (v : X ⟶ W') (k : W' ⟶ W)
    (n : ℕ) {E : W.Modules} {E' : W'.Modules} {M N : X.Modules}
    (t : (pullback k).obj E ≅ E') (a0 : (pullback (v ≫ k)).obj E ≅ M) (b0 : (pullback v).obj E' ≅ M)
    (h : a0 = ((pullbackComp v k).app E).symm ≪≫ (pullback v).mapIso t ≪≫ b0)
    (u : (SheafOfModules.exteriorPower X.sheaf n).obj M ≅ N) :
    asIso ((pullbackExteriorPowerComparison (v ≫ k) n).app E) ≪≫
        (SheafOfModules.exteriorPower X.sheaf n).mapIso a0 ≪≫ u =
      (((pullbackComp v k).app ((SheafOfModules.exteriorPower W.sheaf n).obj E)).symm ≪≫
        (pullback v).mapIso (asIso ((pullbackExteriorPowerComparison k n).app E) ≪≫
          (SheafOfModules.exteriorPower W'.sheaf n).mapIso t)) ≪≫
        asIso ((pullbackExteriorPowerComparison v n).app E') ≪≫
          (SheafOfModules.exteriorPower X.sheaf n).mapIso b0 ≪≫ u := by
  have hn := (pullbackExteriorPowerComparison v n).naturality t.hom
  subst a0
  apply Iso.ext
  let F := SheafOfModules.exteriorPower X.sheaf n
  let G := SheafOfModules.exteriorPower W'.sheaf n
  change (pullbackExteriorPowerComparison (v ≫ k) n).app E ≫
      (F.map ((pullbackComp v k).inv.app E ≫ (pullback v).map t.hom ≫ b0.hom) ≫ u.hom) =
    ((pullbackComp v k).inv.app ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
      (pullback v).map ((pullbackExteriorPowerComparison k n).app E ≫ G.map t.hom)) ≫
      (pullbackExteriorPowerComparison v n).app E' ≫ F.map b0.hom ≫ u.hom
  rw [F.map_comp, F.map_comp, (pullback v).map_comp]
  erw [Category.assoc (F.map ((pullbackComp v k).inv.app E)) _ u.hom,
    Category.assoc (F.map ((pullback v).map t.hom)) _ u.hom]
  simp only [Category.assoc]
  erw [reassoc_of% TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp v k n E,
    reassoc_of% hn]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Determinant identification triangle along a pullback composition `v ≫ k`. -/
private lemma openRestriction_det_triangle {S C X : Scheme.{u}} {f : C ⟶ S}
    (A B : LCICurveChart f) (v : X ⟶ B.W) (k : B.W ⟶ A.W) [Flat v] [Flat k] :
    let D (T : LCICurveChart f) := (SheafOfModules.exteriorPower T.W.sheaf T.d).obj
      ((pullback T.i).obj (relativeDifferentialSheaf T.p))
    let N (T : LCICurveChart f) := (SheafOfModules.exteriorPower T.W.sheaf (T.d - 1)).obj
      (@Scheme.Hom.conormal _ _ T.i (@IsImmersion.instOfIsClosedImmersion _ _ _ T.regular.1)).obj
    ∀ [(D A).IsQuasicoherent] [(D B).IsQuasicoherent]
    [(N A).IsFinitePresentation] [(N B).IsFinitePresentation]
    (θ : (pullback k).obj Line[A] ≅ Line[B])
    (d : (pullback k).obj (D A) ≅ (D B)) (n : (pullback k).obj (N A) ≅ (N B))
    (_hθ : θ ≪≫ eqToIso lineEq[B] = identify[A] k (D B) (N B) d n)
    {M L : X.Modules} (a : (pullback (v ≫ k)).obj (D A) ≅ M)
    (b : (pullback (v ≫ k)).obj (N A) ≅ L)
    (a' : (pullback v).obj (D B) ≅ M) (b' : (pullback v).obj (N B) ≅ L)
    (_ha : a = (((pullbackComp v k).app (D A)).symm ≪≫ (pullback v).mapIso d) ≪≫ a')
    (_hb : b = (((pullbackComp v k).app (N A)).symm ≪≫ (pullback v).mapIso n) ≪≫ b'),
    identify[A] (v ≫ k) M L a b =
      ((pullbackComp v k).app Line[A]).symm ≪≫ (pullback v).mapIso θ ≪≫
        identify[B] v M L a' b' := by
  intro D N _ _ _ _ θ d n hθ M L a b a' b' ha hb
  rw [ha, hb, affineLocalDeterminantIdentification_congr A.p A.i A.d A.smooth A.positive
    A.regular A.conormalRank (v ≫ k) ((pullback v).obj (D B)) ((pullback v).obj (N B)) M L]
  have hp := ident_pullback A.p A.i A.d A.smooth A.positive A.regular A.conormalRank
    (f := k) (ρ := v) (D B) (N B) d n
  erw [hp, ← hθ, Functor.mapIso_trans, affineLocalDeterminantIdentification_eq B.p B.i B.d
    B.smooth B.positive B.regular B.conormalRank v M L a' b']
  apply Iso.ext
  simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Iso.refl_hom, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Tilde determinant identification triangle along `v ≫ k`. -/
private lemma openRestriction_tilde_triangle {S C : Scheme.{u}} {f : C ⟶ S} (A : LCICurveChart f)
    (W : Scheme.{u}) (e : W ⟶ C) (et : Etale e) (P : Scheme.{u}) (p : P ⟶ S) (pos : 1 ≤ A.d)
    (sm : SmoothOfRelativeDimension A.d p) (i : W ⟶ P) (reg : IsRegularClosedImmersion i)
    (comm : i ≫ p = e ≫ f)
    (rank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (A.d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ reg.1)).obj).over U))
    {K : CommRingCat.{u}} (v : Spec K ⟶ W) (k : W ⟶ A.W) [Flat v] [Flat k]
    (M₀ M₁ : ModuleCat.{u} K) [Module.FinitePresentation K (M₁.exteriorPower (A.d - 1))] :
    let B : LCICurveChart f := ⟨W, e, et, P, p, A.d, pos, sm, i, reg, comm, rank⟩
    letI := A.smooth
    letI := B.smooth
    letI : Smooth B.p := SmoothOfRelativeDimension.smooth B.d B.p
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion B.i := B.regular.1
    let EP0 := (pullback A.i).obj (relativeDifferentialSheaf A.p)
    let EP1 : A.W.Modules := A.i.conormal.obj
    let EQ0 := (pullback B.i).obj (relativeDifferentialSheaf B.p)
    let EQ1 : B.W.Modules := B.i.conormal.obj
    ∀ [EP0.IsQuasicoherent] [EP1.IsQuasicoherent] [EQ0.IsQuasicoherent] [EQ1.IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf A.d).obj EP0).IsQuasicoherent]
      [((SheafOfModules.exteriorPower B.W.sheaf A.d).obj EQ0).IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj EP1).IsFinitePresentation]
      [((SheafOfModules.exteriorPower B.W.sheaf (A.d - 1)).obj EQ1).IsFinitePresentation]
      (θ : (pullback k).obj Line[A] ≅ Line[B])
      (t₀ : (pullback k).obj EP0 ≅ EQ0) (t₁ : (pullback k).obj EP1 ≅ EQ1)
      (a0 : (pullback (v ≫ k)).obj EP0 ≅ tilde M₀) (b0 : (pullback (v ≫ k)).obj EP1 ≅ tilde M₁)
      (c0 : (pullback v).obj EQ0 ≅ tilde M₀) (d0 : (pullback v).obj EQ1 ≅ tilde M₁),
    let δ := asIso ((pullbackExteriorPowerComparison k A.d).app EP0) ≪≫
      (SheafOfModules.exteriorPower B.W.sheaf A.d).mapIso t₀
    let ν := asIso ((pullbackExteriorPowerComparison k (A.d - 1)).app EP1) ≪≫
      (SheafOfModules.exteriorPower B.W.sheaf (A.d - 1)).mapIso t₁
    θ ≪≫ eqToIso lineEq[B] = identify[A] k
      ((SheafOfModules.exteriorPower B.W.sheaf A.d).obj EQ0)
      ((SheafOfModules.exteriorPower B.W.sheaf (A.d - 1)).obj EQ1) δ ν →
    a0 = ((pullbackComp v k).app EP0).symm ≪≫ (pullback v).mapIso t₀ ≪≫ c0 →
    b0 = ((pullbackComp v k).app EP1).symm ≪≫ (pullback v).mapIso t₁ ≪≫ d0 →
    affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
      (v ≫ k) M₀ M₁ a0 b0 =
      ((pullbackComp v k).app Line[A]).symm ≪≫ (pullback v).mapIso θ ≪≫
        affineLocalDeterminantTildeIso B.p B.i A.d B.regular B.positive B.conormalRank
          v M₀ M₁ c0 d0 := by
  intro B EP0 EP1 EQ0 EQ1 _ _ _ _ _ _ _ _ θ t₀ t₁ a0 b0 c0 d0 δ ν hid ha hb
  let _ := A.smooth
  let _ := B.smooth
  let _ : Smooth B.p := SmoothOfRelativeDimension.smooth B.d B.p
  rw [affineLocalDeterminantTildeIso_eq, affineLocalDeterminantTildeIso_eq]
  have h₀ := openRestriction_ext_triangle v k A.d t₀ a0 c0 ha
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso A.d M₀).symm
  have h₁ := openRestriction_ext_triangle v k (A.d - 1) t₁ b0 d0 hb
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (A.d - 1) M₁).symm
  have append {X₁ Y₁ Z₁ D₁ T₁ : (Spec K).Modules}
      {x : X₁ ≅ D₁} {y : X₁ ≅ Y₁} {z : Y₁ ≅ Z₁} {w : Z₁ ≅ D₁}
      (hx : x = y ≪≫ z ≪≫ w) (q : D₁ ≅ T₁) :
      x ≪≫ q = y ≪≫ z ≪≫ w ≪≫ q := by
    rw [hx, Iso.trans_assoc, Iso.trans_assoc]
  refine append ?_ _
  exact openRestriction_det_triangle A B v k θ δ ν hid
    (M := tilde (M₀.exteriorPower A.d))
    (L := tilde (M₁.exteriorPower (A.d - 1))) _ _ _ _ h₀ h₁

set_option backward.isDefEq.respectTransparency.types false in
/-- For an open restriction of LCI charts and an affine presentation `V` of the restricted chart,
the affine orientation comparison equals the pullback of `θ`. -/
private lemma openRestriction_affine_comparison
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
    letI := A.smooth
    letI := B.smooth
    letI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
    letI : Smooth B.p := SmoothOfRelativeDimension.smooth B.d B.p
    let ΩA := relativeDifferentialSheaf A.p
    let ΩB := relativeDifferentialSheaf B.p
    let DA := (SheafOfModules.exteriorPower A.W.sheaf A.d).obj ((pullback A.i).obj ΩA)
    let DB := (SheafOfModules.exteriorPower B.W.sheaf B.d).obj ((pullback B.i).obj ΩB)
    let NA := (SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj
    let NB := (SheafOfModules.exteriorPower B.W.sheaf (B.d - 1)).obj B.i.conormal.obj
    ∀ [DA.IsQuasicoherent],
    let t₀ : (pullback k).obj ((pullback A.i).obj ΩA) ≅ (pullback B.i).obj ΩB :=
      restrictedAmbientDiffIso A.p sq
    let t₁ : (pullback k).obj A.i.conormal.obj ≅ B.i.conormal.obj :=
      restrictedConormalIso sq
    let Φ_D : (pullback k).obj DA ≅ DB :=
      asIso ((pullbackExteriorPowerComparison k A.d).app ((pullback A.i).obj ΩA)) ≪≫
        (SheafOfModules.exteriorPower B.W.sheaf A.d).mapIso t₀
    let Φ_N : (pullback k).obj NA ≅ NB :=
      asIso ((pullbackExteriorPowerComparison k (A.d - 1)).app A.i.conormal.obj) ≪≫
        (SheafOfModules.exteriorPower B.W.sheaf (A.d - 1)).mapIso t₁
    let U : AffineLCIChartPresentation A (B := K) base :=
      ⟨V.extension, V.smooth, V.ambient ≫ a, inferInstance, V.source ≫ k, inferInstance,
        by rw [Category.assoc, V.overBase], V.cartesian.paste_horiz sq⟩
    ∀ (θ : (pullback k).obj Line[A] ≅ Line[B])
      (_hθ : θ ≪≫ eqToIso lineEq[B] = identify[A] k DB NB Φ_D Φ_N)
      (hU : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ U.source = V.source ≫ k),
      affCompTheta U V k hU (Algebra.Extension.Hom.id V.extension) =
        (pullbackCongr hU).app Line[A] ≪≫ ((pullbackComp V.source k).app Line[A]).symm ≪≫
          (pullback V.source).mapIso θ := by
  intro B ΩA ΩB DA DB NA NB hDA t₀ t₁ Φ_D Φ_N U θ hθ hU
  let _ := A.smooth
  let _ := B.smooth
  let _ : IsClosedImmersion A.i := A.regular.1
  let _ : IsClosedImmersion B.i := B.regular.1
  let _ := U.ambientOpen
  let _ := U.sourceOpen
  let _ := V.ambientOpen
  let _ := V.sourceOpen
  let hU' := hU.trans (Category.comp_id U.source).symm
  refine Eq.symm (affCompTheta_eq_of_spec U V k hU (Algebra.Extension.Hom.id V.extension) _ ?_)
  intro hRel dP dQ CP CQ ρ' αP αQ ΩP ΩQ EP0 EP1 EQ0 EQ1 hCP hCQ
    p0 p1 q0 q1 pd qd pn qn isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F pullbackTerm α β
    φ' g hg Tr t0 t1 hT mb mc hmb hmc b0 c0 hb hc hb0 hb1 hc0 hc1 hisc hhom
  let _ := hCQ.finite₁
  let _ := hCQ.projective₁
  let _ := exteriorPower.invertible_of_rankAtStalk_eq hCQ.rank₁
  let pres : Module.FinitePresentation K ((CQ.X (-1)).exteriorPower (A.d - 1)) :=
    Module.finitePresentation_of_projective K (⋀[K]^(A.d - 1) (CQ.X (-1)))
  let m₀ : tilde (ModuleCat.of K V.extension.CotangentSpace) ≅ tilde (CQ.X 0) :=
    F.mapIso (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm
  let m₁ : tilde (ModuleCat.of K V.extension.Cotangent) ≅ tilde (CQ.X (-1)) :=
    F.mapIso (HomologicalComplex.doubleXIso₀ dQ hRel).symm
  let βU := affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
    U.source (CQ.X 0) (CQ.X (-1)) (eP₀ ≪≫ m₀) (eP₁ ≪≫ m₁)
  have h0' : eP₀ = ((pullbackComp V.source k).app EP0).symm ≪≫
      (pullback V.source).mapIso t₀ ≪≫ eQ₀ :=
    openRestriction_affineFactor_ambient A W e et P a pos sm i reg comm rank k sq V
  have h1' : eP₁ = ((pullbackComp V.source k).app EP1).symm ≪≫
      (pullback V.source).mapIso t₁ ≪≫ eQ₁ :=
    openRestriction_affineFactor_conormal A W e et P a pos sm i reg comm rank k sq V
  have ht0 : eP₀ ≪≫ m₀ = ((pullbackComp V.source k).app EP0).symm ≪≫
      (pullback V.source).mapIso t₀ ≪≫ eQ₀ ≪≫ m₀ := by
    rw [h0', Iso.trans_assoc, Iso.trans_assoc]
  have ht1 : eP₁ ≪≫ m₁ = ((pullbackComp V.source k).app EP1).symm ≪≫
      (pullback V.source).mapIso t₁ ≪≫ eQ₁ ≪≫ m₁ := by
    rw [h1', Iso.trans_assoc, Iso.trans_assoc]
  have hβ : βU = ((pullbackComp V.source k).app Line[A]).symm ≪≫
      (pullback V.source).mapIso θ ≪≫ β :=
    @openRestriction_tilde_triangle S C f A W e et P (a ≫ A.p) pos sm i reg comm rank
      (CommRingCat.of K) V.source k inferInstance inferInstance (CQ.X 0) (CQ.X (-1)) pres
      p0 p1 q0 q1 pd qd pn qn θ t₀ t₁ (eP₀ ≪≫ m₀) (eP₁ ≪≫ m₁) (eQ₀ ≪≫ m₀) (eQ₁ ≪≫ m₁)
      hθ ht0 ht1
  have hself : affCompTheta U U (𝟙 A.W) hU' (Algebra.Extension.Hom.id U.extension) =
      α ≪≫ F.mapIso (affineTwoTermDetIso hCP hCQ hT b0 c0 hb0 hb1 hc0 hc1).toModuleIso ≪≫ βU.symm :=
    @affCompTheta_spec S C f A A R K K _ _ _ _ _ _ _ _ base _ U U (𝟙 A.W) hU'
      (Algebra.Extension.Hom.id U.extension) hCP hCQ p0 p1 p0 p1 pd pd pn pn φ' g hg
      Tr t0 t1 hT mb mc hmb hmc b0 c0 hb hc hb0 hb1 hc0 hc1 hisc hhom
  have finish {X₁ Y₁ Z₁ D₁ T₁ M₁ : (Spec (CommRingCat.of K)).Modules}
      (ii : X₁ ≅ Y₁) (jj : Y₁ ≅ Z₁) (tt : Z₁ ≅ D₁) (aa : X₁ ≅ T₁) (dd : T₁ ≅ M₁) (bb : D₁ ≅ M₁)
      (uu : Y₁ ≅ M₁) (hs : ii = aa ≪≫ dd ≪≫ uu.symm) (hu : uu = jj ≪≫ tt ≪≫ bb) :
      ii ≪≫ jj ≪≫ tt = aa ≪≫ dd ≪≫ bb.symm := by
    rw [hs, hu]
    simp only [Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id,
      Iso.trans_refl]
  exact finish _ _ _ _ _ _ βU ((openRestriction_self_transport A U hU).symm.trans hself) hβ

set_option backward.isDefEq.respectTransparency.types false in
private lemma openRestriction_transition_eq_of_ident
    {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f] (A B : LCICurveChart f)
    (k : B.W ⟶ A.W) [IsOpenImmersion k] (hk : k ≫ A.e = B.e)
    (θ : (pullback k).obj Line[A] ≅ Line[B])
    (haff_all : ∀ {R L : Type u} [CommRing R] [CommRing L] [Algebra R L]
      {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
      (V : AffineLCIChartPresentation B (B := L) base),
      ∃ (U : AffineLCIChartPresentation A (B := L) base)
        (hU : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ U.source = V.source ≫ k)
        (φ : Algebra.Extension.Hom U.extension V.extension),
        affCompTheta U V k hU φ =
          (pullbackCongr hU).app Line[A] ≪≫ ((pullbackComp V.source k).app Line[A]).symm ≪≫
            (pullback V.source).mapIso θ) :
    Exists.choose (ExistsUnique.exists (local_orientation_comparison_exists f A B k hk)) = θ := by
  let tr := Exists.choose (ExistsUnique.exists (local_orientation_comparison_exists f A B k hk))
  have htr_norm : IsNormalizedLCIChartComparison k hk tr :=
    (local_orientation_comparison_exists f A B k hk).exists.choose_spec
  apply Iso.ext
  apply hom_ext_of_pullback_eq_on_cover
  intro x
  obtain ⟨z⟩ := chartComparisonAffineLocalData_cover f A B k hk x
  let _ := z.commRingR
  let _ := z.commRingL
  let _ := z.algebraRL
  let _ := z.baseOpen
  let V := z.V
  let _ := V.ambientOpen
  let _ := V.sourceOpen
  refine ⟨Spec (CommRingCat.of z.L), V.source, V.sourceOpen, z.point_mem_source, ?_⟩
  obtain ⟨U, hU, φ, haff⟩ := haff_all V
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap z.L z.L))
  have hρ : ρ = 𝟙 _ := Spec.map_id _
  have hV : ρ ≫ V.source = V.source := by rw [hρ, Category.id_comp]
  let hv := Category.comp_id V.source
  let hUV : ρ ≫ U.source = V.source ≫ (𝟙 B.W ≫ k) := by rw [Category.id_comp]; exact hU
  let hVV := hV.trans hv.symm
  let φV := Algebra.Extension.Hom.id V.extension
  rw [IsNormalizedLCIChartComparison_eq] at htr_norm
  have htr := htr_norm U V B V (𝟙 B.W) (Category.id_comp _) hv hU φ φV
  have hcomp :
      (pullbackCongr hU).app Line[A] ≪≫ ((pullbackComp V.source k).app Line[A]).symm ≪≫
          (pullback V.source).mapIso tr =
        affCompTheta U V (𝟙 B.W ≫ k) hUV φ ≪≫ (affCompTheta V V (𝟙 B.W) hVV φV).symm ≪≫
          (pullbackCongr hV).app Line[B] := by
    rw [← inline_choose_eq_affCompTheta U V (𝟙 B.W ≫ k) hUV φ,
      ← inline_choose_eq_affCompTheta V V (𝟙 B.W) hVV φV]
    exact htr
  have finish {X₁ Y₁ Z₁ D₁ E₁ : (Spec (CommRingCat.of z.L)).Modules}
      {u : X₁ ≅ Y₁} {w : Y₁ ≅ Z₁} {t₁ t₂ : Z₁ ≅ D₁} {c₁ : X₁ ≅ D₁} {c₂ : E₁ ≅ D₁}
      (h1 : u ≪≫ w ≪≫ t₁ = c₁ ≪≫ c₂.symm ≪≫ c₂)
      (h2 : c₁ = u ≪≫ w ≪≫ t₂) : t₁.hom = t₂.hom := by
    rw [h2, Iso.symm_self_id, Iso.trans_refl] at h1
    have hh := congrArg Iso.hom h1
    simp only [Iso.trans_hom] at hh
    exact (cancel_epi w.hom).mp ((cancel_epi u.hom).mp hh)
  rw [affCompTheta_irrel_r' U V _ k hUV hU, openRestriction_self_transport B V hV] at hcomp
  exact finish hcomp haff

set_option backward.isDefEq.respectTransparency.types false in
/-- The normalized LCI chart comparison along an open restriction `(k, a)` of charts equals the
local determinant identification induced by `restrictedAmbientDiffIso` and `restrictedConormalIso`. -/
theorem openRestriction_transition_eq
    {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f] (A : LCICurveChart f)
    (W : Scheme.{u}) (e : W ⟶ C) (et : Etale e) (P : Scheme.{u}) (a : P ⟶ A.P)
    [IsOpenImmersion a] (pos : 1 ≤ A.d) (sm : SmoothOfRelativeDimension A.d (a ≫ A.p))
    (i : W ⟶ P) (reg : IsRegularClosedImmersion i) (comm : i ≫ (a ≫ A.p) = e ≫ f)
    (rank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (A.d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ reg.1)).obj).over U))
    (k : W ⟶ A.W) [IsOpenImmersion k] (hk : k ≫ A.e = e) (sq : IsPullback k i A.i a) :
    let B : LCICurveChart f := ⟨W, e, et, P, a ≫ A.p, A.d, pos, sm, i, reg, comm, rank⟩
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion B.i := B.regular.1
    letI := A.smooth
    letI := B.smooth
    letI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
    letI : Smooth B.p := SmoothOfRelativeDimension.smooth B.d B.p
    let ΩA := relativeDifferentialSheaf A.p
    let ΩB := relativeDifferentialSheaf B.p
    let DA := (SheafOfModules.exteriorPower A.W.sheaf A.d).obj ((pullback A.i).obj ΩA)
    let DB := (SheafOfModules.exteriorPower B.W.sheaf B.d).obj ((pullback B.i).obj ΩB)
    let NA := (SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj
    let NB := (SheafOfModules.exteriorPower B.W.sheaf (B.d - 1)).obj B.i.conormal.obj
    ∀ [DA.IsQuasicoherent],
    let t₀ : (pullback k).obj ((pullback A.i).obj ΩA) ≅ (pullback B.i).obj ΩB :=
      restrictedAmbientDiffIso A.p sq
    let t₁ : (pullback k).obj A.i.conormal.obj ≅ B.i.conormal.obj :=
      restrictedConormalIso sq
    let Φ_D : (pullback k).obj DA ≅ DB :=
      asIso ((pullbackExteriorPowerComparison k A.d).app ((pullback A.i).obj ΩA)) ≪≫
        (SheafOfModules.exteriorPower B.W.sheaf A.d).mapIso t₀
    let Φ_N : (pullback k).obj NA ≅ NB :=
      asIso ((pullbackExteriorPowerComparison k (A.d - 1)).app A.i.conormal.obj) ≪≫
        (SheafOfModules.exteriorPower B.W.sheaf (A.d - 1)).mapIso t₁
    Exists.choose (ExistsUnique.exists (local_orientation_comparison_exists f A B k hk)) =
      identify[A] k DB NB Φ_D Φ_N ≪≫ (eqToIso lineEq[B]).symm := by
  intro B ΩA ΩB DA DB NA NB hDA t₀ t₁ Φ_D Φ_N
  let θ : (pullback k).obj Line[A] ≅ Line[B] :=
    identify[A] k DB NB Φ_D Φ_N ≪≫ (eqToIso lineEq[B]).symm
  have hθ : θ ≪≫ eqToIso lineEq[B] = identify[A] k DB NB Φ_D Φ_N := by
    have hcancel {X₁ Y₁ Z₁ : B.W.Modules} (u : X₁ ≅ Z₁) (w : Y₁ ≅ Z₁) :
        (u ≪≫ w.symm) ≪≫ w = u := by
      rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
    exact hcancel _ _
  refine openRestriction_transition_eq_of_ident f A B k hk θ ?_
  intro R L _ _ _ base _ V
  let _ := V.ambientOpen
  let _ := V.sourceOpen
  let U : AffineLCIChartPresentation A (B := L) base :=
    ⟨V.extension, V.smooth, V.ambient ≫ a, inferInstance, V.source ≫ k, inferInstance,
      by rw [Category.assoc, V.overBase], V.cartesian.paste_horiz sq⟩
  have hU : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ U.source = V.source ≫ k := by
    have hρ : Spec.map (CommRingCat.ofHom (algebraMap L L)) = 𝟙 _ := Spec.map_id _
    rw [hρ]; exact Category.id_comp U.source
  exact ⟨U, hU, Algebra.Extension.Hom.id V.extension,
    openRestriction_affine_comparison A W e et P a pos sm i reg comm rank k sq V θ hθ hU⟩

end HodgeAtoms

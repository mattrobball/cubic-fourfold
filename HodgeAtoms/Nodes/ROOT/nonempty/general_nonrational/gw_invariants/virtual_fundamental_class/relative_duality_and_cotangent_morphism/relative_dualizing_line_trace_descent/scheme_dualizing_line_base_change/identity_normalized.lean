module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.comparison_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.comparison_normalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.normalized_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.hom_ext_of_pullback_eq_on_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_tilde_pullback_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data_cover
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (PrestableFamily)

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)
local notation "Transition[" f ", " A ", " D ", " r ", " hr "]" =>
  Exists.choose (ExistsUnique.exists (local_orientation_comparison_exists f A D r hr))

open Scheme.Modules
open scoped MonoidalCategory TensorProduct

set_option backward.isDefEq.respectTransparency.types false in
/-- At the identity extension the affine test reduces to the ordinary
pullback triangle for the chosen chart term. -/
private lemma identity_term_triangle {K : Type u} [CommRing K] {W W' : Scheme.{u}}
    (v : Spec (CommRingCat.of K) ⟶ W') (k : W' ⟶ W)
    (w : Spec (CommRingCat.of K) ⟶ W) (hw : w = v ≫ k)
    {E : W.Modules} {E' : W'.Modules} {M M' : ModuleCat.{u} K}
    (t : (pullback k).obj E ≅ E') (a : (pullback w).obj E ≅ tilde M)
    (b : (pullback v).obj E' ≅ tilde M') (e : M = M')
    (h : v ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ w)
    (m : K ⊗[K] M →ₗ[K] M')
    (hm : ModuleCat.ofHom m = (TensorProduct.lid K M).toModuleIso.hom ≫ eqToHom e) :
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap K K))
    let check {D : W.Modules} {D' : W'.Modules} {N N' : ModuleCat.{u} K}
        (u : (pullback k).obj D ≅ D')
        (α : (pullback w).obj D ≅ tilde N)
        (β : (pullback v).obj D' ≅ tilde N') (l : K ⊗[K] N →ₗ[K] N') : Prop :=
      ((pullback v).mapIso u ≪≫ β).hom =
        ((pullbackComp v k).app D ≪≫ (pullbackCongr h).app D ≪≫
          ((pullbackComp ρ w).app D).symm ≪≫ (pullback ρ).mapIso α ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap K K))).app N ≪≫
          (tilde.functor (.of K)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := K) N)).hom ≫
        (tilde.functor (.of K)).map (ModuleCat.ofHom l)
    check t a b m →
      a ≪≫ eqToIso (congrArg (tilde.functor (.of K)).obj e) =
        eqToIso (congrArg (fun g => (pullback g).obj E) hw) ≪≫
          ((pullbackComp v k).app E).symm ≪≫ (pullback v).mapIso t ≪≫ b := by
  subst w
  subst M'
  intro ρ check ht
  refine (Iso.trans_refl a).trans (Eq.trans ?_ (Iso.refl_trans _).symm)
  rw [eqToHom_refl, Category.comp_id] at hm
  let F := tilde.functor (CommRingCat.of K)
  let V := F.mapIso (TensorProduct.lid K M).toModuleIso
  have combine {X Y Z D T : (Spec (CommRingCat.of K)).Modules} (c : X ≅ Y) (p : Y ≅ Z)
      (a : Y ≅ D) (b : X ≅ D) (j : Z ≅ T) (v : T ≅ D) (m : T ⟶ D)
      (hj : j = p.symm ≪≫ a ≪≫ v.symm)
      (hm : m = v.hom) (ht : b.hom = (c ≪≫ p ≪≫ j).hom ≫ m) :
      a = c.symm ≪≫ b := by
    have eq : b = c ≪≫ a := by
      apply Iso.ext
      rw [ht, hj, hm, Iso.self_symm_id_assoc]
      simp only [Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
    rw [eq, Iso.symm_self_id_assoc]
  exact combine ((pullbackComp v k).app E) ((pullbackCongr h).app E) a
    ((pullback v).mapIso t ≪≫ b) _ V _
    (affineTildePullbackTerm (v ≫ k) a h) (congrArg F.map hm) ht

set_option backward.isDefEq.respectTransparency.types false in
/-- Exterior powers preserve a triangle of term identifications over a composite. -/
private lemma identity_exterior_triangle {X W W' : Scheme.{u}} (v : X ⟶ W') (k : W' ⟶ W)
    (n : ℕ) {E : W.Modules} {E' : W'.Modules} {M N : X.Modules}
    (t : (pullback k).obj E ≅ E') (a : (pullback (v ≫ k)).obj E ≅ M)
    (b : (pullback v).obj E' ≅ M)
    (h : a = ((pullbackComp v k).app E).symm ≪≫ (pullback v).mapIso t ≪≫ b)
    (u : (SheafOfModules.exteriorPower X.sheaf n).obj M ≅ N) :
    asIso ((pullbackExteriorPowerComparison (v ≫ k) n).app E) ≪≫
        (SheafOfModules.exteriorPower X.sheaf n).mapIso a ≪≫ u =
      (((pullbackComp v k).app ((SheafOfModules.exteriorPower W.sheaf n).obj E)).symm ≪≫
        (pullback v).mapIso (asIso ((pullbackExteriorPowerComparison k n).app E) ≪≫
          (SheafOfModules.exteriorPower W'.sheaf n).mapIso t)) ≪≫
        asIso ((pullbackExteriorPowerComparison v n).app E') ≪≫
          (SheafOfModules.exteriorPower X.sheaf n).mapIso b ≪≫ u := by
  have hn : (pullback v).map ((SheafOfModules.exteriorPower W'.sheaf n).map t.hom) ≫
      (pullbackExteriorPowerComparison v n).app E' =
      (pullbackExteriorPowerComparison v n).app ((pullback k).obj E) ≫
        (SheafOfModules.exteriorPower X.sheaf n).map ((pullback v).map t.hom) :=
    (pullbackExteriorPowerComparison v n).naturality t.hom
  subst a
  apply Iso.ext
  let F := SheafOfModules.exteriorPower X.sheaf n
  let G := SheafOfModules.exteriorPower W'.sheaf n
  change (pullbackExteriorPowerComparison (v ≫ k) n).app E ≫
      (F.map ((pullbackComp v k).inv.app E ≫ (pullback v).map t.hom ≫ b.hom) ≫ u.hom) =
    ((pullbackComp v k).inv.app ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
      (pullback v).map ((pullbackExteriorPowerComparison k n).app E ≫ G.map t.hom)) ≫
      (pullbackExteriorPowerComparison v n).app E' ≫ F.map b.hom ≫ u.hom
  rw [F.map_comp, F.map_comp, (pullback v).map_comp]
  erw [Category.assoc (F.map ((pullbackComp v k).inv.app E)) _ u.hom,
    Category.assoc (F.map ((pullback v).map t.hom)) _ u.hom]
  simp only [Category.assoc]
  erw [reassoc_of% TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp v k n E,
    reassoc_of% hn]
  rfl

local notation "lineEq[" A "]" =>
  localDeterminantLine_eq (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)
local notation "identify[" A "]" =>
  affineLocalDeterminantIdentification (LCICurveChart.p A) (LCICurveChart.i A)
    (LCICurveChart.d A) (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

set_option backward.isDefEq.respectTransparency.types false in
/-- The determinant triangle follows from the two exterior-power triangles
by compatibility of the local determinant identification with pullback. -/
private lemma identity_determinant_triangle {S C X : Scheme.{u}} {f : C ⟶ S}
    (A B : LCICurveChart f) (v : X ⟶ B.W) (k : B.W ⟶ A.W) [Flat v] [Flat k] :
    let Ω {P : Scheme.{u}} (p : P ⟶ S) : P.Modules :=
      let α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let D (T : LCICurveChart f) := (SheafOfModules.exteriorPower T.W.sheaf T.d).obj
      ((pullback T.i).obj (Ω T.p))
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
  intro Ω D N _ _ _ _ θ d n hθ M L a b a' b' ha hb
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
/-- The comparison from a presentation to itself is the identity transport.
Apply the composition law to two copies of the identity lift and cancel. -/
private lemma affCompTheta_self_transport {S C : Scheme.{u}} {f : C ⟶ S} {A : LCICurveChart f}
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (h : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ U.source = U.source) :
    affCompTheta U U (𝟙 A.W) (h.trans (Category.comp_id U.source).symm)
      (Algebra.Extension.Hom.id U.extension) = (pullbackCongr h).app Line[A] := by
  let h' := h.trans (Category.comp_id U.source).symm
  let e := affCompTheta U U (𝟙 A.W) h' (Algebra.Extension.Hom.id U.extension)
  have hcomp := affCompTheta_comp U U U (𝟙 A.W) (𝟙 A.W) h' h'
    (by rw [Category.id_comp]; exact h') (Category.id_comp _) (Category.id_comp _)
    (Algebra.Extension.Hom.id U.extension) (Algebra.Extension.Hom.id U.extension)
  have heq := affCompTheta_irrel_r' U U (𝟙 A.W ≫ 𝟙 A.W) (𝟙 A.W)
    (by rw [Category.id_comp]; exact h') h' (Algebra.Extension.Hom.id U.extension)
  let i := Algebra.Extension.Hom.id U.extension
  have hL := affCompTheta_lift_indep U U (𝟙 A.W ≫ 𝟙 A.W)
    (by rw [Category.id_comp]; exact h') i (i.comp i)
  have hid {X Y : Scheme.{u}} {a b : X ⟶ Y} (q : a = b) (M : Y.Modules) :
      (pullbackCongr q.symm).app M = ((pullbackCongr q).app M).symm := by
    subst b
    rfl
  have cancel {X Y : (Spec (CommRingCat.of K)).Modules} (i j : X ≅ Y)
      (hij : i = i ≪≫ j.symm ≪≫ i) : i = j := by
    have hh := congrArg (fun u => j ≪≫ i.symm ≪≫ u) hij
    simp only [Iso.symm_self_id, Iso.trans_refl, Iso.symm_self_id_assoc,
      Iso.self_symm_id_assoc] at hh
    exact hh.symm
  have hmid := congrArg (fun j => e ≪≫ j ≪≫ e) (hid h Line[A])
  exact cancel e ((pullbackCongr h).app Line[A])
    (heq.symm.trans (hL.trans (hcomp.trans hmid)))

set_option backward.isDefEq.respectTransparency.types false in
/-- For a Cartesian change of charts over the identity the two term
comparisons commute with the affine identifications, and their determinant
identifies the given normalized map with the local determinant comparison. -/
private lemma identity_affine_factors
    {S C : Scheme.{u}} {f : C ⟶ S} (A B : LCICurveChart f)
    (k : B.W ⟶ A.W) (l : B.P ⟶ A.P) [IsIso k] [IsIso l]
    (hd : A.d = B.d) (hl : IsPullback l B.p A.p (𝟙 S)) (hi : IsPullback k B.i A.i l)
    (θ : (pullback k).obj Line[A] ≅ Line[B]) (hθ : IsNormalizedLCIBaseChange (𝟙 S) k l hd θ)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (V : AffineLCIChartPresentation B (B := K) base) :
    letI := V.ambientOpen
    letI := V.sourceOpen
    let U : AffineLCIChartPresentation A (B := K) base :=
      ⟨V.extension, V.smooth, V.ambient ≫ l, inferInstance, V.source ≫ k, inferInstance,
        by rw [Category.assoc, hl.w, Category.comp_id, V.overBase], V.cartesian.paste_horiz hi⟩
    let Ω {P : Scheme.{u}} (p : P ⟶ S) : P.Modules :=
      let α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    letI : IsClosedImmersion A.i := A.regular.1
    letI : IsClosedImmersion B.i := B.regular.1
    letI := U.ambientOpen
    let EP0 := (pullback A.i).obj (Ω A.p)
    let EP1 : A.W.Modules := A.i.conormal.obj
    let EQ0 := (pullback B.i).obj (Ω B.p)
    let EQ1 : B.W.Modules := B.i.conormal.obj
    let a := affineChartCotangentFactors A.p base U.extension U.ambient U.source U.overBase U.cartesian
    let b := affineChartCotangentFactors B.p base V.extension V.ambient V.source V.overBase V.cartesian
    ∀ [EP0.IsQuasicoherent] [EP1.IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf A.d).obj EP0).IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj EP1).IsFinitePresentation]
      (_h : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ U.source = V.source ≫ k),
    ∃ (t₀ : (pullback k).obj EP0 ≅ EQ0) (t₁ : (pullback k).obj EP1 ≅ EQ1),
      a.1.exists.choose = ((pullbackComp V.source k).app EP0).symm ≪≫
        (pullback V.source).mapIso t₀ ≪≫ b.1.exists.choose ∧
      a.2.choose_spec.exists.choose = ((pullbackComp V.source k).app EP1).symm ≪≫
        (pullback V.source).mapIso t₁ ≪≫ b.2.choose_spec.exists.choose ∧
      θ ≪≫ eqToIso lineEq[B] = identify[A] k
        ((SheafOfModules.exteriorPower B.W.sheaf B.d).obj EQ0)
        ((SheafOfModules.exteriorPower B.W.sheaf (B.d - 1)).obj EQ1)
        (asIso ((pullbackExteriorPowerComparison k A.d).app EP0) ≪≫
          (SheafOfModules.exteriorPower B.W.sheaf A.d).mapIso t₀ ≪≫
          eqToIso (congrArg (fun n => (SheafOfModules.exteriorPower B.W.sheaf n).obj EQ0) hd))
        (asIso ((pullbackExteriorPowerComparison k (A.d - 1)).app EP1) ≪≫
          (SheafOfModules.exteriorPower B.W.sheaf (A.d - 1)).mapIso t₁ ≪≫
          eqToIso (congrArg (fun n => (SheafOfModules.exteriorPower B.W.sheaf (n - 1)).obj EQ1) hd)) := by
  intro U Ω EP0 EP1 EQ0 EQ1 a b _ _ _ _ h
  let _ := A.smooth
  let _ := B.smooth
  let _ : IsClosedImmersion A.i := A.regular.1
  let _ : IsClosedImmersion B.i := B.regular.1
  let _ := U.ambientOpen
  let _ := U.sourceOpen
  let _ := V.ambientOpen
  let _ := V.sourceOpen
  rw [isNormalizedLCIBaseChange_iff] at hθ
  obtain ⟨t₀, t₁, hn, hq, hdet, htest⟩ := hθ
  have ht := htest U V (Algebra.Extension.Hom.id V.extension)
    (by rw [Algebra.algebraMap_self]; change base ≫ 𝟙 S = Spec.map (𝟙 (CommRingCat.of R)) ≫ base; simp)
    (by rw [Algebra.Extension.Hom.id_toRingHom]
        change V.ambient ≫ l = Spec.map (𝟙 (CommRingCat.of V.extension.Ring)) ≫ (V.ambient ≫ l)
        simp) h.symm
  refine ⟨t₀, t₁, ?_, ?_, ?_⟩
  · refine (Iso.trans_refl _).symm.trans ((identity_term_triangle
      (M := ModuleCat.of K U.extension.CotangentSpace)
      (M' := ModuleCat.of K V.extension.CotangentSpace)
      V.source k U.source rfl t₀ a.1.exists.choose b.1.exists.choose rfl h.symm
      ((Algebra.Extension.CotangentSpace.map (Algebra.Extension.Hom.id V.extension)).liftBaseChange K)
      ?_ ht.1).trans (Iso.refl_trans _))
    rw [eqToHom_refl, Category.comp_id, Algebra.Extension.CotangentSpace.map_id]
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  · refine (Iso.trans_refl _).symm.trans ((identity_term_triangle
      (M := ModuleCat.of K U.extension.Cotangent)
      (M' := ModuleCat.of K V.extension.Cotangent)
      V.source k U.source rfl t₁ a.2.choose_spec.exists.choose b.2.choose_spec.exists.choose rfl h.symm
      ((Algebra.Extension.Cotangent.map (Algebra.Extension.Hom.id V.extension)).liftBaseChange K)
      ?_ ht.2).trans (Iso.refl_trans _))
    rw [eqToHom_refl, Category.comp_id, Algebra.Extension.Cotangent.map_id]
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  · rw [affineLocalDeterminantIdentification_eq A.p A.i A.d A.smooth A.positive A.regular
      A.conormalRank k _ _]
    apply Iso.ext
    apply (cancel_epi ((pullback k).map (eqToHom lineEq[A].symm))).mp
    dsimp only at hdet
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, asIso_hom,
      MonoidalCategory.tensorIso_hom]
    erw [← (pullback k).map_comp_assoc (eqToHom lineEq[A].symm) (eqToHom lineEq[A]),
      eqToHom_trans, eqToHom_refl, (pullback k).map_id, Category.id_comp]
    exact hdet

set_option backward.isDefEq.respectTransparency.types false in
/-- With a common module presentation for each term, the two affine
determinant identifications intertwine the chart isomorphism. -/
private lemma identity_tilde_triangle {S C : Scheme.{u}} {f : C ⟶ S}
    (A : LCICurveChart f) (W : Scheme.{u}) (e : W ⟶ C) (et : Etale e)
    (P : Scheme.{u}) (p : P ⟶ S) (pos : 1 ≤ A.d) (sm : SmoothOfRelativeDimension A.d p)
    (i : W ⟶ P) (reg : IsRegularClosedImmersion i) (comm : i ≫ p = e ≫ f)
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
    let Ω {P : Scheme.{u}} (p : P ⟶ S) : P.Modules :=
      let α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let EP0 := (pullback A.i).obj (Ω A.p)
    let EP1 : A.W.Modules := A.i.conormal.obj
    let EQ0 := (pullback B.i).obj (Ω B.p)
    let EQ1 : B.W.Modules := B.i.conormal.obj
    ∀ [EP0.IsQuasicoherent] [EP1.IsQuasicoherent] [EQ0.IsQuasicoherent] [EQ1.IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf A.d).obj EP0).IsQuasicoherent]
      [((SheafOfModules.exteriorPower B.W.sheaf A.d).obj EQ0).IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj EP1).IsFinitePresentation]
      [((SheafOfModules.exteriorPower B.W.sheaf (A.d - 1)).obj EQ1).IsFinitePresentation]
      (θ : (pullback k).obj Line[A] ≅ Line[B])
      (t₀ : (pullback k).obj EP0 ≅ EQ0) (t₁ : (pullback k).obj EP1 ≅ EQ1)
      (a : (pullback (v ≫ k)).obj EP0 ≅ tilde M₀) (b : (pullback (v ≫ k)).obj EP1 ≅ tilde M₁)
      (c : (pullback v).obj EQ0 ≅ tilde M₀) (d : (pullback v).obj EQ1 ≅ tilde M₁),
    let δ := asIso ((pullbackExteriorPowerComparison k A.d).app EP0) ≪≫
      (SheafOfModules.exteriorPower B.W.sheaf A.d).mapIso t₀
    let ν := asIso ((pullbackExteriorPowerComparison k (A.d - 1)).app EP1) ≪≫
      (SheafOfModules.exteriorPower B.W.sheaf (A.d - 1)).mapIso t₁
    θ ≪≫ eqToIso lineEq[B] = identify[A] k
      ((SheafOfModules.exteriorPower B.W.sheaf A.d).obj EQ0)
      ((SheafOfModules.exteriorPower B.W.sheaf (A.d - 1)).obj EQ1) δ ν →
    a = ((pullbackComp v k).app EP0).symm ≪≫ (pullback v).mapIso t₀ ≪≫ c →
    b = ((pullbackComp v k).app EP1).symm ≪≫ (pullback v).mapIso t₁ ≪≫ d →
    affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
      (v ≫ k) M₀ M₁ a b =
      ((pullbackComp v k).app Line[A]).symm ≪≫ (pullback v).mapIso θ ≪≫
        affineLocalDeterminantTildeIso B.p B.i A.d B.regular B.positive B.conormalRank
          v M₀ M₁ c d := by
  intro B Ω EP0 EP1 EQ0 EQ1 _ _ _ _ _ _ _ _ θ t₀ t₁ a b c d δ ν hid ha hb
  let _ := A.smooth
  let _ := B.smooth
  let _ : Smooth B.p := SmoothOfRelativeDimension.smooth B.d B.p
  rw [affineLocalDeterminantTildeIso_eq, affineLocalDeterminantTildeIso_eq]
  have h₀ := identity_exterior_triangle v k A.d t₀ a c ha
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso A.d M₀).symm
  have h₁ := identity_exterior_triangle v k (A.d - 1) t₁ b d hb
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (A.d - 1) M₁).symm
  have append {X Y Z D T : (Spec K).Modules}
      {x : X ≅ D} {y : X ≅ Y} {z : Y ≅ Z} {w : Z ≅ D}
      (hx : x = y ≪≫ z ≪≫ w) (q : D ≅ T) :
      x ≪≫ q = y ≪≫ z ≪≫ w ≪≫ q := by
    rw [hx, Iso.trans_assoc, Iso.trans_assoc]
  refine append ?_ _
  exact identity_determinant_triangle A B v k θ δ ν hid
    (M := tilde (M₀.exteriorPower A.d))
    (L := tilde (M₁.exteriorPower (A.d - 1))) _ _ _ _ h₀ h₁

set_option backward.isDefEq.respectTransparency.types false in
/-- Pulling the normalized comparison to an affine presentation of the target
gives the orientation comparison for that same presentation on both charts. -/
private lemma identity_affine_comparison
    {S C : Scheme.{u}} {f : C ⟶ S} (A B : LCICurveChart f)
    (k : B.W ⟶ A.W) (l : B.P ⟶ A.P) [IsIso k] [IsIso l]
    (hd : A.d = B.d) (hl : IsPullback l B.p A.p (𝟙 S)) (hi : IsPullback k B.i A.i l)
    (θ : (pullback k).obj Line[A] ≅ Line[B]) (hθ : IsNormalizedLCIBaseChange (𝟙 S) k l hd θ)
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (V : AffineLCIChartPresentation B (B := K) base) :
    letI := V.ambientOpen
    letI := V.sourceOpen
    let U : AffineLCIChartPresentation A (B := K) base :=
      ⟨V.extension, V.smooth, V.ambient ≫ l, inferInstance, V.source ≫ k, inferInstance,
        by rw [Category.assoc, hl.w, Category.comp_id, V.overBase], V.cartesian.paste_horiz hi⟩
    ∀ (h : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ U.source = V.source ≫ k),
      affCompTheta U V k h (Algebra.Extension.Hom.id V.extension) =
        (pullbackCongr h).app Line[A] ≪≫ ((pullbackComp V.source k).app Line[A]).symm ≪≫
          (pullback V.source).mapIso θ := by
  obtain ⟨W, e, et, P, p, d, pos, sm, i, reg, comm, rank⟩ := B
  change A.d = d at hd
  subst d
  let B : LCICurveChart f := ⟨W, e, et, P, p, A.d, pos, sm, i, reg, comm, rank⟩
  intro U h
  let hU : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ U.source = U.source := h
  let hU' := hU.trans (Category.comp_id U.source).symm
  let _ := A.smooth
  let _ := B.smooth
  let _ : IsClosedImmersion A.i := A.regular.1
  let _ : IsClosedImmersion B.i := B.regular.1
  let _ := U.ambientOpen
  let _ := U.sourceOpen
  let _ := V.ambientOpen
  let _ := V.sourceOpen
  -- Use the same roof of two-term complexes for U → V and U → U.
  -- Only the target determinant identification changes.
  refine Eq.symm (affCompTheta_eq_of_spec U V k h (Algebra.Extension.Hom.id V.extension) _ ?_)
  intro hRel dP dQ CP CQ ρ αP αQ ΩP ΩQ EP0 EP1 EQ0 EQ1 hCP hCQ
    p0 p1 q0 q1 pd qd pn qn isComparison srcTerms tgtTerms eP₀ eP₁ eQ₀ eQ₁ F pullbackTerm α β
    φ g hg Tr t0 t1 hT mb mc hmb hmc b c hb hc hb0 hb1 hc0 hc1 hisc hhom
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
  obtain ⟨t₀, t₁, h0, h1, hid⟩ := identity_affine_factors A B k l rfl hl hi θ hθ V h
  simp only [eqToIso_refl, Iso.trans_refl] at hid
  have h0' : eP₀ = ((pullbackComp V.source k).app EP0).symm ≪≫
      (pullback V.source).mapIso t₀ ≪≫ eQ₀ := h0
  have h1' : eP₁ = ((pullbackComp V.source k).app EP1).symm ≪≫
      (pullback V.source).mapIso t₁ ≪≫ eQ₁ := h1
  have ht0 : eP₀ ≪≫ m₀ = ((pullbackComp V.source k).app EP0).symm ≪≫
      (pullback V.source).mapIso t₀ ≪≫ eQ₀ ≪≫ m₀ := by
    rw [h0', Iso.trans_assoc, Iso.trans_assoc]
  have ht1 : eP₁ ≪≫ m₁ = ((pullbackComp V.source k).app EP1).symm ≪≫
      (pullback V.source).mapIso t₁ ≪≫ eQ₁ ≪≫ m₁ := by
    rw [h1', Iso.trans_assoc, Iso.trans_assoc]
  have hβ : βU = ((pullbackComp V.source k).app Line[A]).symm ≪≫
      (pullback V.source).mapIso θ ≪≫ β :=
    @identity_tilde_triangle S C f A W e et P p pos sm i reg comm rank
      (CommRingCat.of K) V.source k inferInstance
      inferInstance (CQ.X 0) (CQ.X (-1)) pres p0 p1 q0 q1 pd qd pn qn θ t₀ t₁
      (eP₀ ≪≫ m₀) (eP₁ ≪≫ m₁) (eQ₀ ≪≫ m₀) (eQ₁ ≪≫ m₁) hid ht0 ht1
  have hself : affCompTheta U U (𝟙 A.W) hU' (Algebra.Extension.Hom.id U.extension) =
      α ≪≫ F.mapIso (affineTwoTermDetIso hCP hCQ hT b c hb0 hb1 hc0 hc1).toModuleIso ≪≫ βU.symm :=
    @affCompTheta_spec S C f A A R K K _ _ _ _ _ _ _ _ base _ U U (𝟙 A.W) hU'
      (Algebra.Extension.Hom.id U.extension) hCP hCQ p0 p1 p0 p1 pd pd pn pn φ g hg
      Tr t0 t1 hT mb mc hmb hmc b c hb hc hb0 hb1 hc0 hc1 hisc hhom
  -- Cancel the common determinant map using the self-comparison formula.
  have finish {X Y Z D T M : (Spec (CommRingCat.of K)).Modules}
      (i : X ≅ Y) (j : Y ≅ Z) (t : Z ≅ D) (a : X ≅ T) (d : T ≅ M) (b : D ≅ M)
      (u : Y ≅ M) (hs : i = a ≪≫ d ≪≫ u.symm) (hu : u = j ≪≫ t ≪≫ b) :
      i ≪≫ j ≪≫ t = a ≪≫ d ≪≫ b.symm := by
    rw [hs, hu]
    simp only [Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id,
      Iso.trans_refl]
  refine finish _ _ _ _ _ _ βU ?_ ?_
  · exact (affCompTheta_self_transport U hU).symm.trans hself
  · exact hβ

set_option backward.isDefEq.respectTransparency.types false in
/-- The normalized transition along an isomorphism `k` of chart sources, with `l` an isomorphism
of ambients making the immersion square Cartesian, is a normalized base-change comparison over
the identity. Compare the normalized map and the transition on the same affine
presentations transported along `l` and `k`. -/
private lemma normalized_transition_of_pullbackId
    {S C : Scheme.{u}} {f : C ⟶ S} [PrestableFamily f]
    (A A' : LCICurveChart f) (k : A'.W ⟶ A.W) (l : A'.P ⟶ A.P)
    [Etale k] (hk : k ≫ A.e = A'.e) (hd : A.d = A'.d)
    (hl : IsPullback l A'.p A.p (𝟙 S)) (hi : IsPullback k A'.i A.i l) :
    IsNormalizedLCIBaseChange (𝟙 S) k l hd Transition[f, A, A', k, hk] := by
  have : IsIso l := IsPullback.isIso_fst_of_isIso hl
  have : IsIso k := IsPullback.isIso_fst_of_isIso hi
  have htransition : IsNormalizedLCIChartComparison k hk Transition[f, A, A', k, hk] :=
    (local_orientation_comparison_exists f A A' k hk).exists.choose_spec
  have he : IsPullback k A'.e A.e (𝟙 C) :=
    IsPullback.of_horiz_isIso ⟨hk.trans (Category.comp_id _).symm⟩
  obtain ⟨θ, hθ⟩ := (existsUnique_isNormalizedLCIBaseChange (inferInstance : PrestableFamily f)
    inferInstance (IsPullback.id_horiz f) A A' k l hd he hl hi).exists
  suffices Transition[f, A, A', k, hk] = θ by rw [this]; exact hθ
  apply Iso.ext
  apply hom_ext_of_pullback_eq_on_cover
  intro x
  obtain ⟨z⟩ := chartComparisonAffineLocalData_cover f A A' k hk x
  let _ := z.commRingR
  let _ := z.commRingL
  let _ := z.algebraRL
  let _ := z.baseOpen
  let V := z.V
  let _ := V.ambientOpen
  let _ := V.sourceOpen
  refine ⟨Spec (CommRingCat.of z.L), V.source, V.sourceOpen, z.point_mem_source, ?_⟩
  -- Use the same affine rings on both sides of the Cartesian isomorphism.
  let U : AffineLCIChartPresentation A (B := z.L) z.base :=
    ⟨V.extension, V.smooth, V.ambient ≫ l, inferInstance, V.source ≫ k, inferInstance,
      by rw [Category.assoc, hl.w, Category.comp_id, V.overBase], V.cartesian.paste_horiz hi⟩
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap z.L z.L))
  have hρ : ρ = 𝟙 _ := Spec.map_id _
  have hU : ρ ≫ U.source = V.source ≫ k := by rw [hρ]; exact Category.id_comp U.source
  have hV : ρ ≫ V.source = V.source := by rw [hρ, Category.id_comp]
  let hv := (Category.comp_id V.source)
  let hUV : ρ ≫ U.source = V.source ≫ (𝟙 A'.W ≫ k) := by rw [Category.id_comp, hU]
  let hVV := hV.trans hv.symm
  let φ := Algebra.Extension.Hom.id V.extension
  -- With V itself as common refinement the second comparison in the
  -- transition formula is just transport along the identity.
  rw [IsNormalizedLCIChartComparison_eq] at htransition
  have htr := htransition U V A' V (𝟙 A'.W) (Category.id_comp _) hv hU φ φ
  have hcomp :
      (pullbackCongr hU).app Line[A] ≪≫ ((pullbackComp V.source k).app Line[A]).symm ≪≫
          (pullback V.source).mapIso Transition[f, A, A', k, hk] =
        affCompTheta U V (𝟙 A'.W ≫ k) hUV φ ≪≫ (affCompTheta V V (𝟙 A'.W) hVV φ).symm ≪≫
          (pullbackCongr hV).app Line[A'] := by
    rw [← inline_choose_eq_affCompTheta U V (𝟙 A'.W ≫ k) hUV φ,
      ← inline_choose_eq_affCompTheta V V (𝟙 A'.W) hVV φ]
    exact htr
  have ha : affCompTheta U V k hU φ = (pullbackCongr hU).app Line[A] ≪≫
      ((pullbackComp V.source k).app Line[A]).symm ≪≫ (pullback V.source).mapIso θ :=
    identity_affine_comparison A A' k l hd hl hi θ hθ V hU
  rw [affCompTheta_irrel_r' U V _ k hUV hU, ha,
    affCompTheta_self_transport V hV, Iso.symm_self_id, Iso.trans_refl] at hcomp
  have hh := congrArg Iso.hom hcomp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hh
  exact (cancel_epi ((pullbackComp V.source k).app Line[A]).inv).mp
    ((cancel_epi ((pullbackCongr hU).app Line[A]).hom).mp hh)

/-- For the identity square of a prestable family, the pullback-of-identity isomorphism of its
dualizing line is normalized on every pair of étale lci charts related by Cartesian squares
over the identity. -/
@[blueprint "dualizing_line_identity_normalized"]
theorem schemeNodalDualizingLine_pullbackId_normalized
    {S C : Scheme.{u}} (f : C ⟶ S) (hf : PrestableFamily f) :
    let ω {T D : Scheme.{u}} (q : D ⟶ T) (hq : PrestableFamily q) :=
      @schemeNodalDualizingLine T T D (𝟙 T) q q (Category.comp_id q) hq
    IsNormalizedDualizingLineComparison (𝟙 S) (𝟙 C) (IsPullback.id_horiz f) hf hf
      ((Scheme.Modules.pullbackId C).app (ω f hf)) := by
  show IsNormalizedDualizingLineComparison (𝟙 S) (𝟙 C) (IsPullback.id_horiz f) hf hf
    ((Scheme.Modules.pullbackId C).app
      (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf))
  rw [isNormalizedDualizingLineComparison_iff]
  intro A A' k l hd he hl hi
  let _ := hf
  have hk : k ≫ A.e = A'.e := by simpa using he.w
  have : IsIso k := IsPullback.isIso_fst_of_isIso he
  have : Etale k := inferInstance
  let L := @schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf
  let α := @schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf A
  let α' := @schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf A'
  have hnat := @schemeNodalDualizingLine_chartIso_natural S S C (𝟙 S) f f
    (Category.comp_id f) hf A A' k _ hk
  change (Scheme.Modules.pullback k).mapIso α ≪≫ Transition[f, A, A', k, hk] =
    (Scheme.Modules.pullbackComp k A.e).app L ≪≫
      (Scheme.Modules.pullbackCongr hk).app L ≪≫ α' at hnat
  have hTransition : Transition[f, A, A', k, hk] =
      (Scheme.Modules.pullback k).mapIso α.symm ≪≫
        (Scheme.Modules.pullbackComp k A.e).app L ≪≫
        (Scheme.Modules.pullbackCongr hk).app L ≪≫ α' := by
    rw [← hnat, ← Iso.trans_assoc, ← Functor.mapIso_trans]
    simp
  have hθ : schemeNodalDualizingLine_chartComparison hf hf
        ((Scheme.Modules.pullbackId C).app L) A A' k he.w =
      Transition[f, A, A', k, hk] := by
    rw [schemeNodalDualizingLine_chartComparison_def, hTransition]
    dsimp only
    apply Iso.ext
    simp only [L, α, α', Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_hom]
    rw [Scheme.Modules.pseudofunctor_left_unitality_app_assoc]
    simp [Scheme.Modules.pullbackCongr]
  rw [hθ]
  exact normalized_transition_of_pullbackId A A' k l hk hd hl hi

end HodgeAtoms

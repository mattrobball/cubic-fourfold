module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.comparison_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.comparison_normalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.normalized_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.idealPullbackSheafHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.determinant_map_composition
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (PrestableFamily)

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

open Scheme.Modules
open scoped MonoidalCategory TensorProduct
open Stacks.AlgebraicGeometry (modulesPullbackSquareIso modulesPullbackSquareIso_paste_app)

local notation "pasteMap[" f ", " g ", " M ", " a ", " b "]" =>
  NatTrans.app (Iso.inv (pullbackComp f g)) M ≫ CategoryTheory.Functor.map (pullback f) a ≫ b

set_option backward.isDefEq.respectTransparency.types false in
/-- Changing identifications before or after composing gives the same morphism. -/
private lemma paste_change_identifications {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {A A' : Z.Modules} {B B' : Y.Modules} {C C' : X.Modules}
    (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (s : (pullback g).obj A ⟶ B) (t : (pullback f).obj B ⟶ C) :
    (pullback (f ≫ g)).map a.inv ≫ pasteMap[f, g, A, s, t] ≫ c.hom =
      pasteMap[f, g, A', ((pullback g).map a.inv ≫ s ≫ b.hom),
        ((pullback f).map b.inv ≫ t ≫ c.hom)] := by
  have h : (pullback (f ≫ g)).map a.inv ≫ (pullbackComp f g).inv.app A =
      (pullbackComp f g).inv.app A' ≫ (pullback f).map ((pullback g).map a.inv) :=
    (pullbackComp f g).inv.naturality a.inv
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h, ← (pullback f).map_comp_assoc b.hom b.inv, b.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in
/-- Restrict composable maps to two commuting squares, allowing a change
of identification on each vertical pullback. -/
private lemma paste_square_maps
    {X Y Z P Q R : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {i : Z ⟶ R} {j : Y ⟶ Q} {k : X ⟶ P} {l : Q ⟶ R} {m : P ⟶ Q}
    (w₁ : g ≫ i = j ≫ l) (w₂ : f ≫ j = k ≫ m)
    (w : (f ≫ g) ≫ i = k ≫ m ≫ l)
    {D : R.Modules} {E : Q.Modules} {F : P.Modules}
    (s : (pullback l).obj D ⟶ E) (t : (pullback m).obj E ⟶ F)
    {A : Z.Modules} {B : Y.Modules} {C : X.Modules}
    (a : (pullback i).obj D ≅ A) (b : (pullback j).obj E ≅ B)
    (c : (pullback k).obj F ≅ C) :
    pasteMap[f, g, A,
      ((pullback g).map a.inv ≫ (modulesPullbackSquareIso w₁).hom.app D ≫
        (pullback j).map s ≫ b.hom),
      ((pullback f).map b.inv ≫ (modulesPullbackSquareIso w₂).hom.app E ≫
        (pullback k).map t ≫ c.hom)] =
    (pullback (f ≫ g)).map a.inv ≫ (modulesPullbackSquareIso w).hom.app D ≫
      (pullback k).map (pasteMap[m, l, D, s, t]) ≫ c.hom := by
  have nat : (pullback f).map ((pullback j).map s) ≫ (modulesPullbackSquareIso w₂).hom.app E =
      (modulesPullbackSquareIso w₂).hom.app ((pullback l).obj D) ≫
        (pullback k).map ((pullback m).map s) :=
    (modulesPullbackSquareIso w₂).hom.naturality s
  have core :
      pasteMap[f, g, (pullback i).obj D,
        ((modulesPullbackSquareIso w₁).hom.app D ≫ (pullback j).map s),
        ((modulesPullbackSquareIso w₂).hom.app E ≫ (pullback k).map t)] =
      (modulesPullbackSquareIso w).hom.app D ≫ (pullback k).map (pasteMap[m, l, D, s, t]) := by
    apply (cancel_epi ((pullbackComp f g).hom.app ((pullback i).obj D))).mp
    erw [Iso.hom_inv_id_app_assoc, reassoc_of% modulesPullbackSquareIso_paste_app
      f g k j i m l w₂ w₁ w D]
    simp only [Functor.map_comp, Category.assoc]
    erw [reassoc_of% nat, ← (pullback k).map_comp_assoc
      ((pullbackComp m l).hom.app D) ((pullbackComp m l).inv.app D),
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have res := paste_change_identifications f g a b c
    ((modulesPullbackSquareIso w₁).hom.app D ≫ (pullback j).map s)
    ((modulesPullbackSquareIso w₂).hom.app E ≫ (pullback k).map t)
  rw [core] at res
  simpa only [Category.assoc] using res.symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Functoriality of the ideal maps with the inverse images identified
with the ideals of the next two immersions. -/
private lemma paste_ideal_maps {P Q R : Scheme.{u}} (l : Q ⟶ R) (m : P ⟶ Q)
    (I : R.IdealSheafData) (J : Q.IdealSheafData) (K : P.IdealSheafData)
    (h : J = I.comap l) (h' : K = J.comap m) (h'' : K = I.comap (m ≫ l)) :
    pasteMap[m, l, I.sheaf,
      (I.pullbackSheafHom l ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf h.symm)),
      (J.pullbackSheafHom m ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf h'.symm))] =
      I.pullbackSheafHom (m ≫ l) ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf h''.symm) := by
  subst h h'
  simp only [eqToHom_refl, Category.comp_id]
  exact idealPullbackSheafHom_comp I l m

set_option backward.isDefEq.respectTransparency.types false in
/-- The property of carrying pulled-back differentials to differentials
of pulled-back functions is stable under composition. -/
private lemma paste_differential_maps {P Q R S T U : Scheme.{u}}
    (p : R ⟶ S) (q : Q ⟶ T) (r : P ⟶ U) (l : Q ⟶ R) (m : P ⟶ Q)
    (a : (pullback l).obj (schemeDifferentialPair p).1 ≅ (schemeDifferentialPair q).1)
    (b : (pullback m).obj (schemeDifferentialPair q).1 ≅ (schemeDifferentialPair r).1)
    (ha : ∀ O V h (s : Γ(R, O)), a.hom.app V (l.pullbackSectionsLE
      (schemeDifferentialPair p).1 O V h ((schemeDifferentialPair p).2.d s)) =
      (schemeDifferentialPair q).2.d (l.appLE O V h s))
    (hb : ∀ V W h (s : Γ(Q, V)), b.hom.app W (m.pullbackSectionsLE
      (schemeDifferentialPair q).1 V W h ((schemeDifferentialPair q).2.d s)) =
      (schemeDifferentialPair r).2.d (m.appLE V W h s)) :
    ∀ O W h (s : Γ(R, O)),
      (pasteMap[m, l, (schemeDifferentialPair p).1, a.hom, b.hom]).app W
        ((m ≫ l).pullbackSectionsLE (schemeDifferentialPair p).1 O W h
          ((schemeDifferentialPair p).2.d s)) =
        (schemeDifferentialPair r).2.d ((m ≫ l).appLE O W h s) := by
  intro O W h s
  let V := l ⁻¹ᵁ O
  have hw : W ≤ m ⁻¹ᵁ V := h
  rw [← Category.assoc, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE l
    (schemeDifferentialPair p).1 O m V le_rfl a.hom hw, ha, hb,
    ← Scheme.Hom.appLE_comp_appLE m l O V W le_rfl hw]
  rfl

local notation "lineEq[" A "]" =>
  localDeterminantLine_eq (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

set_option backward.isDefEq.respectTransparency.types false in
/-- Normalized chart comparisons for two consecutive Cartesian chart squares compose: the
composite chart comparison for the pasted comparison `b₂ ∘ hC^*b₁` is normalized for the pasted
square. The witnesses are the composites of the two pairs of witnesses (conjugated by the
pullback-composition comparisons); determinants compose by functoriality of the exterior-power
pullback comparisons, and the affine tests follow from composition
of the ambient differential maps and inverse-image ideal maps. -/
private lemma normalized_paste_chartComparison
    {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {f'' : C'' ⟶ S''}
    {g : S' ⟶ S} {gC : C' ⟶ C} {h : S'' ⟶ S'} {hC : C'' ⟶ C'}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hf'' : PrestableFamily f'')
    (b₁ : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf')
    (b₂ : (Scheme.Modules.pullback hC).obj
        (@schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf') ≅
      @schemeNodalDualizingLine S'' S'' C'' (𝟙 S'') f'' f'' (Category.comp_id f'') hf'')
    (A : LCICurveChart f) (Amid : LCICurveChart f') (A'' : LCICurveChart f'')
    (k₁ : Amid.W ⟶ A.W) (k₂ : A''.W ⟶ Amid.W) (l₁ : Amid.P ⟶ A.P) (l₂ : A''.P ⟶ Amid.P)
    (hd₁ : A.d = Amid.d) (hd₂ : Amid.d = A''.d)
    (he₁ : IsPullback k₁ Amid.e A.e gC) (hl₁ : IsPullback l₁ Amid.p A.p g)
    (hi₁ : IsPullback k₁ Amid.i A.i l₁)
    (he₂ : IsPullback k₂ A''.e Amid.e hC) (hl₂ : IsPullback l₂ A''.p Amid.p h)
    (hi₂ : IsPullback k₂ A''.i Amid.i l₂)
    (h₁ : IsNormalizedLCIBaseChange g k₁ l₁ hd₁
      (schemeNodalDualizingLine_chartComparison hf hf' b₁ A Amid k₁ he₁.w))
    (h₂ : IsNormalizedLCIBaseChange h k₂ l₂ hd₂
      (schemeNodalDualizingLine_chartComparison hf' hf'' b₂ Amid A'' k₂ he₂.w)) :
    IsNormalizedLCIBaseChange (h ≫ g) (k₂ ≫ k₁) (l₂ ≫ l₁) (hd₁.trans hd₂)
      (schemeNodalDualizingLine_chartComparison hf hf''
        (((Scheme.Modules.pullbackComp hC gC).app
            (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf)).symm ≪≫
          (Scheme.Modules.pullback hC).mapIso b₁ ≪≫ b₂)
        A A'' (k₂ ≫ k₁)
        (by rw [Category.assoc, he₁.w, ← Category.assoc, he₂.w, Category.assoc])) := by
  rw [isNormalizedLCIBaseChange_iff] at h₁ h₂ ⊢
  obtain ⟨e₀₁, e₁₁, hn₁, hq₁, hdet₁, haff₁⟩ := h₁
  obtain ⟨e₀₂, e₁₂, hn₂, hq₂, hdet₂, haff₂⟩ := h₂
  refine ⟨((Scheme.Modules.pullbackComp k₂ k₁).app _).symm ≪≫
      (Scheme.Modules.pullback k₂).mapIso e₀₁ ≪≫ e₀₂,
    ((Scheme.Modules.pullbackComp k₂ k₁).app _).symm ≪≫
      (Scheme.Modules.pullback k₂).mapIso e₁₁ ≪≫ e₁₂,
    inferInstance, hq₁, ?_, ?_⟩
  · let α := @schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf A
    let β := @schemeNodalDualizingLine_chartIso S' S' C' (𝟙 S') f' f'
      (Category.comp_id f') hf' Amid
    let γ := @schemeNodalDualizingLine_chartIso S'' S'' C'' (𝟙 S'') f'' f''
      (Category.comp_id f'') hf'' A''
    let θ₁ := schemeNodalDualizingLine_chartComparison hf hf' b₁ A Amid k₁ he₁.w
    let θ₂ := schemeNodalDualizingLine_chartComparison hf' hf'' b₂ Amid A'' k₂ he₂.w
    have hchart :
        (schemeNodalDualizingLine_chartComparison hf hf''
          (((pullbackComp hC gC).app _).symm ≪≫ (pullback hC).mapIso b₁ ≪≫ b₂)
          A A'' (k₂ ≫ k₁) (he₂.paste_horiz he₁).w).hom =
        pasteMap[k₂, k₁, Line[A], θ₁.hom, θ₂.hom] := by
      dsimp only [θ₁, θ₂]
      rw [schemeNodalDualizingLine_chartComparison_def,
        schemeNodalDualizingLine_chartComparison_def, schemeNodalDualizingLine_chartComparison_def]
      have hp := paste_square_maps he₁.w he₂.w (he₂.paste_horiz he₁).w b₁.hom b₂.hom α β γ
      simpa only [α, β, γ, modulesPullbackSquareIso, Iso.trans_hom, Iso.symm_hom,
        Iso.app_hom, Iso.app_inv, NatTrans.comp_app, Functor.mapIso_hom, Category.assoc] using hp.symm
    dsimp only at hdet₁ hdet₂ ⊢
    rw [hchart]
    refine (paste_change_identifications k₂ k₁ (eqToIso lineEq[A]) (eqToIso lineEq[Amid])
      (eqToIso lineEq[A'']) θ₁.hom θ₂.hom).trans ?_
    dsimp only [θ₁, θ₂, eqToIso.hom, eqToIso.inv]
    erw [hdet₁, hdet₂]
    refine paste_tensor_maps k₂ k₁ _ _ _ _ _ _ ?_ ?_
    · exact paste_exterior_maps k₂ k₁ e₀₁.hom e₀₂.hom hd₁ hd₂
    · let _ : IsClosedImmersion A.i := A.regular.1
      let _ : IsClosedImmersion Amid.i := Amid.regular.1
      let _ : IsClosedImmersion A''.i := A''.regular.1
      let e := ((pullbackComp k₂ k₁).app A.i.conormal.obj).symm ≪≫
        (pullback k₂).mapIso e₁₁ ≪≫ e₁₂
      let n₁ := asIso ((pullbackExteriorPowerComparison k₁ (A.d - 1)).app A.i.conormal.obj) ≪≫
        (SheafOfModules.exteriorPower Amid.W.sheaf (A.d - 1)).mapIso e₁₁ ≪≫
        eqToIso (congrArg (fun n => (SheafOfModules.exteriorPower Amid.W.sheaf
          (n - 1)).obj Amid.i.conormal.obj) hd₁)
      let n₂ := asIso ((pullbackExteriorPowerComparison k₂ (Amid.d - 1)).app Amid.i.conormal.obj) ≪≫
        (SheafOfModules.exteriorPower A''.W.sheaf (Amid.d - 1)).mapIso e₁₂ ≪≫
        eqToIso (congrArg (fun n => (SheafOfModules.exteriorPower A''.W.sheaf
          (n - 1)).obj A''.i.conormal.obj) hd₂)
      let n := asIso ((pullbackExteriorPowerComparison (k₂ ≫ k₁) (A.d - 1)).app A.i.conormal.obj) ≪≫
        (SheafOfModules.exteriorPower A''.W.sheaf (A.d - 1)).mapIso e ≪≫
        eqToIso (congrArg (fun n => (SheafOfModules.exteriorPower A''.W.sheaf
          (n - 1)).obj A''.i.conormal.obj) (hd₁.trans hd₂))
      exact paste_dual_maps k₂ k₁ n₁ n₂ n
        (paste_exterior_maps k₂ k₁ e₁₁.hom e₁₂.hom (congrArg (· - 1) hd₁) (congrArg (· - 1) hd₂))
  · let _ : IsClosedImmersion A.i := A.regular.1
    let _ : IsClosedImmersion Amid.i := Amid.regular.1
    let _ : IsClosedImmersion A''.i := A''.regular.1
    obtain ⟨a, ha⟩ := exists_omega_baseChange_iso hl₁
    obtain ⟨b, hb⟩ := exists_omega_baseChange_iso hl₂
    obtain ⟨hD, hN⟩ := (lci_affine_tests_iff (gC := gC) A Amid k₁ l₁ hd₁ hl₁ hi₁
      a ha e₀₁ e₁₁).mp haff₁
    obtain ⟨hD', hN'⟩ := (lci_affine_tests_iff (gC := hC) Amid A'' k₂ l₂ hd₂ hl₂ hi₂
      b hb e₀₂ e₁₂).mp haff₂
    have hi := hi₂.paste_horiz hi₁
    intro R T K L _ _ _ _ _ _ _ _ _ _ _ aS aS' _ _ U V φ hs hp hw
    refine (lci_affine_tests_iff (gC := hC ≫ gC) A A'' (k₂ ≫ k₁) (l₂ ≫ l₁) (hd₁.trans hd₂)
      (hl₂.paste_horiz hl₁) hi
      (((pullbackComp l₂ l₁).app _).symm ≪≫ (pullback l₂).mapIso a ≪≫ b)
      (paste_differential_maps A.p Amid.p A''.p l₁ l₂ a b ha hb)
      (((pullbackComp k₂ k₁).app _).symm ≪≫ (pullback k₂).mapIso e₀₁ ≪≫ e₀₂)
      (((pullbackComp k₂ k₁).app _).symm ≪≫ (pullback k₂).mapIso e₁₁ ≪≫ e₁₂)).mpr
      ?_ U V φ hs hp hw
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
    constructor
    · erw [hD, hD']
      have hp := paste_square_maps hi₁.w hi₂.w hi.w a.hom b.hom
        (Iso.refl _) (Iso.refl _) (Iso.refl _)
      simp only [Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id] at hp
      exact hp
    · erw [hN, hN']
      have hker := paste_ideal_maps l₁ l₂ A.i.ker Amid.i.ker A''.i.ker
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback A.i hi₁.flip)
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback Amid.i hi₂.flip)
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback A.i hi.flip)
      erw [← hker]
      exact paste_square_maps hi₁.w hi₂.w hi.w _ _
        A.i.conormalObjIsoPullbackKer.symm Amid.i.conormalObjIsoPullbackKer.symm
        A''.i.conormalObjIsoPullbackKer.symm

/-- Normalized comparisons for two stacked Cartesian squares of prestable families compose: the
pullback of the first composed with the second is normalized for the pasted square. -/
@[blueprint "dualizing_line_paste_normalized"]
theorem schemeNodalDualizingLine_paste_normalized
    {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {f'' : C'' ⟶ S''}
    {g : S' ⟶ S} {gC : C' ⟶ C} {h : S'' ⟶ S'} {hC : C'' ⟶ C'}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') (hf'' : PrestableFamily f'')
    (hsq₁ : IsPullback gC f' f g) (hsq₂ : IsPullback hC f'' f' h) :
    let ω {T D : Scheme.{u}} (q : D ⟶ T) (hq : PrestableFamily q) :=
      @schemeNodalDualizingLine T T D (𝟙 T) q q (Category.comp_id q) hq
    ∀ (b₁ : (Scheme.Modules.pullback gC).obj (ω f hf) ≅ ω f' hf')
      (b₂ : (Scheme.Modules.pullback hC).obj (ω f' hf') ≅ ω f'' hf''),
      IsNormalizedDualizingLineComparison g gC hsq₁ hf hf' b₁ →
        IsNormalizedDualizingLineComparison h hC hsq₂ hf' hf'' b₂ →
        IsNormalizedDualizingLineComparison (h ≫ g) (hC ≫ gC) (hsq₂.paste_horiz hsq₁) hf hf''
          (((Scheme.Modules.pullbackComp hC gC).app (ω f hf)).symm ≪≫
            (Scheme.Modules.pullback hC).mapIso b₁ ≪≫ b₂) := by
  show ∀ (b₁ : (Scheme.Modules.pullback gC).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf')
      (b₂ : (Scheme.Modules.pullback hC).obj
        (@schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf') ≅
      @schemeNodalDualizingLine S'' S'' C'' (𝟙 S'') f'' f'' (Category.comp_id f'') hf''),
      IsNormalizedDualizingLineComparison g gC hsq₁ hf hf' b₁ →
        IsNormalizedDualizingLineComparison h hC hsq₂ hf' hf'' b₂ →
        IsNormalizedDualizingLineComparison (h ≫ g) (hC ≫ gC) (hsq₂.paste_horiz hsq₁)
          hf hf''
          (((Scheme.Modules.pullbackComp hC gC).app
              (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf)).symm ≪≫
            (Scheme.Modules.pullback hC).mapIso b₁ ≪≫ b₂)
  intro b₁ b₂ hb₁ hb₂
  rw [isNormalizedDualizingLineComparison_iff] at hb₁ hb₂ ⊢
  intro A A'' k l hd he hl hi
  letI := hf
  obtain ⟨Amid, k₁, l₁, hd₁, he₁, hl₁, hi₁⟩ := lciCurveChart_exists_baseChange hsq₁ A
  have hkw : k ≫ A.e = (A''.e ≫ hC) ≫ gC := by
    rw [he.w, Category.assoc]
  let k₂ := he₁.lift k (A''.e ≫ hC) hkw
  have hk₂₁ : k₂ ≫ k₁ = k := he₁.lift_fst k (A''.e ≫ hC) hkw
  have hk₂e : k₂ ≫ Amid.e = A''.e ≫ hC := he₁.lift_snd k (A''.e ≫ hC) hkw
  have he₂ : IsPullback k₂ A''.e Amid.e hC :=
    (he₁.paste_horiz_iff hk₂e).mp (by rw [hk₂₁]; exact he)
  have hlw : l ≫ A.p = (A''.p ≫ h) ≫ g := by
    rw [hl.w, Category.assoc]
  let l₂ := hl₁.lift l (A''.p ≫ h) hlw
  have hl₂₁ : l₂ ≫ l₁ = l := hl₁.lift_fst l (A''.p ≫ h) hlw
  have hl₂p : l₂ ≫ Amid.p = A''.p ≫ h := hl₁.lift_snd l (A''.p ≫ h) hlw
  have hl₂ : IsPullback l₂ A''.p Amid.p h :=
    (hl₁.paste_horiz_iff hl₂p).mp (by rw [hl₂₁]; exact hl)
  have hki : k₂ ≫ Amid.i = A''.i ≫ l₂ := by
    apply hl₁.hom_ext
    · calc (k₂ ≫ Amid.i) ≫ l₁ = k₂ ≫ (Amid.i ≫ l₁) := Category.assoc _ _ _
        _ = k₂ ≫ (k₁ ≫ A.i) := by rw [hi₁.w]
        _ = (k₂ ≫ k₁) ≫ A.i := (Category.assoc _ _ _).symm
        _ = k ≫ A.i := by rw [hk₂₁]
        _ = A''.i ≫ l := hi.w
        _ = A''.i ≫ (l₂ ≫ l₁) := by rw [hl₂₁]
        _ = (A''.i ≫ l₂) ≫ l₁ := (Category.assoc _ _ _).symm
    · calc (k₂ ≫ Amid.i) ≫ Amid.p = k₂ ≫ (Amid.i ≫ Amid.p) := Category.assoc _ _ _
        _ = k₂ ≫ (Amid.e ≫ f') := by rw [Amid.comm]
        _ = (k₂ ≫ Amid.e) ≫ f' := (Category.assoc _ _ _).symm
        _ = (A''.e ≫ hC) ≫ f' := by rw [hk₂e]
        _ = A''.e ≫ (hC ≫ f') := Category.assoc _ _ _
        _ = A''.e ≫ (f'' ≫ h) := by rw [hsq₂.w]
        _ = (A''.e ≫ f'') ≫ h := (Category.assoc _ _ _).symm
        _ = (A''.i ≫ A''.p) ≫ h := by rw [A''.comm]
        _ = A''.i ≫ (A''.p ≫ h) := Category.assoc _ _ _
        _ = A''.i ≫ (l₂ ≫ Amid.p) := by rw [hl₂p]
        _ = (A''.i ≫ l₂) ≫ Amid.p := (Category.assoc _ _ _).symm
  have hi₂ : IsPullback k₂ A''.i Amid.i l₂ :=
    (hi₁.paste_horiz_iff hki).mp (by rw [hk₂₁, hl₂₁]; exact hi)
  have hd₂ : Amid.d = A''.d := hd₁.symm.trans hd
  have hnorm₁ := hb₁ A Amid k₁ l₁ hd₁ he₁ hl₁ hi₁
  have hnorm₂ := hb₂ Amid A'' k₂ l₂ hd₂ he₂ hl₂ hi₂
  have hcomp := normalized_paste_chartComparison hf hf' hf'' b₁ b₂ A Amid A'' k₁ k₂ l₁ l₂
    hd₁ hd₂ he₁ hl₁ hi₁ he₂ hl₂ hi₂ hnorm₁ hnorm₂
  clear_value k₂ l₂
  subst hk₂₁
  subst hl₂₁
  exact hcomp

end HodgeAtoms

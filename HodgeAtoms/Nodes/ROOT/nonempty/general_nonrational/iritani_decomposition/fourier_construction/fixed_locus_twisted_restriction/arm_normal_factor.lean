module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_epi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_endomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.quasicoherent
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory HodgeAtoms.SchemeEtaleZariski
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "sm" X:arg => schemeStack_isDeligneMumford X
local notation "Ω[" X "]" => dmBaseDifferentials (sm (SmoothProjectiveComplexVariety.scheme X))
  (schemeStackMap (SmoothProjectiveComplexVariety.structureMap X))

open CategoryTheory.Preadditive CategoryTheory.Limits

/-- On the nontrivial summands the difference from the identity has
a right inverse onto the conormal part. -/
theorem bigJFixed_summands_factor {C : Type*} [Category C]
    [Preadditive C]
    {R : ShortComplex C} (b : R.Splitting)
    {J : Type*} [Fintype J] (V : J → C) (m : ∀ j, V j ⟶ R.X₁) (r : ∀ j, R.X₁ ⟶ V j)
    (hm : ∀ j, m j ≫ r j = 𝟙 _) (hs : ∑ j, r j ≫ m j = 𝟙 _)
    (ho : ∀ j k, j ≠ k → m j ≫ r k = 0)
    (Φ : R.X₂ ⟶ R.X₂) (hΦ : b.s ≫ Φ = b.s)
    (a : ∀ j, V j ⟶ V j) (ha : ∀ j, IsIso (a j - 𝟙 _))
    (hd : ∀ j, m j ≫ R.f ≫ Φ = a j ≫ m j ≫ R.f) :
    ∃ C₀ : R.X₂ ⟶ R.X₂, 𝟙 _ - R.g ≫ b.s = C₀ ≫ (Φ - 𝟙 _) ∧
      𝟙 _ - R.g ≫ b.s = (Φ - 𝟙 _) ≫ C₀ := by
  let D := R.f ≫ (Φ - 𝟙 _) ≫ b.r
  have f_r : R.f ≫ b.r = 𝟙 _ := b.f_r
  have hleft (j : J) : m j ≫ D = (a j - 𝟙 _) ≫ m j := by
    unfold D
    rw [← Category.assoc R.f, ← Category.assoc,
      comp_sub, Category.comp_id, comp_sub, hd, sub_comp, sub_comp, Category.id_comp]
    simp only [Category.assoc, f_r, Category.comp_id]
  have hright (k : J) : D ≫ r k = r k ≫ (a k - 𝟙 _) := by
    have hh : ∀ j, m j ≫ D ≫ r k = m j ≫ r k ≫ (a k - 𝟙 _) := by
      intro j
      rw [← Category.assoc, hleft, Category.assoc, ← Category.assoc (m j)]
      by_cases hj : j = k
      · subst j
        rw [hm, Category.comp_id, Category.id_comp]
      · rw [ho j k hj, Limits.comp_zero, Limits.zero_comp]
    calc
      D ≫ r k = (∑ j, r j ≫ m j) ≫ D ≫ r k := by rw [hs, Category.id_comp]
      _ = (∑ j, r j ≫ m j) ≫ r k ≫ (a k - 𝟙 _) := by
        simp only [sum_comp, Category.assoc, hh]
      _ = _ := by rw [hs, Category.id_comp]
  have := isIsoOfDiagonalSummands V m r hs D (fun j => a j - 𝟙 _) hleft hright
  have hD : D ≫ R.f = R.f ≫ (Φ - 𝟙 _) := by
    have hj (j : J) : m j ≫ D ≫ R.f = m j ≫ R.f ≫ (Φ - 𝟙 _) := by
      rw [← Category.assoc, hleft, Category.assoc, sub_comp, Category.id_comp,
        comp_sub, Category.comp_id, comp_sub, hd]
    calc
      _ = (∑ j, r j ≫ m j) ≫ D ≫ R.f := by rw [hs, Category.id_comp]
      _ = (∑ j, r j ≫ m j) ≫ R.f ≫ (Φ - 𝟙 _) := by simp only [sum_comp, Category.assoc, hj]
      _ = _ := by rw [hs, Category.id_comp]
  have hb : b.r ≫ R.f + R.g ≫ b.s = 𝟙 _ := b.id
  have hh : b.r ≫ D = (Φ - 𝟙 _) ≫ b.r := by
    have e := congrArg (fun k => k ≫ (Φ - 𝟙 _) ≫ b.r) hb
    have h : b.s ≫ (Φ - 𝟙 _) = 0 := by rw [comp_sub, hΦ, Category.comp_id, sub_self]
    simpa only [D, add_comp, Category.assoc, reassoc_of% h, zero_comp, comp_zero,
      add_zero, Category.id_comp] using e
  refine ⟨b.r ≫ inv D ≫ R.f, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hD, IsIso.inv_hom_id_assoc]
    exact sub_eq_iff_eq_add.mpr hb.symm
  · rw [← Category.assoc, ← hh, Category.assoc, IsIso.hom_inv_id_assoc]
    exact sub_eq_iff_eq_add.mpr hb.symm

/-- The complementary projector is independent of the realization of
the invariant quotient when the comparison on that quotient is invertible. -/
theorem bigJFixed_invariant_complement {D : Type*} [Category D] [Preadditive D]
    {P N L : D} (g : P ⟶ N) (s : N ⟶ P) (d : P ⟶ L) (l : L ⟶ P)
    (Φ C : P ⟶ P) [IsIso (s ≫ d)]
    (hld : l ≫ d = 𝟙 _) (hl : l ≫ Φ = l) (hv : Φ ≫ d = d)
    (hC' : 𝟙 _ - g ≫ s = C ≫ (Φ - 𝟙 _))
    (hC₂' : 𝟙 _ - g ≫ s = (Φ - 𝟙 _) ≫ C) :
    𝟙 _ - d ≫ l = C ≫ (Φ - 𝟙 _) := by
  have heq : s ≫ d ≫ l = s := by
    have hx := congrArg (fun k => l ≫ k) hC₂'
    have he : l = l ≫ g ≫ s := by
      apply sub_eq_zero.mp
      simpa only [comp_sub, Category.comp_id, ← Category.assoc, hl, sub_self, zero_comp] using hx
    have he₂ := he
    have hh := congrArg (fun k => k ≫ d) he
    simp only [hld, Category.assoc] at hh
    have hi₂ : (s ≫ d) ≫ l ≫ g = 𝟙 _ := by
      apply (cancel_mono (s ≫ d)).mp
      rw [Category.id_comp, Category.assoc, Category.assoc l, ← hh, Category.comp_id]
    rw [← Category.assoc, he₂, ← Category.assoc l, ← Category.assoc, hi₂, Category.id_comp]
  have hd' : g ≫ s ≫ d = d := by
    have eq := congrArg (fun k => k ≫ d) hC'
    symm
    apply sub_eq_zero.mp
    simpa only [sub_comp, Category.id_comp, Category.assoc, hv, sub_self, comp_zero] using eq
  rw [← hC', ← hd', Category.assoc, Category.assoc, heq]

/-- An additive realization transports the factorization to any
invariant quotient with invertible comparison. -/
theorem bigJFixed_mapped_complement {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (H : C ⥤ D) [H.Additive]
    {P N : C} {L : D} (g : P ⟶ N) (s : N ⟶ P) (d : H.obj P ⟶ L) (l : L ⟶ H.obj P)
    (Φ B : P ⟶ P) [IsIso (H.map s ≫ d)]
    (hld : l ≫ d = 𝟙 _) (hl : l ≫ H.map Φ = l) (hv : H.map Φ ≫ d = d)
    (hC : 𝟙 _ - g ≫ s = B ≫ (Φ - 𝟙 _))
    (hD : 𝟙 _ - g ≫ s = (Φ - 𝟙 _) ≫ B) :
    ∃ T, 𝟙 _ - d ≫ l = T ≫ (H.map Φ - 𝟙 _) := by
  refine ⟨H.map B, bigJFixed_invariant_complement (H.map g) (H.map s) d l
    (H.map Φ) (H.map B) hld hl hv ?_ ?_⟩
  · simpa only [Functor.map_sub, Functor.map_comp, H.map_id P] using congrArg H.map hC
  · simpa only [Functor.map_sub, Functor.map_comp, H.map_id P] using congrArg H.map hD

/-- For the invariant section of any quotient differential the complement
factors through the difference of the point action from the identity. -/
theorem bigJFixed_normal_factor (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv t).val ^ (j : ℤ) ≠ 1)
    (hf : (Ω[F]).IsFiniteType) :
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    letI : a.left.IsOver S := ⟨a.w⟩
    let Ω := Y.scheme.relativeDifferentials ℂ
    let H := normalChartEtaleModule F.scheme
    ∀ (ca : i.left ≫ a.left = 𝟙 _ ≫ i.left),
    let Φ := (Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp i.left a.left).inv.app Ω ≫
      (Scheme.Modules.pullback i.left).map (cotangentMap ℂ a.left)
    ∀ (d : H.obj ((Scheme.Modules.pullback i.left).obj Ω) ⟶ Ω[F]), Epi d → H.map Φ ≫ d = d →
      ∀ l : Ω[F] ⟶ H.obj ((Scheme.Modules.pullback i.left).obj Ω), l ≫ d = 𝟙 _ → l ≫ H.map Φ = l →
      ∃ C, 𝟙 _ - d ≫ l = C ≫ (H.map Φ - 𝟙 _) := by
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : i.left.IsOver S := ⟨i.w⟩
  intro a Ω H ca Φ d hd hv
  let : a.left.IsOver S := ⟨a.w⟩
  let hF := sm F.scheme
  let hS := sm S
  let q := schemeStackMap F.structureMap
  obtain ⟨hz,b,hb⟩ := bigJFixed_conormal_splitting Y F i hWt V hV
  obtain ⟨m,r,hm,hs,ho,he⟩ := bigJFixed_conormal_eigen Y F i V hV
  obtain ⟨_,hca⟩ := he t
  have : (nativeZariskiModuleLift F.scheme).Additive := nativeZariskiModuleLift_additive _
  have : H.Additive := by
    let := modulePullback_additive _ _ (etaleZariskiRingedToposMorphism F.scheme)
    infer_instance
  let w := fun j : Wt => F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
    ((ClosedPointAction.pointsEquiv t).val ^ (j : ℤ)))
  have hw (j : Wt) : IsUnit (w j - 1) := by
    let φ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ F.over.hom.appTop
    have h : IsUnit ((ClosedPointAction.pointsEquiv t).val ^ (j : ℤ) - 1) := by
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ht j))
    have h' := h.map φ.hom
    rw [map_sub, map_one] at h'
    exact h'
  have hep := bigJFixed_invariantEpi H b (fun j => (V j).dual.obj) m r hs Φ
    (fun j => Scheme.Modules.globalSectionsSmul (V j).dual.obj (w j))
    (fun j => globalSectionsSmulDifference _ _ (hw j)) hca d hv
  have hq := dmDifferentialPair_isQuasicoherent q hF hS
  obtain ⟨I⟩ := bigJFixed_scheme_cotangent F.scheme hq
  intro l hld hl
  obtain ⟨C,hC,hC₂⟩ := bigJFixed_summands_factor b (fun j => (V j).dual.obj) m r hm hs ho Φ (hb t).choose_spec
    (fun j => Scheme.Modules.globalSectionsSmul (V j).dual.obj (w j))
    (fun j => globalSectionsSmulDifference _ _ (hw j)) hca
  have hi := isIso_of_epi_finiteType_of_isDeligneMumford hF _ hq hf
    (I.symm.hom ≫ H.map b.s ≫ d)
  have hi' : IsIso (H.map b.s ≫ d) := IsIso.of_isIso_comp_left I.symm.hom _
  exact bigJFixed_mapped_complement H _ b.s d l Φ C hld hl hv hC hC₂

end HodgeAtoms

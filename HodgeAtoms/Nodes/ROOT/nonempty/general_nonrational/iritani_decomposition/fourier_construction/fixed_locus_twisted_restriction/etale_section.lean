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

/-- An invariant surjection out of the realized ambient cotangent bundle onto fixed differentials splits equivariantly. -/
theorem bigJFixed_realizedSection (Y F : SmoothProjectiveComplexVariety)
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
      ∃ l : Ω[F] ⟶ H.obj ((Scheme.Modules.pullback i.left).obj Ω), l ≫ d = 𝟙 _ ∧ l ≫ H.map Φ = l := by
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : i.left.IsOver S := ⟨i.w⟩
  intro a Ω H ca Φ d hd hv
  let : a.left.IsOver S := ⟨a.w⟩
  let hF := sm F.scheme
  let hS := sm S
  let q := schemeStackMap F.structureMap
  obtain ⟨hz,b,hb⟩ := bigJFixed_conormal_splitting Y F i hWt V hV
  obtain ⟨m,r,_,hs,_,he⟩ := bigJFixed_conormal_eigen Y F i V hV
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
  obtain ⟨l,hl,h⟩ := bigJFixed_etaleSplit hF hq hf I.symm (H.map b.s) d
  have hh : b.s ≫ Φ = b.s := (hb t).choose_spec
  exact ⟨l,hl,h _ (by rw [← H.map_comp, hh])⟩

/-- Transport a section fixed by an endomorphism across an intertwining isomorphism. -/
theorem bigJFixed_conjugateSection {C : Type*} [Category C] {X Y Z : C}
    (E : X ≅ Y) (d : X ⟶ Z) [Epi d] (φ : X ⟶ X) (Φ : Y ⟶ Y)
    (hE : φ ≫ E.hom = E.hom ≫ Φ) (hd : φ ≫ d = d)
    (lift : ∀ D : Y ⟶ Z, Epi D → Φ ≫ D = D → ∃ s : Z ⟶ Y, s ≫ D = 𝟙 _ ∧ s ≫ Φ = s) :
    ∃ l : Z ⟶ X, l ≫ d = 𝟙 _ ∧ l ≫ φ = l := by
  have hv : Φ ≫ E.inv = E.inv ≫ φ := by
    rw [← cancel_epi E.hom, E.hom_inv_id_assoc, ← Category.assoc, ← hE, Category.assoc,
      E.hom_inv_id, Category.comp_id]
  obtain ⟨s,hs,h⟩ := lift (E.inv ≫ d) inferInstance
    (by rw [← Category.assoc, hv, Category.assoc, hd])
  exact ⟨s ≫ E.inv,by rw [Category.assoc,hs],by rw [Category.assoc, ← hv, ← Category.assoc, h]⟩

set_option cleanup.letToHave false
/-- The differential of a target automorphism at a fixed embedding acts on the realized restricted cotangent bundle. -/
theorem bigJFixed_etaleAction (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    (a : Y.over ⟶ Y.over) [IsIso a.left] (ca : i.left ≫ a.left = 𝟙 _ ≫ i.left) :
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    letI : a.left.IsOver S := ⟨a.w⟩
    let Ω := Y.scheme.relativeDifferentials ℂ
    let Φ := (Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫
    (Scheme.Modules.pullbackComp i.left a.left).inv.app Ω ≫
    (Scheme.Modules.pullback i.left).map (cotangentMap ℂ a.left)
    let hY := sm Y.scheme
    let hF := sm F.scheme
    let hS := sm S
    let p := schemeStackMap Y.structureMap
    let u := schemeStackMap a.left
    let g := schemeStackMap i.left
    let C := dmModulePullback g hY hF
    let A := dmBaseDifferentials hY p
    ∃ (D : (dmModulePullback u hY hY).obj A ≅ A)
      (ha : g = g.vcomp u) (E : C.obj A ≅ (normalChartEtaleModule F.scheme).obj
        ((Scheme.Modules.pullback i.left).obj Ω)),
      DmRelativeDifferentialOnSections hS hY hS hY p p u D.hom ∧
        ((dmModulePullbackCongr hY hF ha).hom.app A ≫
          (dmModulePullbackComp g u hF hY hY).inv.app A ≫ C.map D.hom) ≫ E.hom =
        E.hom ≫ (normalChartEtaleModule F.scheme).map Φ := by
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : a.left.IsOver S := ⟨a.w⟩
  intro Ω Φ hY hF hS p u g C A
  have ha : g = g.vcomp u := by
    unfold g u
    rw [← schemeStackMap_comp_eq, show i.left ≫ a.left = i.left from ca.trans (Category.id_comp _)]
  refine (fixedEvaluationTranslation Y a.left a.w).elim ?_
  intro D h
  obtain ⟨_,hD,-⟩ := h
  refine (bigJFixed_scheme_endomorphism Y F i.left a.left a.w ca ha D hD).elim ?_
  intro E hE
  exact ⟨D,ha,E,hD,hE⟩

/-- Translation by a torus point is an automorphism fixing the component inclusion. -/
theorem bigJFixed_fixedTranslation (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (t : 𝟙_ (Over S) ⟶ (T₀).X) :
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    IsIso a.left ∧ i.left ≫ a.left = 𝟙 _ ≫ i.left := by
  intro a
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : i.left.IsOver S := ⟨i.w⟩
  have ht' : (TauCeti.translation Y.over t).hom = a :=
    (Category.id_comp _).symm.trans (TauCeti.comp_translation_hom (𝟙 Y.over) t)
  have hiso : IsIso a.left := by
    rw [← ht']
    exact inferInstanceAs (IsIso (((Over.forget S).mapIso (TauCeti.translation Y.over t)).hom))
  obtain ⟨hz,b,hb⟩ := bigJFixed_conormal_splitting Y F i hWt V hV
  obtain ⟨fix,_⟩ := hb t
  have ca : i.left ≫ a.left = 𝟙 _ ≫ i.left := fix.trans (Category.id_comp _).symm
  exact ⟨hiso,ca⟩

/-- An intertwining comparison transports invariant splittings to the differential of a fixed embedding. -/
theorem bigJFixed_transportDifferential {X F : StackInGroupoids.{0}} {B : Scheme.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hB : IsDeligneMumford (schemeStack B))
    (p : StackInGroupoids.Hom X (schemeStack B)) (q : StackInGroupoids.Hom F (schemeStack B))
    (i : StackInGroupoids.Hom F X) (a : StackInGroupoids.Hom X X)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := F.toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
      (i.vcomp p) (q.vcomp (Pseudofunctor.StrongTrans.id (schemeStack B).toSchPseudofunctor)))
    (d : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX p) ⟶ dmBaseDifferentials hF q)
    [Epi d] (hd : DmRelativeDifferentialOnSections hB hX hB hF p q i d)
    {M : DifferentialStackModules F} (Φ : M ⟶ M) :
    let A := dmBaseDifferentials hX p
    let C := dmModulePullback i hX hF
    (∃ (D : (dmModulePullback a hX hX).obj A ≅ A) (ha : i = i.vcomp a) (E : C.obj A ≅ M),
      DmRelativeDifferentialOnSections hB hX hB hX p p a D.hom ∧
        ((dmModulePullbackCongr hX hF ha).hom.app A ≫
          (dmModulePullbackComp i a hF hX hX).inv.app A ≫ C.map D.hom) ≫ E.hom = E.hom ≫ Φ) →
    (∀ D : M ⟶ dmBaseDifferentials hF q, Epi D → Φ ≫ D = D →
      ∃ s : dmBaseDifferentials hF q ⟶ M, s ≫ D = 𝟙 _ ∧ s ≫ Φ = s) →
    ∃ (D : (dmModulePullback a hX hX).obj A ≅ A)
        (ha : i = i.vcomp a) (l : dmBaseDifferentials hF q ⟶ C.obj A),
        DmRelativeDifferentialOnSections hB hX hB hX p p a D.hom ∧ l ≫ d = 𝟙 _ ∧
        l ≫ (dmModulePullbackCongr hX hF ha).hom.app A ≫
          (dmModulePullbackComp i a hF hX hX).inv.app A ≫ C.map D.hom = l := by
  intro A C act lift
  obtain ⟨D,ha,E,hD,hE⟩ := act
  have hv := bigJFixed_invariantDifferential hX hF hB p q i a ha c d hd D.hom hD
  obtain ⟨l,h⟩ := bigJFixed_conjugateSection E d _ Φ hE hv lift
  exact ⟨D,ha,l,hD,h⟩

set_option backward.isDefEq.respectTransparency true
/-- The restriction map on étale differentials of a smooth fixed component admits a section invariant under the indicated torus point with nontrivial normal eigenvalues. -/
theorem bigJFixed_etaleSection (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv t).val ^ (j : ℤ) ≠ 1)
    (hf : (Ω[F]).IsFiniteType) :
    let hY := sm Y.scheme
    let hF := sm F.scheme
    let hS := sm S
    let p := schemeStackMap Y.structureMap
    let q := schemeStackMap F.structureMap
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    let u := schemeStackMap a.left
    let g := schemeStackMap i.left
    let C := dmModulePullback g hY hF
    let A := dmBaseDifferentials hY p
    ∀ (_cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack F.scheme).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (g.vcomp p) (q.vcomp (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor))),
    ∀ (d : C.obj A ⟶ dmBaseDifferentials hF q), Epi d → DmRelativeDifferentialOnSections hS hY hS hF p q g d →
      ∃ (D : (dmModulePullback u hY hY).obj A ≅ A)
        (ha : g = g.vcomp u) (l : dmBaseDifferentials hF q ⟶ C.obj A),
        DmRelativeDifferentialOnSections hS hY hS hY p p u D.hom ∧ l ≫ d = 𝟙 _ ∧
        l ≫ (dmModulePullbackCongr hY hF ha).hom.app A ≫
          (dmModulePullbackComp g u hF hY hY).inv.app A ≫ C.map D.hom = l := by
  intro hY hF hS p q a u g C A cell d hd hsec

  have hiso : IsIso a.left := (bigJFixed_fixedTranslation Y F i hWt V hV t).1
  have ca : i.left ≫ a.left = 𝟙 _ ≫ i.left := (bigJFixed_fixedTranslation Y F i hWt V hV t).2
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : a.left.IsOver S := ⟨a.w⟩
  let Ω := Y.scheme.relativeDifferentials ℂ
  let Φ := (Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫
    (Scheme.Modules.pullbackComp i.left a.left).inv.app Ω ≫
    (Scheme.Modules.pullback i.left).map (cotangentMap ℂ a.left)
  refine bigJFixed_transportDifferential hY hF hS p q g u cell d hsec
    ((normalChartEtaleModule F.scheme).map Φ) ?_ ?_
  · exact bigJFixed_etaleAction Y F i a ca
  · have lift := bigJFixed_realizedSection Y F i hWt V hV t ht hf ca
    dsimp only at lift
    dsimp only [Φ, Ω, a, q, hF]
    with_reducible exact lift

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.CategoryTheory.Sites.Continuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.nilpotent_closed_immersion_of_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import TauCeti.CategoryTheory.Sites.CoverPreserving

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

local notation "Charts" => (fun X : AlgSpace =>
  InducedCategory (AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)))
    (SchemeChartEtaleObjectData.object (X := StackInGroupoids.toSchPseudofunctor (ofAlgSpace X))))

/-- Continuity of the chart equivalence and its inverse in the small étale topologies. -/
@[blueprint "algebraic_space_etale_chart_lift_continuous"]
theorem algebraic_space_etale_chart_lift_continuous
    {X₀ X : AlgSpace.{u}} (j : X₀ ⟶ X)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => AlgebraicGeometry.IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i))
      j.hom) :
    let underlying (Z : AlgSpace.{u}) : Charts Z ⥤ AlgSpace.{u} :=
      { obj := fun A => A.object.V
        map := fun i => i.hom.φ
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    ∀ (e : Charts X₀ ≌ Charts X)
      (v : underlying X₀ ⟶ (Functor.const _).obj X₀)
      (v' : underlying X ⟶ (Functor.const _).obj X)
      (c : underlying X₀ ⟶ e.functor ⋙ underlying X),
      (∀ U, (v.app U).hom = homOfStrongTrans U.object.v) →
      (∀ W, (v'.app W).hom = homOfStrongTrans W.object.v) →
      (∀ U, IsPullback (c.app U) (v.app U) (v'.app (e.functor.obj U)) j) →
      e.functor.IsContinuous (schemeObjectSite (ofAlgSpace X₀).toSchPseudofunctor)
        (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) ∧
      e.inverse.IsContinuous (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        (schemeObjectSite (ofAlgSpace X₀).toSchPseudofunctor) := by
  intro underlying e v v' c hv hv' hc
  let F0 : Charts X₀ ⥤ AlgebraicSpaceEtaleObject (ofAlgSpace X₀).toSchPseudofunctor :=
    inducedFunctor _
  let F1 : Charts X ⥤ AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    inducedFunctor _
  -- The structure maps of charts are étale morphisms of algebraic spaces.
  have hvEt : ∀ U : Charts X₀, IsEtaleSpaceHom (v.app U) := by
    intro U
    obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap U.object.v
    have hα2 : homOfStrongTrans U.object.v = α := by
      rw [hα]
      ext T x
      rfl
    rw [isEtaleSpaceHom_iff, hv U, hα2, ← hα]
    exact U.object.isEtale
  have hv'Et : ∀ W : Charts X, IsEtaleSpaceHom (v'.app W) := by
    intro W
    obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap W.object.v
    have hα2 : homOfStrongTrans W.object.v = α := by
      rw [hα]
      ext T x
      rfl
    rw [isEtaleSpaceHom_iff, hv' W, hα2, ← hα]
    exact W.object.isEtale
  -- Every point of `Points (yoneda.obj T)` is a scheme point.
  have hptSurj : ∀ (T : Scheme.{u}) (pt : Points (yoneda.obj T)), ∃ t : T, schemePoint T t = pt := by
    intro T pt
    refine Points.ind (fun fp => ?_) pt
    obtain ⟨K, hK, ⟨e₀⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let e₀ : fp.S ≅ Spec (CommRingCat.of K) := e₀
    let s0 : fp.S := e₀.inv default
    let φs : fp.S ⟶ T := fp.x
    refine ⟨φs s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φs.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φs s0
  -- The map on points induced by an isomorphism is bijective.
  have hptIso : ∀ {F G : SchemePresheaf.{u}} (φ : F ⟶ G) [IsIso φ],
      Function.Bijective (Points.map φ) := by
    intro F G φ _
    refine ⟨fun x y h => ?_, fun y => ⟨Points.map (inv φ) y, ?_⟩⟩
    · have h2 := congrArg (Points.map (inv φ)) h
      simpa [← pointsMap_comp, Iso.hom_inv_id, pointsMap_id] using h2
    · rw [← pointsMap_comp, IsIso.inv_hom_id, pointsMap_id]
  -- The comparison `c` induces a bijection on points: it is, chart by chart, a nilpotent
  -- closed immersion of schemes conjugated by chart isomorphisms.
  have hcPoints : ∀ U : Charts X₀, Function.Bijective (Points.map (c.app U).hom) := by
    intro U
    let i : U.U ⟶ (e.functor.obj U).U :=
      AlgSpace.ofScheme.preimage (U.chart.inv ≫ c.app U ≫ (e.functor.obj U).chart.hom)
    have hi : AlgSpace.ofScheme.map i =
        U.chart.inv ≫ c.app U ≫ (e.functor.obj U).chart.hom :=
      AlgSpace.ofScheme.map_preimage _
    have hsq : IsPullback (AlgSpace.ofScheme.map i) (U.chart.inv ≫ v.app U)
        ((e.functor.obj U).chart.inv ≫ v'.app (e.functor.obj U)) j := by
      refine IsPullback.of_iso (hc U) U.chart (e.functor.obj U).chart (Iso.refl _) (Iso.refl _)
        ?_ ?_ ?_ ?_
      · rw [hi]; simp
      · simp
      · simp
      · simp
    obtain ⟨hci, hnil⟩ := nilpotent_closed_immersion_of_cartesian j hj _ _ i hsq
    have := hci
    have hthick : TauCeti.AlgebraicGeometry.IsThickening i :=
      TauCeti.AlgebraicGeometry.isThickening_of_isNilpotent_ker i hnil
    have := hthick
    have hbase : Function.Bijective (⇑i.base) :=
      ⟨hci.isClosedEmbedding.injective, (AlgebraicGeometry.surjective_iff i).1 inferInstance⟩
    have hiy : Function.Bijective (Points.map (yoneda.map i)) := by
      constructor
      · intro a b hab
        obtain ⟨s, rfl⟩ := hptSurj U.U a
        obtain ⟨t, rfl⟩ := hptSurj U.U b
        rw [schemePoint_map, schemePoint_map] at hab
        have h1 : i s = i t := schemePoint_injective _ hab
        have h2 : s = t := hbase.1 h1
        rw [h2]
      · intro pt
        obtain ⟨t, ht⟩ := hptSurj (e.functor.obj U).U pt
        obtain ⟨s, hs⟩ := hbase.2 t
        refine ⟨schemePoint U.U s, ?_⟩
        rw [schemePoint_map, ← ht]
        congr 1
    have hc_eq : (c.app U).hom =
        U.chart.hom.hom ≫ yoneda.map i ≫ (e.functor.obj U).chart.inv.hom := by
      have h1 : c.app U =
          U.chart.hom ≫ AlgSpace.ofScheme.map i ≫ (e.functor.obj U).chart.inv := by
        rw [hi]; simp [Category.assoc]
      rw [h1]
      rfl
    have : IsIso U.chart.hom.hom := Functor.map_isIso AlgSpace.toPresheaf U.chart.hom
    have : IsIso (e.functor.obj U).chart.inv.hom :=
      Functor.map_isIso AlgSpace.toPresheaf (e.functor.obj U).chart.inv
    have hb1 : Function.Bijective (Points.map U.chart.hom.hom) := hptIso _
    have hb3 : Function.Bijective (Points.map (e.functor.obj U).chart.inv.hom) := hptIso _
    rw [hc_eq]
    have hcomp : Points.map (U.chart.hom.hom ≫ yoneda.map i ≫
        (e.functor.obj U).chart.inv.hom) =
        Points.map (e.functor.obj U).chart.inv.hom ∘
          (Points.map (yoneda.map i) ∘ Points.map U.chart.hom.hom) := by
      funext x
      calc Points.map (U.chart.hom.hom ≫ yoneda.map i ≫ (e.functor.obj U).chart.inv.hom) x
          = Points.map (yoneda.map i ≫ (e.functor.obj U).chart.inv.hom)
              (Points.map U.chart.hom.hom x) := pointsMap_comp _ _ x
        _ = Points.map (e.functor.obj U).chart.inv.hom
              (Points.map (yoneda.map i) (Points.map U.chart.hom.hom x)) :=
            pointsMap_comp _ _ _
        _ = (Points.map (e.functor.obj U).chart.inv.hom ∘
              (Points.map (yoneda.map i) ∘ Points.map U.chart.hom.hom)) x := rfl
    rw [hcomp]
    exact hb3.comp (hiy.comp hb1)
  -- Pushforward of a pullback sieve along an equivalence is the pullback of the pushforward.
  have hpushpull : ∀ {C D : Type (u + 1)} [Category.{u + 1, u + 1} C] [Category.{u + 1, u + 1} D]
      (e' : C ≌ D) {X Y : C} (f : Y ⟶ X) (S : Sieve X),
      (S.pullback f).functorPushforward e'.functor =
        (S.functorPushforward e'.functor).pullback (e'.functor.map f) := by
    intro C D _ _ e' X Y f S
    ext Z t
    rw [Sieve.mem_functorPushforward_functor]
    show S ((e'.inverse.map t ≫ e'.unitInv.app Y) ≫ f) ↔
      S.functorPushforward e'.functor (t ≫ e'.functor.map f)
    rw [Sieve.mem_functorPushforward_functor, Functor.map_comp, Category.assoc, Category.assoc]
    have hnat : e'.inverse.map t ≫ e'.unitInv.app Y ≫ f =
        e'.inverse.map t ≫ e'.inverse.map (e'.functor.map f) ≫ e'.unitInv.app X := by
      congr 1
      exact (e'.unitInv.naturality f).symm
    rw [hnat]
  -- A functor sending generators to generators and commuting with sieve pullbacks is
  -- cover-preserving for generated topologies.
  have hcovGen : ∀ {C D : Type (u + 1)} [Category.{u + 1, u + 1} C] [Category.{u + 1, u + 1} D]
      (F : C ⥤ D) (J0 : Precoverage C) (K : GrothendieckTopology D),
      (∀ {V : C} {R : Presieve V}, R ∈ J0 V → Sieve.generate (R.map F) ∈ K (F.obj V)) →
      (∀ {X Y : C} (f : Y ⟶ X) (S : Sieve X),
        (S.pullback f).functorPushforward F = (S.functorPushforward F).pullback (F.map f)) →
      CoverPreserving J0.toGrothendieck K F := by
    intro C D _ _ F J0 K hgen hpp
    refine ⟨?_⟩
    intro U S hS
    rw [Precoverage.mem_toGrothendieck_iff] at hS
    induction hS with
    | of X R hR =>
        rw [← Sieve.generate_map_eq_functorPushforward]
        exact hgen hR
    | top X => simp
    | pullback X S _ Y f ih =>
        rw [hpp f S]
        exact K.pullback_stable _ ih
    | transitive X S R _ _ ihS ihR =>
        exact K.functorPushforward_transitive F ihS ihR
  -- Composition of presieve maps.
  have hmapcomp : ∀ {C D E : Type (u + 1)} [Category.{u + 1, u + 1} C]
      [Category.{u + 1, u + 1} D] [Category.{u + 1, u + 1} E]
      (F : C ⥤ D) (G : D ⥤ E) {X : C} (R : Presieve X), (R.map F).map G = R.map (F ⋙ G) := by
    intro C D E _ _ _ F G X R
    funext Y g
    apply propext
    constructor
    · intro h
      obtain ⟨Z, hZ, g', hg', hfg'⟩ := Presieve.map_iff.1 h
      subst hZ
      simp only [eqToHom_refl, Category.id_comp] at hfg'
      obtain ⟨Z', hZ', f, hf, hfg⟩ := Presieve.map_iff.1 hg'
      subst hZ'
      simp only [eqToHom_refl, Category.id_comp] at hfg
      apply Presieve.map_iff.2
      exact ⟨Z', rfl, f, hf, by simp [hfg, hfg']⟩
    · intro h
      obtain ⟨Z, hZ, f, hf, hfg⟩ := Presieve.map_iff.1 h
      subst hZ
      simp only [eqToHom_refl, Category.id_comp] at hfg
      rw [← hfg]
      exact Presieve.map_map (Presieve.map_map hf)
  -- Forward transfer of covering presieves.
  have hgenFwd : ∀ {V : Charts X₀} {R : Presieve V},
      R ∈ (etalePrecoverage (ofAlgSpace X₀).toSchPseudofunctor).comap F0 V →
      Sieve.generate (R.map e.functor) ∈
        schemeObjectSite (ofAlgSpace X).toSchPseudofunctor (e.functor.obj V) := by
    intro V R hR
    have hmem : R.map e.functor ∈
        (etalePrecoverage (ofAlgSpace X).toSchPseudofunctor).comap F1 (e.functor.obj V) := by
      rw [Precoverage.mem_comap_iff] at hR ⊢
      rw [hmapcomp, etalePrecoverage_mem_iff] at ⊢
      rw [etalePrecoverage_mem_iff] at hR
      obtain ⟨het, hsurj⟩ := hR
      constructor
      · intro W g hg
        obtain ⟨A, hA, f, hf, hfg⟩ := Presieve.map_iff.1 hg
        subst hA
        simp only [eqToHom_refl, Category.id_comp] at hfg
        rw [← hfg]
        apply isEtaleSpaceHom_of_comp ((underlying X).map (e.functor.map f)) (v'.app (e.functor.obj V))
        · exact hv'Et _
        · have hnat := v'.naturality (e.functor.map f)
          rw [hnat]
          simpa using hv'Et (e.functor.obj A)
      · intro x'
        obtain ⟨x, hx⟩ := (hcPoints V).2 x'
        obtain ⟨W0, f0, hf0, y, hy⟩ := hsurj x
        obtain ⟨A, hA, f, hf, hfg⟩ := Presieve.map_iff.1 hf0
        subst hA
        simp only [eqToHom_refl, Category.id_comp] at hfg
        rw [← hfg] at hy
        refine ⟨F1.obj (e.functor.obj A), (e.functor ⋙ F1).map f, Presieve.map_map hf,
          Points.map (c.app A).hom y, ?_⟩
        have hcomp : (c.app A).hom ≫ (EtaleSiteHom.φ ((e.functor ⋙ F1).map f)).hom =
            (EtaleSiteHom.φ (F0.map f)).hom ≫ (c.app V).hom :=
          congrArg (fun φ => φ.hom) (c.naturality f).symm
        calc Points.map (EtaleSiteHom.φ ((e.functor ⋙ F1).map f)).hom
              (Points.map (c.app A).hom y)
            = Points.map (c.app V).hom (Points.map (EtaleSiteHom.φ (F0.map f)).hom y) := by
              rw [← pointsMap_comp, ← pointsMap_comp, hcomp]
          _ = Points.map (c.app V).hom x := by rw [hy]
          _ = x' := hx
    exact Precoverage.generate_mem_toGrothendieck hmem
  -- Inverse transfer of covering presieves, via `c` composed with the counit.
  have hgenInv : ∀ {W : Charts X} {R : Presieve W},
      R ∈ (etalePrecoverage (ofAlgSpace X).toSchPseudofunctor).comap F1 W →
      Sieve.generate (R.map e.inverse) ∈
        schemeObjectSite (ofAlgSpace X₀).toSchPseudofunctor (e.inverse.obj W) := by
    intro W R hR
    have hdPoints : ∀ B : Charts X, Function.Bijective
        (Points.map (c.app (e.inverse.obj B) ≫ (underlying X).map (e.counit.app B)).hom) := by
      intro B
      have : IsIso (e.counit.app B) := inferInstance
      have : IsIso ((underlying X).map (e.counit.app B)) :=
        Functor.map_isIso (underlying X) _
      have : IsIso ((underlying X).map (e.counit.app B)).hom :=
        Functor.map_isIso AlgSpace.toPresheaf _
      have hb : Function.Bijective
          (Points.map ((underlying X).map (e.counit.app B)).hom) := hptIso _
      have hcomp : Points.map (c.app (e.inverse.obj B) ≫
          (underlying X).map (e.counit.app B)).hom =
          Points.map ((underlying X).map (e.counit.app B)).hom ∘
            Points.map (c.app (e.inverse.obj B)).hom := by
        funext x
        exact pointsMap_comp _ _ x
      rw [hcomp]
      exact hb.comp (hcPoints _)
    have hmem : R.map e.inverse ∈
        (etalePrecoverage (ofAlgSpace X₀).toSchPseudofunctor).comap F0 (e.inverse.obj W) := by
      rw [Precoverage.mem_comap_iff] at hR ⊢
      rw [hmapcomp, etalePrecoverage_mem_iff] at ⊢
      rw [etalePrecoverage_mem_iff] at hR
      obtain ⟨het, hsurj⟩ := hR
      constructor
      · intro B g hg
        obtain ⟨B₀, hB₀, g₀, hg₀, hfg⟩ := Presieve.map_iff.1 hg
        subst hB₀
        simp only [eqToHom_refl, Category.id_comp] at hfg
        rw [← hfg]
        apply isEtaleSpaceHom_of_comp ((underlying X₀).map (e.inverse.map g₀)) (v.app (e.inverse.obj W))
        · exact hvEt _
        · have hnat := v.naturality (e.inverse.map g₀)
          rw [hnat]
          simpa using hvEt (e.inverse.obj B₀)
      · intro x0
        obtain ⟨B0, g0, hg0, y, hy⟩ := hsurj
          (Points.map (c.app (e.inverse.obj W) ≫ (underlying X).map (e.counit.app W)).hom x0)
        obtain ⟨B, hB, g, hg, hfg⟩ := Presieve.map_iff.1 hg0
        subst hB
        simp only [eqToHom_refl, Category.id_comp] at hfg
        rw [← hfg] at hy
        obtain ⟨y0, hy0⟩ := (hdPoints B).2 y
        refine ⟨F0.obj (e.inverse.obj B), (e.inverse ⋙ F0).map g, Presieve.map_map hg, y0, ?_⟩
        apply (hdPoints W).1
        have h2' : (underlying X).map (e.functor.map (e.inverse.map g)) ≫
            (underlying X).map (e.counit.app W) =
            (underlying X).map (e.counit.app B) ≫ (underlying X).map g := by
          have h2 := congrArg (underlying X).map (e.counit.naturality g)
          simpa only [Functor.map_comp, Functor.comp_map, Functor.id_map] using h2
        have hδnat : (underlying X₀).map (e.inverse.map g) ≫
            (c.app (e.inverse.obj W) ≫ (underlying X).map (e.counit.app W)) =
            (c.app (e.inverse.obj B) ≫ (underlying X).map (e.counit.app B)) ≫
              (underlying X).map g :=
          calc (underlying X₀).map (e.inverse.map g) ≫
                (c.app (e.inverse.obj W) ≫ (underlying X).map (e.counit.app W))
              = ((underlying X₀).map (e.inverse.map g) ≫ c.app (e.inverse.obj W)) ≫
                  (underlying X).map (e.counit.app W) := (Category.assoc _ _ _).symm
            _ = (c.app (e.inverse.obj B) ≫
                  (underlying X).map (e.functor.map (e.inverse.map g))) ≫
                  (underlying X).map (e.counit.app W) := by
                rw [c.naturality (e.inverse.map g)]
                rfl
            _ = c.app (e.inverse.obj B) ≫
                  ((underlying X).map (e.functor.map (e.inverse.map g)) ≫
                    (underlying X).map (e.counit.app W)) := Category.assoc _ _ _
            _ = c.app (e.inverse.obj B) ≫
                  ((underlying X).map (e.counit.app B) ≫ (underlying X).map g) := by
                rw [h2']
            _ = (c.app (e.inverse.obj B) ≫ (underlying X).map (e.counit.app B)) ≫
                  (underlying X).map g := (Category.assoc _ _ _).symm
        have hcomp : (EtaleSiteHom.φ ((e.inverse ⋙ F0).map g)).hom ≫
            (c.app (e.inverse.obj W) ≫ (underlying X).map (e.counit.app W)).hom =
            (c.app (e.inverse.obj B) ≫ (underlying X).map (e.counit.app B)).hom ≫
              ((underlying X).map g).hom :=
          congrArg (fun φ => φ.hom) hδnat
        calc Points.map (c.app (e.inverse.obj W) ≫ (underlying X).map (e.counit.app W)).hom
              (Points.map (EtaleSiteHom.φ ((e.inverse ⋙ F0).map g)).hom y0)
            = Points.map ((underlying X).map g).hom
                (Points.map (c.app (e.inverse.obj B) ≫ (underlying X).map (e.counit.app B)).hom y0) := by
              rw [← pointsMap_comp, ← pointsMap_comp, hcomp]
          _ = Points.map ((underlying X).map g).hom y := by rw [hy0]
          _ = Points.map (c.app (e.inverse.obj W) ≫ (underlying X).map (e.counit.app W)).hom x0 :=
              hy
    exact Precoverage.generate_mem_toGrothendieck hmem
  constructor
  · exact Functor.isContinuous_iff_coverPreserving.2
      (hcovGen e.functor ((etalePrecoverage (ofAlgSpace X₀).toSchPseudofunctor).comap F0)
        (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) hgenFwd (hpushpull e))
  · exact Functor.isContinuous_iff_coverPreserving.2
      (hcovGen e.inverse ((etalePrecoverage (ofAlgSpace X).toSchPseudofunctor).comap F1)
        (schemeObjectSite (ofAlgSpace X₀).toSchPseudofunctor) hgenInv (hpushpull e.symm))

end HodgeAtoms.Stack

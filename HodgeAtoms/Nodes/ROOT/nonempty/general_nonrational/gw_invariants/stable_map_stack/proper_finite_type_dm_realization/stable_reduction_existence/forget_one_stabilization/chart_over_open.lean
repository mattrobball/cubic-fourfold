module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.AlgebraicGeometry.Constructions.GradedSectionRingMap
import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjUniversal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.invertible_sheaf_invertible_module
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.degree_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.chart_ring_base_change

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite DirectSum
open MonoidalCategory MvPolynomial
open TauCeti.AlgebraicGeometry
open Stacks.GradedSections Stacks.TensorPowers Stacks.AmpleFiniteAvoidance
open Stacks.AlgebraicGeometry.ProjChartFromRatios
open Stacks.AlgebraicGeometry.GradedSectionRingMap

universe u

namespace HodgeAtoms

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- Pulling back sections along an open immersion is bijective on opens in its image. -/
private theorem bijective_pullbackSections_of_le_opensRange {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : X.Modules) (U : X.Opens) (hU : U ≤ f.opensRange) :
    Function.Bijective (f.pullbackSections M U) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) M
  set α := ((Scheme.Modules.restrictAdjunction f).leftAdjointUniq
    (Scheme.Modules.pullbackPushforwardAdjunction f)).app M with hα
  have h2 : ⇑(f.pullbackSections M U) = (fun x => α.hom.app (f ⁻¹ᵁ U) x) ∘
      fun s => ((Scheme.Modules.restrictAdjunction f).unit.app M).app U s := by
    funext s
    rw [Scheme.Hom.pullbackSections_apply, ← h]
    rfl
  rw [h2]
  refine Function.Bijective.comp ?_ ?_
  · refine Function.bijective_iff_has_inverse.2 ⟨fun y => α.inv.app (f ⁻¹ᵁ U) y, fun x => ?_,
      fun y => ?_⟩
    · exact congrArg (fun k => (Scheme.Modules.Hom.app k (f ⁻¹ᵁ U)) x) α.hom_inv_id
    · exact congrArg (fun k => (Scheme.Modules.Hom.app k (f ⁻¹ᵁ U)) y) α.inv_hom_id
  · have heq : f ''ᵁ f ⁻¹ᵁ U = U := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.2 hU]
    have hiso : ∀ {A B : X.Opens} (i : A ≤ B) (j : B ≤ A) (z : Γ(M, B)),
        M.presheaf.map (homOfLE j).op (M.presheaf.map (homOfLE i).op z) = z := by
      intro A B i j z
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      refine (congrArg (fun k => M.presheaf.map k z) (Subsingleton.elim _ (𝟙 _))).trans ?_
      rw [M.presheaf.map_id]
      rfl
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    exact Function.bijective_iff_has_inverse.2
      ⟨fun y => M.presheaf.map (homOfLE heq.ge).op y, fun x => hiso _ _ x, fun y => hiso _ _ y⟩

/-- Functions of the base on an open of the curve, read on the family over an affine open. -/
private theorem appLE_fromSpec {C S : Scheme.{u}} (π : C ⟶ S) (U : S.Opens) (hU : IsAffineOpen U)
    (W : C.Opens) (hW : W ≤ π ⁻¹ᵁ U) (W' : (pullback π hU.fromSpec).Opens)
    (hW' : W' ≤ pullback.fst π hU.fromSpec ⁻¹ᵁ W) :
    π.appLE U W hW ≫ (pullback.fst π hU.fromSpec).appLE W W' hW' =
      (Scheme.ΓSpecIso Γ(S, U)).inv ≫ (pullback.snd π hU.fromSpec).appLE ⊤ W' le_top := by
  rw [Scheme.Hom.appLE_comp_appLE]
  have h : pullback.fst π hU.fromSpec ≫ π = pullback.snd π hU.fromSpec ≫ hU.fromSpec :=
    pullback.condition
  simp only [h]
  rw [Scheme.Hom.comp_appLE, hU.fromSpec_app_self, Category.assoc]
  exact congrArg (_ ≫ ·) (Scheme.Hom.map_appLE _ _ _)

/-- On a genus zero prestable family, with a line bundle of nonnegative degree on every component
and positive total degree, take an affine open `U` of the base and a basis `b` of the direct image
over `U`. The nonvanishing opens of the basis sections cover the curve over `U`; the ring of
functions on each is generated over the base by the ratios of the basis sections, is flat and
finitely presented, and commutes with affine base change. -/
theorem genusZero_chart_over_affineOpen {C S : Scheme.{u}} (π : C ⟶ S) [PrestableFamily π]
    (hgenus : Stack.GenusZero π) (L : InvertibleSheaf C)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C L.obj]
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)))
    (hpos : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (pullback.fst π s)).obj L))
    (U : S.Opens) (hU : IsAffineOpen U) {r : ℕ}
    (b : Module.Basis (Fin r) Γ(S, U) Γ((Scheme.Modules.pushforward π).obj L.obj, U)) :
    let β : Fin r → Γ(L.obj, π ⁻¹ᵁ U) := fun i => b i
    let V : Fin r → C.Opens := fun i => L.obj.nonvanishingLocus (β i)
    π ⁻¹ᵁ U ≤ ⨆ i, V i ∧ ∀ i, ∃ hV : V i ≤ π ⁻¹ᵁ U,
      (∃ q : Fin r → Γ(C, V i),
        (∀ j, q j • (L.obj.presheaf.map (homOfLE hV).op (β i) : Γ(L.obj, V i)) =
          (L.obj.presheaf.map (homOfLE hV).op (β j) : Γ(L.obj, V i))) ∧
        (π.appLE U (V i) hV).hom.Flat ∧ (π.appLE U (V i) hV).hom.FinitePresentation ∧
        Function.Surjective (eval₂Hom (π.appLE U (V i) hV).hom q)) ∧
      ∀ {R' : Type u} [CommRing R'] (α : Γ(S, U) ⟶ .of R') {C' : Scheme.{u}} (g' : C' ⟶ C)
        (π' : C' ⟶ Spec (.of R')),
        IsPullback g' π' π (Spec.map α ≫ hU.fromSpec) →
        IsPushout (α ≫ (Scheme.ΓSpecIso (.of R')).inv) (π.appLE U (V i) hV)
          (π'.appLE ⊤ (g' ⁻¹ᵁ V i) le_top) (g'.app (V i)) := by
  intro β V
  set ι := pullback.fst π hU.fromSpec with hι
  set πU := pullback.snd π hU.fromSpec with hπU
  have : PrestableFamily πU := inferInstance
  have hgenus' : Stack.GenusZero πU :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π hU.fromSpec) hgenus
  set L' : InvertibleSheaf (pullback π hU.fromSpec) := (InvertibleSheaf.pullback ι).obj L with hL'
  set M' := (Scheme.Modules.pullback ι).obj L.obj with hM'
  letI : Stacks.Ample.IsInvertibleModule (pullback π hU.fromSpec) M' :=
    invertibleSheaf_isInvertibleModule L'
  letI : Stacks.Ample.IsInvertibleModule (pullback π hU.fromSpec) L'.obj :=
    invertibleSheaf_isInvertibleModule L'
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (pullback π hU.fromSpec) M' :=
    L'.property
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (pullback π hU.fromSpec) L'.obj :=
    L'.property
  have hnonneg' := componentDegree_nonneg_of_isPullback (IsPullback.of_hasPullback π hU.fromSpec)
    L hnonneg
  have hpos' := one_le_eulerDegree_of_isPullback (IsPullback.of_hasPullback π hU.fromSpec)
    L hpos
  have hrange : ι.opensRange = π ⁻¹ᵁ U := by
    apply Opens.ext
    change Set.range ι = π ⁻¹' (U : Set S)
    rw [Scheme.Pullback.range_fst, hU.range_fromSpec]
  have htop : ι ⁻¹ᵁ (π ⁻¹ᵁ U) = ⊤ := by
    rw [← hrange]
    exact ι.preimage_opensRange
  let e : Γ(L.obj, π ⁻¹ᵁ U) → Γ(M', ⊤) := fun x =>
    M'.presheaf.map (eqToHom htop.symm).op (ι.pullbackSections L.obj (π ⁻¹ᵁ U) x)
  have he : Function.Bijective e := by
    have : IsIso (M'.presheaf.map (eqToHom htop.symm).op) := inferInstance
    exact (ConcreteCategory.bijective_of_isIso (M'.presheaf.map (eqToHom htop.symm).op)).comp
      (bijective_pullbackSections_of_le_opensRange ι L.obj _ hrange.ge)
  letI : Module Γ(S, U) Γ(M', ⊤) :=
    Module.compHom _ ((Scheme.ΓSpecIso Γ(S, U)).inv ≫ πU.appTop).hom
  have hscalar : ∀ c : Γ(S, U), (pullback π hU.fromSpec).presheaf.map (eqToHom htop.symm).op
      (ι.app (π ⁻¹ᵁ U) (π.app U c)) = πU.appTop ((Scheme.ΓSpecIso Γ(S, U)).inv c) := by
    intro c
    have h := congrArg (fun k => k.hom c) (appLE_fromSpec π U hU (π ⁻¹ᵁ U) le_rfl ⊤ htop.ge)
    have h2 : πU.appLE ⊤ ⊤ le_top = πU.appTop := (Scheme.Hom.app_eq_appLE πU).symm
    rw [h2, ← Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE] at h
    exact h
  have he_add : ∀ x y : Γ(L.obj, π ⁻¹ᵁ U), e (x + y) = e x + e y := fun x y => by
    simp only [e, map_add]
  have he_smul : ∀ (c : Γ(S, U)) (x : Γ(L.obj, π ⁻¹ᵁ U)), e (π.app U c • x) = c • e x := by
    intro c x
    change M'.presheaf.map (eqToHom htop.symm).op (ι.pullbackSections L.obj (π ⁻¹ᵁ U)
      (π.app U c • x)) = πU.appTop ((Scheme.ΓSpecIso Γ(S, U)).inv c) • e x
    refine (congrArg _ ((ι.pullbackSections L.obj (π ⁻¹ᵁ U)).map_smulₛₗ _ _)).trans ?_
    rw [Scheme.Modules.map_smul]
    exact congrArg (· • e x) (hscalar c)
  let f : Γ((Scheme.Modules.pushforward π).obj L.obj, U) →ₗ[Γ(S, U)] Γ(M', ⊤) :=
    { toFun := fun x => e x
      map_add' := fun x y => he_add x y
      map_smul' := fun c x => he_smul c x }
  let e' : Γ((Scheme.Modules.pushforward π).obj L.obj, U) ≃ₗ[Γ(S, U)] Γ(M', ⊤) :=
    LinearEquiv.ofBijective f he
  let b' : Module.Basis (Fin r) Γ(S, U) Γ(M', ⊤) := b.map e'
  have hb' : ∀ j, b' j = e (β j) := fun j => rfl
  have hnvb : ∀ j, M'.nonvanishingLocus (b' j) = ι ⁻¹ᵁ V j := by
    intro j
    rw [hb']
    refine (Scheme.Modules.nonvanishingLocus_map _ _).trans ?_
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections, top_inf_eq]
  have hVU : ∀ j, V j ≤ π ⁻¹ᵁ U := fun j => L.obj.nonvanishingLocus_le _
  refine ⟨?_, fun i => ⟨hVU i, ?_⟩⟩
  · have hcov := genusZero_iSup_nonvanishingLocus_eq_top πU hgenus' L' hnonneg' (fun j => b' j)
      b'.span_eq
    replace hcov : (⨆ j, M'.nonvanishingLocus (b' j) : (pullback π hU.fromSpec).Opens) = ⊤ := hcov
    intro x hx
    rw [← hrange] at hx
    obtain ⟨y, rfl⟩ := hx
    have hy : y ∈ (⨆ j, M'.nonvanishingLocus (b' j) : (pullback π hU.fromSpec).Opens) := by
      rw [hcov]
      trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 hy
    rw [hnvb] at hj
    exact Opens.mem_iSup.2 ⟨j, hj⟩
  have : IsIso (ι.app (V i)) := ι.isIso_app _ ((hVU i).trans hrange.ge)
  set a := asIso (ι.app (V i)) with ha
  have hρ : π.appLE U (V i) (hVU i) ≫ ι.app (V i) =
      (Scheme.ΓSpecIso Γ(S, U)).inv ≫ πU.appLE ⊤ (ι ⁻¹ᵁ V i) le_top := by
    rw [Scheme.Hom.app_eq_appLE]
    exact appLE_fromSpec π U hU (V i) (hVU i) _ le_rfl
  have hρ' : π.appLE U (V i) (hVU i) =
      ((Scheme.ΓSpecIso Γ(S, U)).inv ≫ πU.appLE ⊤ (ι ⁻¹ᵁ V i) le_top) ≫ a.inv := by
    rw [← hρ, Category.assoc]
    change _ = _ ≫ a.hom ≫ a.inv
    rw [a.hom_inv_id, Category.comp_id]
  letI : Algebra Γ(S, U) (sectionRing M') :=
    ((degreeZeroHom M').comp ((Scheme.ΓSpecIso Γ(S, U)).inv ≫ πU.appTop).hom).toAlgebra
  have key : ∀ (W : (pullback π hU.fromSpec).Opens), W = M'.nonvanishingLocus (b' i) →
      ∃ q' : Fin r → Γ(pullback π hU.fromSpec, W),
        (∀ j, q' j • (M'.presheaf.map (homOfLE le_top).op (b' i) : Γ(M', W)) =
          (M'.presheaf.map (homOfLE le_top).op (b' j) : Γ(M', W))) ∧
        ((Scheme.ΓSpecIso Γ(S, U)).inv ≫ πU.appLE ⊤ W le_top).hom.Flat ∧
        ((Scheme.ΓSpecIso Γ(S, U)).inv ≫ πU.appLE ⊤ W le_top).hom.FinitePresentation ∧
        Function.Surjective
          (eval₂Hom ((Scheme.ΓSpecIso Γ(S, U)).inv ≫ πU.appLE ⊤ W le_top).hom q') := by
    intro W hW
    subst hW
    choose q' hq' using fun j => exists_smul_restriction_eq M' (b' i) (b' j)
    have h := genusZero_chart_ring πU hgenus' L' hnonneg' hpos' b' _ (fun _ => rfl) i q' hq'
    exact ⟨q', hq', h.1, h.2.1, h.2.2.1⟩
  obtain ⟨q', hq', hflat, hfp, hsurj⟩ := key (ι ⁻¹ᵁ V i) (hnvb i).symm
  refine ⟨?_, ?_⟩
  · refine ⟨fun j => a.inv (q' j), fun j => ?_, ?_, ?_, ?_⟩
    · have hnat : ∀ w : Γ(L.obj, π ⁻¹ᵁ U),
          ι.pullbackSections L.obj (V i) (L.obj.presheaf.map (homOfLE (hVU i)).op w) =
            (M'.presheaf.map (homOfLE le_top).op (e w) : Γ(M', ι ⁻¹ᵁ V i)) := by
        intro w
        have h1 : ι.pullbackSections L.obj (V i) (L.obj.presheaf.map (homOfLE (hVU i)).op w) =
            M'.presheaf.map (homOfLE (ι.preimage_mono (hVU i))).op
              (ι.pullbackSections L.obj (π ⁻¹ᵁ U) w) := by
          rw [Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply]
          exact ConcreteCategory.congr_hom
            (((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app L.obj).mapPresheaf.naturality
              (homOfLE (hVU i)).op) w
        rw [h1]
        change _ = (M'.presheaf.map (eqToHom htop.symm).op ≫
          M'.presheaf.map (homOfLE le_top).op) (ι.pullbackSections L.obj (π ⁻¹ᵁ U) w)
        rw [← Functor.map_comp]
        rfl
      apply (bijective_pullbackSections_of_le_opensRange ι L.obj (V i)
        ((hVU i).trans hrange.ge)).injective
      rw [map_smulₛₗ, hnat, hnat]
      have hq : ι.app (V i) (a.inv (q' j)) = q' j :=
        congrArg (fun k => k.hom (q' j)) a.inv_hom_id
      exact (congrArg (fun c => c • (M'.presheaf.map (homOfLE le_top).op (e (β i)) :
        Γ(M', ι ⁻¹ᵁ V i))) hq).trans (hq' j)
    · rw [hρ', CommRingCat.hom_comp]
      exact RingHom.Flat.comp hflat
        (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso a.inv))
    · rw [hρ', CommRingCat.hom_comp]
      exact RingHom.FinitePresentation.comp
        (RingHom.FinitePresentation.of_bijective (ConcreteCategory.bijective_of_isIso a.inv)) hfp
    · have h : eval₂Hom (π.appLE U (V i) (hVU i)).hom (fun j => a.inv (q' j)) =
          a.inv.hom.comp (eval₂Hom
            ((Scheme.ΓSpecIso Γ(S, U)).inv ≫ πU.appLE ⊤ (ι ⁻¹ᵁ V i) le_top).hom q') := by
        refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
        · rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, hρ']
          rfl
        · rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
      rw [h]
      exact (ConcreteCategory.bijective_of_isIso a.inv).surjective.comp hsurj
  · intro R' _ α C' g' π' hC'
    letI : Algebra Γ(S, U) R' := α.hom.toAlgebra
    have hD : IsPullback (pullback.fst πU (Spec.map α) ≫ ι) (pullback.snd πU (Spec.map α)) π
        (Spec.map α ≫ hU.fromSpec) :=
      (IsPullback.of_hasPullback πU (Spec.map α)).paste_horiz
        (IsPullback.of_hasPullback π hU.fromSpec)
    set θ := hC'.isoIsPullback _ _ hD with hθ
    have hθ1 : θ.hom ≫ pullback.fst πU (Spec.map α) ≫ ι = g' := hC'.isoIsPullback_hom_fst _ _ hD
    have hθ2 : θ.hom ≫ pullback.snd πU (Spec.map α) = π' := hC'.isoIsPullback_hom_snd _ _ hD
    have key2 : ∀ (W : (pullback π hU.fromSpec).Opens), W = M'.nonvanishingLocus (b' i) →
        IsPushout α ((Scheme.ΓSpecIso Γ(S, U)).inv ≫ πU.appLE ⊤ W le_top)
          ((Scheme.ΓSpecIso (.of R')).inv ≫
            (pullback.snd πU (Spec.map α)).appLE ⊤ (pullback.fst πU (Spec.map α) ⁻¹ᵁ W) le_top)
          ((pullback.fst πU (Spec.map α)).app W) := by
      intro W hW
      subst hW
      exact genusZero_chart_ring_isPushout (R' := R') πU hgenus' L' hnonneg' hpos' b' i
    have hW : g' ⁻¹ᵁ V i = θ.hom ⁻¹ᵁ (pullback.fst πU (Spec.map α) ⁻¹ᵁ (ι ⁻¹ᵁ V i)) := by
      rw [← hθ1]
      rfl
    have : IsIso (θ.hom.appLE (pullback.fst πU (Spec.map α) ⁻¹ᵁ (ι ⁻¹ᵁ V i)) (g' ⁻¹ᵁ V i)
        hW.le) := by
      have : IsIso (homOfLE hW.le) := by
        rw [show homOfLE hW.le = eqToHom hW from rfl]
        infer_instance
      unfold Scheme.Hom.appLE
      infer_instance
    refine IsPushout.of_iso (key2 (ι ⁻¹ᵁ V i) (hnvb i).symm) (Iso.refl _)
      (Scheme.ΓSpecIso (.of R')).symm a.symm
      (asIso (θ.hom.appLE (pullback.fst πU (Spec.map α) ⁻¹ᵁ (ι ⁻¹ᵁ V i)) (g' ⁻¹ᵁ V i) hW.le))
      ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp]
      rfl
    · rw [Iso.refl_hom, Category.id_comp]
      exact hρ'.symm
    · change ((Scheme.ΓSpecIso (.of R')).inv ≫ _) ≫ θ.hom.appLE _ _ _ =
        (Scheme.ΓSpecIso (.of R')).inv ≫ π'.appLE ⊤ (g' ⁻¹ᵁ V i) le_top
      rw [Category.assoc]
      refine congrArg (_ ≫ ·) ((Scheme.Hom.appLE_comp_appLE θ.hom
        (pullback.snd πU (Spec.map α)) ⊤ _ _ le_top hW.le).trans ?_)
      simp only [hθ2]
    · change (pullback.fst πU (Spec.map α)).app (ι ⁻¹ᵁ V i) ≫ θ.hom.appLE _ _ _ =
        a.inv ≫ g'.app (V i)
      rw [Iso.eq_inv_comp]
      change ι.app (V i) ≫ (pullback.fst πU (Spec.map α)).app (ι ⁻¹ᵁ V i) ≫
        θ.hom.appLE _ _ _ = g'.app (V i)
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE,
        Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      simp only [Category.assoc, hθ1]

end HodgeAtoms

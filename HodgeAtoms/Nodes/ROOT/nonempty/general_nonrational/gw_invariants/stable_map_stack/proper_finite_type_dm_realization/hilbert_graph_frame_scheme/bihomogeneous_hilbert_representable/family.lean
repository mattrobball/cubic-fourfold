module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.correspondence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.family_of_closed_immersion_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.fibre_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_fiber_condition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
public import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.FibreHilbert
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotOverSpace.Hilbert
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.Basic
import StacksFrontier.AlgebraicGeometry.Quot.PolarizedHilbertFunctionComparison
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Basic
import StacksFrontier.AlgebraicGeometry.AmpleWire.UnitStalk
import TauCeti.CategoryTheory.Comma.Over
import Hironaka.Scheme.ProjectiveBundle.Proper

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace
open CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- **Kernel of the fibre over a field point.** For a flat, proper, locally finitely presented
family over `T` cut out by `J`, the kernel of the composite of the geometric-fibre map with the
base-changed graph embedding is the pullback along the field-point map of the ideal pushed
forward along the graph embedding. -/
theorem ker_fibreComp_eq_comap {V Wv T : Scheme.{u}} (wv : Wv ⟶ V) {n : ℕ}
    (i : Wv ⟶ projectiveSpaceOver n V) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv) (t : T ⟶ V)
    (J : (pullback t wv).IdealSheafData)
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ T)
    (e : pullback (J.subschemeι ≫ pullback.fst t wv) s ⟶ pullback wv (s ≫ t))
    (he₁ : e ≫ pullback.fst wv (s ≫ t) =
      pullback.fst (J.subschemeι ≫ pullback.fst t wv) s ≫ J.subschemeι ≫ pullback.snd t wv)
    (he₂ : e ≫ pullback.snd wv (s ≫ t) = pullback.snd (J.subschemeι ≫ pullback.fst t wv) s) :
    (e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t)).ker =
      (J.map (graphEmbedding wv i hi t)).comap (projectiveSpaceOverMap n s) := by
  obtain ⟨θ, hθι, hθstr⟩ := exists_iso_subscheme_map_graphEmbedding wv i hi t J
  have hι_str : (pullbackSymmetry wv (s ≫ t)).hom ≫
        graphEmbedding wv i hi (s ≫ t) ≫
          (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)) = pullback.snd wv (s ≫ t) := by
    rw [graphEmbedding_structure, pullbackSymmetry_hom_comp_fst]
  have hι_map : (pullbackSymmetry wv (s ≫ t)).hom ≫
        graphEmbedding wv i hi (s ≫ t) ≫ projectiveSpaceOverMap n (s ≫ t) =
          pullback.fst wv (s ≫ t) ≫ i := by
    rw [graphEmbedding_map, ← Category.assoc, pullbackSymmetry_hom_comp_snd]
  have heq : (e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t)) ≫
        (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)) =
          pullback.snd (J.subschemeι ≫ pullback.fst t wv) s := by
    simp only [Category.assoc]
    rw [hι_str, he₂]
  have hcomm : (pullback.fst (J.subschemeι ≫ pullback.fst t wv) s ≫ θ.hom) ≫
        (J.map (graphEmbedding wv i hi t)).subschemeι =
      (e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t)) ≫
        projectiveSpaceOverMap n s := by
    apply (isPullback_projectiveSpaceOverMap n t).hom_ext
    · simp only [Category.assoc]
      rw [reassoc_of% hθι, graphEmbedding_map wv i hi t, projectiveSpaceOverMap_comp n s t,
        hι_map, reassoc_of% he₁]
    · simp only [Category.assoc]
      have hw : projectiveSpaceOverMap n s ≫ (projectiveSpaceOver n T ↘ T) =
          (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)) ≫ s :=
        (isPullback_projectiveSpaceOverMap n s).w
      show pullback.fst (J.subschemeι ≫ pullback.fst t wv) s ≫
          θ.hom ≫ (J.map (graphEmbedding wv i hi t)).subschemeι ≫ (projectiveSpaceOver n T ↘ T) =
        e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t) ≫
          projectiveSpaceOverMap n s ≫ (projectiveSpaceOver n T ↘ T)
      rw [hθstr, pullback.condition, hw, reassoc_of% hι_str, reassoc_of% he₂]
  have houter0 := IsPullback.paste_horiz
    (IsPullback.of_hasPullback (J.subschemeι ≫ pullback.fst t wv) s)
    (IsPullback.of_horiz_isIso (fst := θ.hom) (g := 𝟙 T)
      ⟨by rw [Category.comp_id]; exact hθstr⟩)
  rw [Category.comp_id] at houter0
  have houter : IsPullback (pullback.fst (J.subschemeι ≫ pullback.fst t wv) s ≫ θ.hom)
      ((e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t)) ≫
        (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)))
      ((J.map (graphEmbedding wv i hi t)).subschemeι ≫ (projectiveSpaceOver n T ↘ T)) s := by
    rw [heq]
    exact houter0
  have hflip := (IsPullback.of_bot houter hcomm (isPullback_projectiveSpaceOverMap n s)).flip
  have hker := AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback
    (J.map (graphEmbedding wv i hi t)).subschemeι hflip
  rwa [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at hker

/-- **The pushed-forward family is a point of the Hilbert functor.** For an embedding
`i : Wv ↪ ℙⁿ_V` over `V` and a flat, locally finitely presented closed subscheme of `W_T` with
bihomogeneous Hilbert polynomial `poly` for `L₁`, `L₂` and `(L₁ ⊗ L₂)^{⊗ d} ≅ i^*𝒪(1)`, the
closed subscheme of `ℙⁿ_T` cut out by the pushed-forward ideal belongs to the Hilbert family
locus for the diagonal polynomial `t ↦ poly(dt, dt)`. -/
theorem map_graphEmbedding_mem_hilbertFamilies {V Wv T : Scheme.{u}} (wv : Wv ⟶ V) {n : ℕ}
    (i : Wv ⟶ projectiveSpaceOver n V) [IsClosedImmersion i] [IsProper wv]
    (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv) (t : T ⟶ V)
    (J : (pullback t wv).IdealSheafData)
    [Flat (J.subschemeι ≫ pullback.fst t wv)]
    [LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst t wv)]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf Wv)
    (poly : MvPolynomial (Fin 2) ℚ) (d : ℕ)
    (hO : (TauCeti.tensorPow (InvertibleSheaf.tensorProduct L₁ L₂) d).obj ≅
      (Scheme.Modules.pullback i).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V))
    (hJ : hilbertFiberCondition Wv wv L₁ L₂ poly (Over.mk t) J) :
    familyOfClosedImmersion (J.map (graphEmbedding wv i hi t)).subschemeι ∈
      Stacks.AlgebraicGeometry.ProjectiveQuot.hilbertFamilies n 1
        (MvPolynomial.aeval (fun _ : Fin 2 => Polynomial.C (d : ℚ) * Polynomial.X) poly) T := by
  have hflatJ : Flat ((J.map (graphEmbedding wv i hi t)).subschemeι ≫
      (projectiveSpaceOver n T ↘ T)) :=
    (props_map_graphEmbedding_iff wv i hi t J).1.mp ‹Flat (J.subschemeι ≫ pullback.fst t wv)›
  have hlfpJ : LocallyOfFinitePresentation ((J.map (graphEmbedding wv i hi t)).subschemeι ≫
      (projectiveSpaceOver n T ↘ T)) :=
    (props_map_graphEmbedding_iff wv i hi t J).2.1.mp
      ‹LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst t wv)›
  have := hflatJ
  have := hlfpJ
  have hmem : familyOfClosedImmersion (J.map (graphEmbedding wv i hi t)).subschemeι ∈
      families n 1 T :=
    familyOfClosedImmersion_mem _
  have hFPF : (quotient (familyOfClosedImmersion
      (J.map (graphEmbedding wv i hi t)).subschemeι)).IsFinitePresentation := hmem.1
  have := hFPF
  refine ⟨hmem, ?_⟩
  rw [hasFibreHilbertPolynomial_iff _]
  intro x dℤ
  let s : Spec (.of (AlgebraicClosure (T.residueField x))) ⟶ T :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.residueField x)
      (AlgebraicClosure (T.residueField x)))) ≫ T.fromSpecResidueField x
  let pt : Spec (.of (AlgebraicClosure (T.residueField x))) := ⟨⊥, inferInstance⟩
  have hspt : s pt = x := by
    show (Spec.map (CommRingCat.ofHom (algebraMap (T.residueField x)
      (AlgebraicClosure (T.residueField x)))) ≫ T.fromSpecResidueField x) pt = x
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  obtain ⟨hproj', hbihom⟩ := hJ.2.2 (AlgebraicClosure (T.residueField x)) s
  let z : J.subscheme ⟶ T := J.subschemeι ≫ pullback.fst t wv
  let e : pullback z s ⟶ pullback wv (s ≫ t) := pullback.lift
    (pullback.fst z s ≫ J.subschemeι ≫ pullback.snd t wv)
    (pullback.snd z s)
    (by
      rw [Category.assoc, Category.assoc, ← pullback.condition]
      change pullback.fst z s ≫ z ≫ t = _
      rw [pullback.condition_assoc])
  have heci : IsClosedImmersion e :=
    isClosedImmersion_fibreMap wv t J (AlgebraicClosure (T.residueField x)) s e
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hι_str0 : (pullbackSymmetry wv (s ≫ t)).hom ≫
        (graphEmbedding wv i hi (s ≫ t) ≫
          (projectiveSpaceOver n (Spec (.of (AlgebraicClosure (T.residueField x)))) ↘
            Spec (.of (AlgebraicClosure (T.residueField x))))) =
      pullback.snd wv (s ≫ t) := by
    rw [graphEmbedding_structure, pullbackSymmetry_hom_comp_fst]
  have hι_str : ((pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t)) ≫
        (projectiveSpaceOver n (Spec (.of (AlgebraicClosure (T.residueField x)))) ↘
          Spec (.of (AlgebraicClosure (T.residueField x)))) =
      pullback.snd wv (s ≫ t) :=
    (Category.assoc _ _ _).trans hι_str0
  have hι_map0 : (pullbackSymmetry wv (s ≫ t)).hom ≫
        (graphEmbedding wv i hi (s ≫ t) ≫ projectiveSpaceOverMap n (s ≫ t)) =
      pullback.fst wv (s ≫ t) ≫ i := by
    rw [graphEmbedding_map, ← Category.assoc, pullbackSymmetry_hom_comp_snd]
  have hι_map : ((pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t)) ≫
        projectiveSpaceOverMap n (s ≫ t) = pullback.fst wv (s ≫ t) ≫ i :=
    (Category.assoc _ _ _).trans hι_map0
  have hιci : IsClosedImmersion
      ((pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t)) := by
    have hγ := isClosedImmersion_graphEmbedding wv i hi (s ≫ t)
    infer_instance
  have hker := ker_fibreComp_eq_comap wv i hi t J s e (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)
  have hCI : IsClosedImmersion (e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫
      graphEmbedding wv i hi (s ≫ t)) := inferInstance
  obtain ⟨ψ, hψ⟩ := exists_iso_subscheme_of_ker_eq
    (e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t))
    ((J.map (graphEmbedding wv i hi t)).comap (projectiveSpaceOverMap n s)) hker
  have := Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit (pullback z s)
  have hcohM : Stacks.Root.SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward (e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫
        graphEmbedding wv i hi (s ≫ t))).obj
          (Stacks.Ample.unitModule (pullback z s))) :=
    Stacks.AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion _ _
  have hFPM : ((Scheme.Modules.pushforward (e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫
      graphEmbedding wv i hi (s ≫ t))).obj
        (Stacks.Ample.unitModule (pullback z s))).IsFinitePresentation :=
    Stacks.isFinitePresentation_of_isCoherent _
  have := hFPM
  have isoF : (Scheme.Modules.pullback (projectiveSpaceOverMap n s)).obj
        (quotient (familyOfClosedImmersion
          (J.map (graphEmbedding wv i hi t)).subschemeι)) ≅
      (Scheme.Modules.pushforward (e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫
        graphEmbedding wv i hi (s ≫ t))).obj (𝟙_ (pullback z s).Modules) :=
    (Scheme.Modules.pullback (projectiveSpaceOverMap n s)).mapIso
        (quotientFamilyOfClosedImmersionIso
          (J.map (graphEmbedding wv i hi t)).subschemeι) ≪≫
      Stacks.IdealSheaf.comapStructureSheafIso (projectiveSpaceOverMap n s)
        (J.map (graphEmbedding wv i hi t)) ≪≫
      (Scheme.Modules.pushforward
        ((J.map (graphEmbedding wv i hi t)).comap (projectiveSpaceOverMap n s)).subschemeι).mapIso
          (pushforwardUnitIsoOfIso ψ).symm ≪≫
      (Scheme.Modules.pushforwardComp ψ.hom
        ((J.map (graphEmbedding wv i hi t)).comap (projectiveSpaceOverMap n s)).subschemeι).app
          (𝟙_ (pullback z s).Modules) ≪≫
      (Scheme.Modules.pushforwardCongr hψ).app (𝟙_ (pullback z s).Modules)
  let : (pullback wv (s ≫ t)).Over (Spec (.of (AlgebraicClosure (T.residueField x)))) :=
    ⟨pullback.snd wv (s ≫ t)⟩
  have hgp : IsGrothendieckProjective (pullback wv (s ≫ t) ↘
      Spec (.of (AlgebraicClosure (T.residueField x)))) := hproj'
  have hpProper : IsProper (pullback wv (s ≫ t) ↘
      Spec (.of (AlgebraicClosure (T.residueField x)))) := inferInstance
  have hO' : (TauCeti.tensorPow (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (pullback.fst wv (s ≫ t))).obj L₁)
        ((InvertibleSheaf.pullback (pullback.fst wv (s ≫ t))).obj L₂)) d).obj ≅
      (Scheme.Modules.pullback
        ((pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t))).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n
          (Spec (.of (AlgebraicClosure (T.residueField x))))) :=
    (nonempty_tensorPow_iso_twistingSheaf_of_comp i L₁ L₂ d hO (s ≫ t)
      ((pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t))
      (pullback.fst wv (s ≫ t)) hι_map).some
  have hA : HasBihomogeneousHilbertPolynomial (AlgebraicClosure (T.residueField x))
      (pullback wv (s ≫ t))
      ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit (pullback z s).ringCatSheaf))
      ((InvertibleSheaf.pullback (pullback.fst wv (s ≫ t))).obj L₁)
      ((InvertibleSheaf.pullback (pullback.fst wv (s ≫ t))).obj L₂) poly := hbihom
  have hFF : HasFibreHilbertPolynomial
      (MvPolynomial.aeval (fun _ : Fin 2 => Polynomial.C (d : ℚ) * Polynomial.X) poly)
      ((Scheme.Modules.pushforward (e ≫ (pullbackSymmetry wv (s ≫ t)).hom ≫
        graphEmbedding wv i hi (s ≫ t))).obj
          (Stacks.Ample.unitModule (pullback z s))) := by
    have := heci
    have := hιci
    exact hasFibreHilbertPolynomial_pushforward_unit (AlgebraicClosure (T.residueField x))
      e ((pullbackSymmetry wv (s ≫ t)).hom ≫ graphEmbedding wv i hi (s ≫ t)) hι_str
      ((InvertibleSheaf.pullback (pullback.fst wv (s ≫ t))).obj L₁)
      ((InvertibleSheaf.pullback (pullback.fst wv (s ≫ t))).obj L₂) d hO' poly hA
  have hx : fibreHilbert (quotient (familyOfClosedImmersion
        (J.map (graphEmbedding wv i hi t)).subschemeι)) x dℤ =
      fibreHilbert (quotient (familyOfClosedImmersion
        (J.map (graphEmbedding wv i hi t)).subschemeι)) (s pt) dℤ := by
    rw [hspt]
  rw [hx, ← fibreHilbert_pullback s _ pt, fibreHilbert_eq_of_iso isoF pt]
  exact ((hasFibreHilbertPolynomial_iff _).mp hFF) pt dℤ

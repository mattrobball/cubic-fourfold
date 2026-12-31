module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.absolute_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.amplitude.smooth_cotangent_local_model
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.amplitude.etale_local_split
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.amplitude.two_term_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback

public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false

/-- Derived pullback along a morphism of Deligne-Mumford stacks preserves epimorphisms
on `H^0` between complexes of amplitude at most zero. -/
theorem dmStackDerivedPullback_map_epi_homology_zero_of_isLE
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {W : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (instX : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    (instW : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor))))
    (v : StackInGroupoids.Hom W X)
    {K1 K2 : DerivedCategory (DifferentialStackModules X)} (f : K1 ⟶ K2)
    (hK1 : K1.IsLE 0) (hK2 : K2.IsLE 0)
    (hEpi : Epi ((@DerivedCategory.homologyFunctor _ _ _ instX 0).map f)) :
    Epi ((@DerivedCategory.homologyFunctor _ _ _ instW 0).map
      ((@dmStackDerivedPullback X W v hX hW instX instW).map f)) := by
  letI := instX
  letI := instW
  obtain ⟨Z, gZ, outZ, hTraw⟩ := distinguished_cocone_triangle f
  let T : Triangle (DerivedCategory (DifferentialStackModules X)) := Triangle.mk f gZ outZ
  have hT : T ∈ distTriang _ := hTraw
  have hZ : Z.IsLE (-1) := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0
      have hex2 := DerivedCategory.HomologySequence.exact₂ T hT 0
      have hg0 :
          (DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map T.mor₂ = 0 :=
        hex2.epi_f_iff.mp hEpi
      have hex3 := DerivedCategory.HomologySequence.exact₃ T hT 0 1 (by omega)
      have hδ0 : DerivedCategory.HomologySequence.δ T 0 1 (by omega) = 0 :=
        ((DerivedCategory.isLE_iff K1 0).1 hK1 1 (by omega)).eq_of_tgt _ _
      haveI : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
          T.mor₂) := hex3.epi_f hδ0
      exact (IsZero.iff_id_eq_zero _).mpr (by
        apply (cancel_epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
          T.mor₂)).mp
        simp [hg0])
    · have hnpos : 0 < n := by omega
      exact (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) (by omega)).isZero_of_both_isZero
        ((DerivedCategory.isLE_iff K2 0).1 hK2 n hnpos)
        ((DerivedCategory.isLE_iff K1 0).1 hK1 (n + 1) (by omega))
  have hstr := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing W.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism v hX hW)
  obtain ⟨hShift, hTri⟩ := hstr.1
  letI : (dmStackDerivedPullback v hX hW).CommShift ℤ := hShift
  letI : (dmStackDerivedPullback v hX hW).IsTriangulated := hTri
  have hPZ : ((dmStackDerivedPullback v hX hW).obj Z).IsLE (-1) :=
    hstr.2.1 (-1) Z hZ
  let T' := (dmStackDerivedPullback v hX hW).mapTriangle.obj T
  have hT' : T' ∈ distTriang _ := hTri.map_distinguished T hT
  have hZ0 : IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules W) 0).obj
      T'.obj₃) :=
    (DerivedCategory.isLE_iff ((dmStackDerivedPullback v hX hW).obj Z) (-1)).1 hPZ 0 (by omega)
  have hzero2 :
      (DerivedCategory.homologyFunctor (DifferentialStackModules W) 0).map T'.mor₂ = 0 :=
    hZ0.eq_of_tgt _ _
  have hEpi' : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules W) 0).map
      T'.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T' hT' 0).2 hzero2
  have hEqMor : T'.mor₁ = (dmStackDerivedPullback v hX hW).map f := by
    simp only [T', T, CategoryTheory.Functor.mapTriangle_obj, Triangle.mk_mor₁]
  rw [hEqMor] at hEpi'
  exact hEpi'

/-- The chart comparison map of a cotangent transitivity construction. -/
theorem stableMapAbsoluteSquareAmplitude_aux_k
    {X B : StackInGroupoids.{0}} {S₀ : Scheme.{0}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀))
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF' : RelativeDmCotangentPresentation (g.vcomp h))
    (trans : StackCotangentTransitivityForComposite g h hX hB hS rel.presentation pF') :
    ∃ (k : rel.presentation.base.U ⟶ pF'.base.U), k = trans.chartComparison.baseMap :=
  ⟨trans.chartComparison.baseMap, rfl⟩

/-- The chart comparison cell of a cotangent transitivity construction. -/
theorem stableMapAbsoluteSquareAmplitude_aux_comm
    {X B : StackInGroupoids.{0}} {S₀ : Scheme.{0}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀))
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF' : RelativeDmCotangentPresentation (g.vcomp h))
    (trans : StackCotangentTransitivityForComposite g h hX hB hS rel.presentation pF') :
    ∃ (comm : HodgeAtoms.Stack.ofPresheafHom (yoneda.map trans.chartComparison.baseMap) ≫
        pF'.base.map ≅ rel.presentation.base.map ≫ h),
      comm = trans.chartComparison.baseComm :=
  ⟨trans.chartComparison.baseComm, rfl⟩

/-- The atlas lift of a cotangent transitivity construction. -/
theorem stableMapAbsoluteSquareAmplitude_aux_lift
    {X B : StackInGroupoids.{0}} {S₀ : Scheme.{0}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀))
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF' : RelativeDmCotangentPresentation (g.vcomp h))
    (trans : StackCotangentTransitivityForComposite g h hX hB hS rel.presentation pF') :
    ∃ (hlift : IsSmoothAtlasLift h pF'.base rel.presentation.base
        trans.chartComparison.baseMap trans.chartComparison.baseComm),
      hlift = trans.atlasLift :=
  ⟨trans.atlasLift, rfl⟩

/-- The shifted smooth cotangent pullback in `stableMapAbsoluteSquareAmplitude` is perfect
of amplitude `[-1, 0]`, and amplitude at most zero. -/
theorem stableMapAbsoluteSquareAmplitude_aux_perfect
    {X B : StackInGroupoids.{0}} {S₀ : Scheme.{0}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀))
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF' : RelativeDmCotangentPresentation (g.vcomp h))
    (trans : StackCotangentTransitivityForComposite g h hX hB hS rel.presentation pF')
    (d : ℤ) (hsmooth : SmoothAlgebraicStackOfDimension (⟨B, h⟩ : StackOver S₀) d) :
    PerfectAmplitudeComplex X hX (trans.pullback⟦(1 : ℤ)⟧) ∧
    (trans.pullback⟦(1 : ℤ)⟧).IsLE 0 := by
  have hSm : IsSmoothOver (⟨B, h⟩ : StackOver S₀) := hsmooth.2.1
  have hPerpG : PerfectAmplitudeComplex X hX (trans.pullback⟦(1 : ℤ)⟧) := by
    obtain ⟨hk, rfl⟩ :=
      stableMapAbsoluteSquareAmplitude_aux_k g h hX hB hS rel pF' trans
    obtain ⟨hcomm, hcomm_eq⟩ :=
      stableMapAbsoluteSquareAmplitude_aux_comm g h hX hB hS rel pF' trans
    obtain ⟨hlift, hlift_eq⟩ :=
      stableMapAbsoluteSquareAmplitude_aux_lift g h hX hB hS rel pF' trans
    have hG := HodgeAtoms.Stack.perfectAmplitudeComplex_smoothRelativeCotangentPullback_shiftOne
      g h hX hB hS hSm rel.presentation pF'.base trans.chartComparison.baseMap
      trans.chartComparison.baseComm hlift
    have heq : trans.pullback = smoothRelativeCotangentPullbackToDm g h hX hB hS rel.presentation
        pF'.base trans.chartComparison.baseMap trans.chartComparison.baseComm hlift := by
      subst hlift_eq
      exact trans.pullback_eq
    exact HodgeAtoms.perfectAmplitudeComplex_of_iso
      (eqToIso (congrArg (fun Y => Y⟦(1 : ℤ)⟧) heq.symm)) hG
  have hK2 : (trans.pullback⟦(1 : ℤ)⟧).IsLE 0 :=
    HodgeAtoms.Stack.perfectAmplitudeComplex_isLE_zero hX (trans.pullback⟦(1 : ℤ)⟧) hPerpG
  exact ⟨hPerpG, hK2⟩

/-- Preliminaries for `stableMapAbsoluteSquareAmplitude`: the relative resolution and the
pulled-back smooth cotangent complex are of amplitude at most zero, `H^0` of the composite
obstruction arrow is an epimorphism, and the shifted smooth cotangent pullback is perfect
of amplitude `[-1, 0]`. -/
theorem stableMapAbsoluteSquareAmplitude_aux
    {X B : StackInGroupoids.{0}} {S₀ : Scheme.{0}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (f : StackInGroupoids.Hom X (schemeStack S₀)) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀))
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS rel.presentation (hf ▸ pF))
    (d : ℤ) (hsmooth : SmoothAlgebraicStackOfDimension (⟨B, h⟩ : StackOver S₀) d) :
    (DerivedCategory.Q.obj rel.resolution).IsLE 0 ∧
    Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
      (rel.morphism ≫ trans.transitivity)) := by
  let φ := rel.morphism ≫ trans.transitivity
  have hK1 : (DerivedCategory.Q.obj rel.resolution).IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro k hk
    have hXk : IsZero (rel.resolution.X k) :=
      (CochainComplex.isStrictlyLE_iff rel.resolution 0).1 rel.boundedAbove k hk
    have hEx : rel.resolution.ExactAt k := HomologicalComplex.ExactAt.of_isZero hXk
    have hHom : IsZero (rel.resolution.homology k) :=
      (HomologicalComplex.exactAt_iff_isZero_homology rel.resolution k).1 hEx
    exact hHom.of_iso
      ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) k).app rel.resolution)
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
    smallEtaleHasDerivedCategory X
  have hCotLE :
      ((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS).IsLE 0 :=
    @HodgeAtoms.Stack.relativeDmCotangent_isLE X (schemeStack S₀) (g.vcomp h) (hf ▸ pF) hX hS
      (smallEtaleHasDerivedCategory X)
  -- Step 3: the absolute cotangent has no H^1, so H^0 of the transitivity arrow is epi.
  have hEpiTrans :
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
        trans.transitivity) := by
    let T : Triangle (DerivedCategory (DifferentialStackModules X)) :=
      Triangle.mk trans.transitivity trans.middle trans.boundary
    have hT : T ∈ distTriang _ := trans.distinguished
    have hZeroC :
        IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).obj T.obj₃) := by
      have hH1 : IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 1).obj
          ((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)) := by
        haveI := hCotLE
        exact DerivedCategory.isZero_of_isLE _ 0 1 (by decide)
      have hIso :
          (DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).obj
              (((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)⟦(1 : ℤ)⟧) ≅
            (DerivedCategory.homologyFunctor (DifferentialStackModules X) 1).obj
              ((hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS) :=
        ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).shiftIso
          1 0 1 (by omega)).app _
      exact hH1.of_iso hIso
    have hEx2 := DerivedCategory.HomologySequence.exact₂ T hT 0
    have hg0 :
        (DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map T.mor₂ = 0 :=
      hZeroC.eq_of_tgt _ _
    exact hEx2.epi_f hg0
  have hEpiPhi :
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map φ) := by
    dsimp only [φ]
    rw [Functor.map_comp]
    haveI : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
        rel.morphism) := rel.isoH0
    haveI : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
        rel.morphism) := inferInstance
    exact epi_comp _ _
  exact ⟨hK1, hEpiPhi⟩

/-- The fibre of the absolute obstruction arrow of `stableMapAbsoluteSquareAmplitude` is
perfect of amplitude `[-1, 0]`, by the local two-term models on an étale cover. -/
theorem stableMapAbsoluteSquareAmplitude_fiber_perfect
    {X B : StackInGroupoids.{0}} {S₀ : Scheme.{0}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (f : StackInGroupoids.Hom X (schemeStack S₀)) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S₀))
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS rel.presentation (hf ▸ pF))
    (A : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel pF trans)
    (hK1 : (DerivedCategory.Q.obj rel.resolution).IsLE 0)
    (hK2 : (trans.pullback⟦(1 : ℤ)⟧).IsLE 0)
    (hEpiPhi : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
      (rel.morphism ≫ trans.transitivity)))
    (hPerpG : PerfectAmplitudeComplex X hX (trans.pullback⟦(1 : ℤ)⟧)) :
    PerfectAmplitudeComplex X hX A.homotopyFiber.fiber := by
  let φ := rel.morphism ≫ trans.transitivity
  obtain ⟨ι, V, v, hvEt, hvSurj, hLocG⟩ := hPerpG
  choose hWf instf Gf hGzf hGff eGf using hLocG
  refine HodgeAtoms.Stack.perfectAmplitudeComplex_of_etaleCover hX A.homotopyFiber.fiber V v hvEt hvSurj instf (fun idx => ?_)
  obtain ⟨eG_i⟩ := eGf idx
  have hGiz := hGzf idx
  have hGif := hGff idx
  let W := V idx
  let hW : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  let φ_ring := inducedEtaleRingedToposMorphism (v idx) hX hW
  let Fmod := Sheaf.modulePullback
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack W).toSchPseudofunctor) φ_ring
  letI : Fmod.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ_ring).choose
  let P_i : CochainComplex (DifferentialStackModules (schemeStack W)) ℤ :=
    (Fmod.mapHomologicalComplex (ComplexShape.up ℤ)).obj rel.resolution
  have hPiz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P_i.X n) := by
    intro n hn1 hn0
    have hres : IsZero (rel.resolution.X n) := by
      by_cases hlt : n < -1
      · exact (CochainComplex.isStrictlyGE_iff rel.resolution (-1)).1 rel.boundedBelow n hlt
      · exact (CochainComplex.isStrictlyLE_iff rel.resolution 0).1 rel.boundedAbove n (by omega)
    exact Fmod.map_isZero hres
  have hPif : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) (P_i.X n) := by
    intro n hn
    rcases hn with rfl | rfl
    · have hpull := HodgeAtoms.dmModulePullback_preserves_isFiniteLocallyFree (v idx) hX hW
        (rel.resolution.X (-1)) rel.finiteLocallyFreeMinusOne
      rw [HodgeAtoms.dmModulePullback_def] at hpull
      exact hpull
    · have hpull := HodgeAtoms.dmModulePullback_preserves_isFiniteLocallyFree (v idx) hX hW
        (rel.resolution.X 0) rel.finiteLocallyFreeZero
      rw [HodgeAtoms.dmModulePullback_def] at hpull
      exact hpull
  haveI hcmpIso : IsIso ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor) φ_ring).app rel.resolution) :=
    HodgeAtoms.Stack.boundedFiniteLocallyFreeCochainComparisonIso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor) φ_ring
      rel.resolution (-1) 0
      (fun n hn => by
        rcases hn with hlt | hgt
        · exact (CochainComplex.isStrictlyGE_iff rel.resolution (-1)).1 rel.boundedBelow n hlt
        · exact (CochainComplex.isStrictlyLE_iff rel.resolution 0).1 rel.boundedAbove n hgt)
      (fun n hn1 hn2 => by
        rcases (show n = -1 ∨ n = 0 by omega) with rfl | rfl
        · exact rel.finiteLocallyFreeMinusOne
        · exact rel.finiteLocallyFreeZero)
  let eP_i : (@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).obj (DerivedCategory.Q.obj rel.resolution) ≅
      DerivedCategory.Q.obj P_i :=
    @asIso _ _ _ _ ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor) φ_ring).app rel.resolution) hcmpIso
  have hstr_i := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack W).toSchPseudofunctor) φ_ring
  obtain ⟨hShift_i, hTri_i⟩ := hstr_i.1
  letI : (@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).CommShift ℤ := hShift_i
  letI : (@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).IsTriangulated := hTri_i
  let eShift := ((@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).commShiftIso (1 : ℤ)).hom.app A.homotopyFiber.fiber
  let i' := (@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).map A.homotopyFiber.inclusion ≫ eP_i.hom
  let φ' := eP_i.inv ≫ (@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).map φ ≫ eG_i.hom
  let out' := eG_i.inv ≫ (@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).map A.homotopyFiber.out ≫ eShift
  let T_i := Triangle.mk i' φ' out'
  have hT_i : T_i ∈ distTriang _ := by
    let T0 := Triangle.mk A.homotopyFiber.inclusion φ A.homotopyFiber.out
    have hT0 : T0 ∈ distTriang _ := A.homotopyFiber.distinguished
    have hTpull : (@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).mapTriangle.obj T0 ∈ distTriang _ := hTri_i.map_distinguished T0 hT0
    refine isomorphic_distinguished ((@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).mapTriangle.obj T0) hTpull T_i ?_
    refine Triangle.isoMk T_i ((@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).mapTriangle.obj T0) (Iso.refl _) eP_i.symm eG_i.symm ?_ ?_ ?_
    · simp [T_i, T0, i', CategoryTheory.Functor.mapTriangle_obj]
    · simp [T_i, T0, φ', CategoryTheory.Functor.mapTriangle_obj]
    · simp [T_i, T0, out', eShift, CategoryTheory.Functor.mapTriangle_obj]
  have hEpi_i : Epi ((DerivedCategory.homologyFunctor
      (DifferentialStackModules (schemeStack W)) 0).map φ') := by
    have hEpiPull : Epi ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map ((@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).map φ)) :=
      dmStackDerivedPullback_map_epi_homology_zero_of_isLE hX hW (smallEtaleHasDerivedCategory X) (instf idx) (v idx) φ hK1 hK2 hEpiPhi
    dsimp only [φ']
    rw [Functor.map_comp, Functor.map_comp]
    haveI hIso1 : IsIso ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map eP_i.inv) := ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).mapIso eP_i).isIso_inv
    haveI hIso3 : IsIso ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map eG_i.hom) := ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).mapIso eG_i).isIso_hom
    haveI hEpi1 : Epi ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map eP_i.inv) := inferInstance
    haveI hEpi3 : Epi ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map eG_i.hom) := inferInstance
    haveI hEpi2 : Epi ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map ((@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).map φ)) := hEpiPull
    haveI hEpi23 : Epi ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map ((@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).map φ) ≫ (@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map eG_i.hom) := epi_comp _ _
    exact epi_comp ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map eP_i.inv) ((@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map ((@dmStackDerivedPullback X (schemeStack W) (v idx) hX hW (smallEtaleHasDerivedCategory X) (instf idx)).map φ) ≫ (@DerivedCategory.homologyFunctor _ _ _ (instf idx) 0).map eG_i.hom)
  exact HodgeAtoms.Stack.perfectAmplitudeComplex_of_twoTerm_fiber_on_scheme (W := V idx)
    hW hPiz hPif hGiz hGif i' φ' out' hT_i hEpi_i

/-- The fibre of the relative obstruction arrow and the cotangent change of base arrow over a smooth stack is perfect of amplitude minus one to zero on the stable-map stack. -/
theorem stableMapAbsoluteSquareAmplitude
    (Y : SmoothProjectiveComplexVariety)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    ∀ {B : StackInGroupoids.{0}} (g : StackInGroupoids.Hom M.X B)
      (h : StackInGroupoids.Hom B (schemeStack S)) (hf : M.toBase = g.vcomp h)
      (hM : IsDeligneMumford M.X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S))
      (rel : RelativePerfectObstructionTheory g hM hB) (pF : RelativeDmCotangentPresentation M.toBase)
      (trans : StackCotangentTransitivityForComposite g h hM hB hS rel.presentation (hf ▸ pF))
      (hsmooth : SmoothAlgebraicStackOfDimension (⟨B,h⟩ : StackOver S) ((n : ℤ) - 3))
      (K : DerivedCategory (DifferentialStackModules M.X))
      (i : K ⟶ DerivedCategory.Q.obj rel.resolution)
      (u : K ⟶ (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS)
      (δ : rel.presentation.cotangentObject hM hB ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift i u) (biprod.desc rel.morphism
        (-(relativeDmCotangentChangeBaseMap h _ trans.chartComparison hM hB hS))) δ ∈ distTriang _ →
      PerfectAmplitudeComplex M.X hM K := by
  intro S M B g h hf hM hB hS rel pF trans hsmooth K i u δ htri
  obtain ⟨A, eK, _, _, _, _⟩ :=
    HodgeAtoms.Stack.stableMapAbsolute_of_fibreSquare g h M.toBase hf hM hB hS rel pF trans
      (W := K) i u δ htri
  obtain ⟨hK1, hEpiPhi⟩ :=
    stableMapAbsoluteSquareAmplitude_aux g h M.toBase hf hM hB hS rel pF trans ((n : ℤ) - 3) hsmooth
  obtain ⟨hPerpG, hK2⟩ :=
    stableMapAbsoluteSquareAmplitude_aux_perfect g h hM hB hS rel (hf ▸ pF) trans ((n : ℤ) - 3) hsmooth
  have hPerpF := stableMapAbsoluteSquareAmplitude_fiber_perfect g h M.toBase hf hM hB hS rel pF trans
    A hK1 hK2 hEpiPhi hPerpG
  exact HodgeAtoms.perfectAmplitudeComplex_of_iso eK.symm hPerpF

end HodgeAtoms

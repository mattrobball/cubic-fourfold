module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_virtual_rank
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.arrow.api
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.homology_neg_one
import StacksFrontier.AlgebraicGeometry.Perfect.PerfectApproximation.OneStep
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.vanish

public noncomputable section

namespace HodgeAtoms

open Stack
attribute [local instance] smallEtaleHasDerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- For a finite locally free module on the small étale site of a stack in groupoids, the derived dual of the module in degree zero is isomorphic to its ordinary dual in degree zero. -/
theorem qrrSingleDualIso (Y' : StackInGroupoids.{0}) (Ω : DifferentialStackModules Y')
    (hΩfin : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω) :
    let TY : DifferentialStackModules Y' := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y'))
    Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY ≅
      (letI := (derivedSheafMonoidalClosed (Ret[Y'])).some
       (ihom ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)).obj
         (𝟙_ Der[Y']))) := by
  intro TY
  have hSingle : Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY ≅
      (letI := (derivedSheafMonoidalClosed (Ret[Y'])).some
       (ihom ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)).obj
         (𝟙_ Der[Y']))) := by
    let KΩ : CochainComplex (DifferentialStackModules Y') ℤ :=
      (CochainComplex.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    let KTY : CochainComplex (DifferentialStackModules Y') ℤ :=
      (CochainComplex.singleFunctor (DifferentialStackModules Y') 0).obj TY
    have hKΩ_zero : ∀ i : ℤ, (i < 0 ∨ 0 < i) → Limits.IsZero (KΩ.X i) := fun i hi =>
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Ω i (by omega)
    have hKΩ_free : ∀ i : ℤ, 0 ≤ i → i ≤ 0 →
        SheafOfModules.isFiniteLocallyFree
          (TauCeti.SheafOfModules.ringCatSheaf (Ret[Y'])) (KΩ.X i) := by
      intro i h1 h2
      have hi : i = 0 := le_antisymm h2 h1
      subst hi
      exact (SheafOfModules.isFiniteLocallyFree _).prop_of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Ω).symm hΩfin
    have hDualIso :=
      derivedSheafDual_of_bounded_finite_locally_free (Ret[Y']) KΩ 0 0 hKΩ_zero hKΩ_free
    let mc₁ : MonoidalClosed Der[Y'] := (derivedSheafMonoidalClosed (Ret[Y'])).some
    let mc₂ : MonoidalClosed Der[Y'] := derivedSheafMonoidalClosedData (Ret[Y'])
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    have hQΩ : DerivedCategory.Q.obj KΩ ≅ Ω₀ :=
      ((DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules Y') 0).app Ω).symm
    let eAdj : (mc₂.closed (DerivedCategory.Q.obj KΩ)).rightAdj.obj (𝟙_ Der[Y']) ≅
        (mc₁.closed (DerivedCategory.Q.obj KΩ)).rightAdj.obj (𝟙_ Der[Y']) :=
      ((mc₂.closed (DerivedCategory.Q.obj KΩ)).adj.rightAdjointUniq
        (mc₁.closed (DerivedCategory.Q.obj KΩ)).adj).app (𝟙_ Der[Y'])
    let ePre : (mc₁.closed (DerivedCategory.Q.obj KΩ)).rightAdj.obj (𝟙_ Der[Y']) ≅
        (mc₁.closed Ω₀).rightAdj.obj (𝟙_ Der[Y']) :=
      letI := mc₁
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ Der[Y'])).mapIso hQΩ.symm.op
    have hihomZero : ∀ M : DifferentialStackModules Y',
        Limits.IsZero M → Limits.IsZero ((ihom M).obj (𝟙_ (DifferentialStackModules Y'))) := by
      intro M hM
      rw [Limits.IsZero.iff_id_eq_zero]
      apply MonoidalClosed.uncurry_injective
      exact ((tensorRight _).map_isZero hM).eq_of_src _ _
    let eD : ∀ i : ℤ, ((sheafCochainDual (Ret[Y'])).obj (Opposite.op KΩ)).X i ≅
        (ihom (KΩ.X (-i))).obj (𝟙_ (DifferentialStackModules Y')) :=
      fun i => CochainComplex.scaleDifferentialXIso _ (fun k => (k + 1).negOnePow) i
    let eDualComp : (sheafCochainDual (Ret[Y'])).obj (Opposite.op KΩ) ≅ KTY := by
      refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) (fun i j hij => ?_)
      · by_cases hi : i = 0
        · subst hi
          have hNegZero : (-0 : ℤ) = 0 := neg_zero
          let eΩ : KΩ.X (-0) ≅ Ω :=
            KΩ.XIsoOfEq hNegZero ≪≫
              HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Ω
          let e0 : (ihom (KΩ.X (-0))).obj (𝟙_ (DifferentialStackModules Y')) ≅ TY :=
            (MonoidalClosed.internalHom.mapIso eΩ.symm.op).app (𝟙_ (DifferentialStackModules Y'))
          exact (eD 0) ≪≫ e0 ≪≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 TY).symm
        · have h1 : Limits.IsZero (((sheafCochainDual (Ret[Y'])).obj (Opposite.op KΩ)).X i) :=
            (hihomZero _ (HomologicalComplex.isZero_single_obj_X
              (ComplexShape.up ℤ) 0 Ω (-i) (by omega))).of_iso (eD i)
          have h2 : Limits.IsZero (KTY.X i) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 TY i hi
          exact h1.iso h2
      · by_cases hi : i = 0
        · subst hi
          have hj : j ≠ 0 := by
            change (ComplexShape.up ℤ).Rel 0 j at hij
            dsimp [ComplexShape.up] at hij
            omega
          exact (HomologicalComplex.isZero_single_obj_X
            (ComplexShape.up ℤ) 0 TY j hj).eq_of_tgt _ _
        · have h1 : Limits.IsZero (((sheafCochainDual (Ret[Y'])).obj (Opposite.op KΩ)).X i) :=
            (hihomZero _ (HomologicalComplex.isZero_single_obj_X
              (ComplexShape.up ℤ) 0 Ω (-i) (by omega))).of_iso (eD i)
          exact h1.eq_of_src _ _
    let eQ : (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY ≅
        DerivedCategory.Q.obj KTY :=
      (DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules Y') 0).app TY
    exact ⟨eQ ≪≫ (DerivedCategory.Q.mapIso eDualComp.symm) ≪≫ hDualIso.symm ≪≫ eAdj ≪≫ ePre⟩
  exact hSingle

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
/-- Suppose the tangent module of a smooth projective complex variety is generated by finitely many global sections. For the universal map from the genus-zero stable-map curve with affine nodal scheme charts, the derived dual of the derived pushforward of the pulled-back tangent bundle has zero cohomology in degree minus one. -/
theorem qrrConvexPushforward
    (Y : SmoothProjectiveComplexVariety)
    (hgenT : ∀ (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack B₀)),
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap) hS hY).structureMap).1
    let V : DifferentialStackModules (schemeStack Y.scheme) :=
      (ihom Ω).obj (𝟙_ (DifferentialStackModules (schemeStack Y.scheme)))
    ∃ gen : V.GeneratingSections, gen.IsFiniteType)
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ))))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hLift : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    let M := (stableMapDMRealization Y n β).X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let Y' := schemeStack Y.scheme
    let y := schemeStackMap Y.structureMap
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism y hS hY).structureMap).1
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    letI := (derivedSheafMonoidalClosed (Ret[Y'])).some
    let tangent := (ihom Ω₀).obj (𝟙_ Der[Y'])
    let K := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj
      ((dmStackDerivedPullback F hY hU).obj tangent)
    letI := (derivedSheafMonoidalClosed (Ret[M])).some
    IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj ((ihom K).obj (𝟙_ Der[M]))) := by
  intro M U π Y' y Ω Ω₀ tangent K
  -- the universal curve
  obtain ⟨hProper, hFlatFP⟩ := nodalSchemeCharts_proper_flat_fp π hU hM hc
  have hFibre := universalStableMapLift_genusZeroFibres Y n β p q hM hU h F hLift hc
  let Uc : StableMapUniversalCurve Y n β :=
    ⟨B, C, p, q, h, F, hLift, hU, hProper, hFlatFP, hFibre⟩

  let V : DifferentialStackModules Y' := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y'))
  obtain ⟨⟨eSingle⟩, hV⟩ := smoothTargetTangentSingleAndFiniteLocallyFree Y.structureMap hY hS
  obtain ⟨gen, hgen⟩ := hgenT hY hS
  have hFibre2 : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M),
      ∃ (Rk : SpaceRep π s) (D : Scheme.{0}) (dk : D ⟶ Spec (.of k))
        (e : Rk.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map dk = Rk.toBase ∧ IsProper dk ∧
          topologicalKrullDim D ≤ 1 ∧
          Limits.IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj
            (SheafOfModules.unit D.ringCatSheaf)) :=
    universalCurvePushforwardResolution_fibre Y n β Uc

  let π' : StackOver.Hom (StackOver.mk U (π.vcomp (stableMapDMRealization Y n β).toBase))
      (stableMapDMRealization Y n β) := StackOver.Hom.mk' π (fun T x => rfl)
  let W : ShortComplex (DifferentialStackModules Y') := ShortComplex.mk (0 : V ⟶ V) (0 : V ⟶ V) (by simp)
  obtain ⟨_, hPull, _, hvan, _⟩ := twoTermIndexComplex_pullbackVanish
    (Y := Over.mk Y.structureMap) π' F hU W hV hV hV gen hgen gen hgen
  let L := (Sheaf.modulePullback (Ret[Y']) (Ret[U])
    (inducedEtaleRingedToposMorphism F hY hU)).obj V
  have ac : StackFibreAcyclic π' hU hM L := (stackFibreAcyclic_iff π' hU hM L).mpr hvan
  obtain ⟨data⟩ := stackAcyclicPushforwardBaseChange π' hU hM hProper hFlatFP hFibre2
  have hfin := data.finite L hPull ac
  have eP := data.iDeg0 L hPull ac
  have eK : K ≅ (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj
      ((DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
        ((Sheaf.modulePullback (structureSheafCommRing Y'.toSchPseudofunctor)
          (structureSheafCommRing U.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism F hY hU)).obj V)) := by
    have := singlePullbackIsIsoOfFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism F hY hU) V hV
    have htangent : (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj V ≅
        tangent :=
      eSingle
    exact (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).mapIso
      ((dmStackDerivedPullback F hY hU).mapIso htangent.symm ≪≫
        eqToIso (by rw [dmStackDerivedPullback_eq F hY hU]) ≪≫
        asIso (ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hU) 0
          V))

  obtain ⟨eD⟩ := qrrSingleDualIso M _ hfin
  let : MonoidalClosed Der[M] := (derivedSheafMonoidalClosed (Ret[M])).some
  let e := eD ≪≫ ((MonoidalClosed.internalHom.flip).obj (𝟙_ Der[M])).mapIso (eK ≪≫ eP.symm).op
  apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor _ (-1)).mapIso e.symm)
  exact (DerivedCategory.isGE_iff _ 0).mp (by infer_instance) (-1) (by decide)

/-- For genus-zero stable maps into a smooth projective complex variety with tangent module generated by finitely many global sections, the relative stable-map obstruction theory over the prestable curve stack has zero cohomology in degree minus one. -/
theorem qrrRelativeConvexVanishing (A : SmoothProjectiveComplexVariety)
    (hgenT : ∀ (hY : IsDeligneMumford (schemeStack A.scheme))
    (hS : IsDeligneMumford (schemeStack B₀)),
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap A.structureMap) hS hY).structureMap).1
    let V : DifferentialStackModules (schemeStack A.scheme) :=
      (ihom Ω).obj (𝟙_ (DifferentialStackModules (schemeStack A.scheme)))
    ∃ gen : V.GeneratingSections, gen.IsFiniteType)
    (n : ℕ) (d : H₂(A)) {B C : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom M(A,n,d).X B) (q : StackInGroupoids.Hom C B)
    (D : StableMapRelativePOTData A.structureMap ((n : ℤ) - 3) M(A,n,d) g q
      (TauCeti.Stack.twoFiberProduct.fst g q) (TauCeti.Stack.twoFiberProduct.snd g q)
      (twoFibreProductComm g q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift A n d g q h F)) :
    IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      (DerivedCategory.Q.obj D.pot.resolution)) := by
  let Y := A
  let hYdm := schemeStack_isDeligneMumford A.scheme
  let hSdm := schemeStack_isDeligneMumford B₀
  have hz := qrrConvexPushforward A hgenT n d g q D.hM D.hU hYdm hSdm D.h D.F D.valid.1 D.hc
  let Ω := (sheafDifferentialPair
    (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap) hSdm hYdm).structureMap).1
  have hOSC := (stableMapObstructionComplexWith_iff ..).mp D.valid.2.2.2.2.2
  obtain ⟨-, ⟨eRel⟩, -, _hbc, _hproj, _hPres, eED, _hcomm⟩ := hOSC
  apply hz.of_iso
  exact (DerivedCategory.homologyFunctor _ (-1)).mapIso
    (eED ≪≫ eRel ≪≫ eqToIso (relativeMapObstructionComplex_eq D.F
      (TauCeti.Stack.twoFiberProduct.fst g q) hYdm D.hU D.hM Ω))

/-- For genus-zero stable maps to a smooth projective complex variety with tangent module generated by finitely many global sections, the resolution of any absolute stable-map obstruction arrow has zero cohomology in degree minus one. -/
theorem qrrConvexObstructionVanishing (A : SmoothProjectiveComplexVariety)
    (hgenT : ∀ (hY : IsDeligneMumford (schemeStack A.scheme))
    (hS : IsDeligneMumford (schemeStack B₀)),
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap A.structureMap) hS hY).structureMap).1
    let V : DifferentialStackModules (schemeStack A.scheme) :=
      (ihom Ω).obj (𝟙_ (DifferentialStackModules (schemeStack A.scheme)))
    ∃ gen : V.GeneratingSections, gen.IsFiniteType)
    (n : ℕ) (d : H₂(A)) {X : StackOver B₀} (hX : IsDeligneMumford X.X)
    (hS : IsAlgebraicStack (schemeStack B₀))
    (E : RelativePerfectObstructionTheory X.toBase hX hS)
    (ha : IsStableMapAbsoluteObstructionArrow A n d hX hS E) :
    IsZero (E.resolution.homology (-1)) := by
  refine ha.elim_homotopyFiber (fun Z hZ E => IsZero (E.resolution.homology (-1))) ?_
  rintro hZ E' B C g q D hf trans abs ⟨j⟩
  have hr := qrrRelativeConvexVanishing A hgenT n d g q D
  have hp : trans.pullback.IsGE 0 := by
    rw [trans.pullback_eq]
    exact smoothRelativeCotangentPullbackToDm_isGE_zero g D.b D.hM D.hB hS D.hB_dim.2.1
      D.pot.presentation _ trans.chartComparison.baseMap trans.chartComparison.baseComm trans.atlasLift
  have hz := (DerivedCategory.isGE_iff _ _).mp hp (-1) (by decide)
  have habs := Stacks.DerivedCategory.isZero_homology_obj₂_of_distinguished _
    (Pretriangulated.inv_rot_of_distTriang _ abs.homotopyFiber.distinguished) (-1)
    (hz.of_iso ((DerivedCategory.homologyFunctor _ (-1)).mapIso
      (shiftShiftNeg trans.pullback (1 : ℤ)))) hr
  exact habs.of_iso (((DerivedCategory.homologyFunctor _ (-1)).mapIso j).symm ≪≫
    (DerivedCategory.homologyFunctorFactors _ (-1)).app E'.resolution).symm

end HodgeAtoms

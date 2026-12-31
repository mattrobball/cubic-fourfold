module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.normal_chart_etale_module_preserves_monomorphisms
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.scheme_differential_pair_relative_differentials_spec_iso
import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Transport
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankExtension
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankUnique
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteLocallyFreeSiteComparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank

public noncomputable section

namespace HodgeAtoms

open Stack CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- If finitely many sections generate a scheme module, they give finite generating sections of any étale module isomorphic to its étale realization. -/
theorem qrrGeneratedEtaleTransport {X : Scheme.{0}} (A : X.Modules)
    (genA : A.GeneratingSections) (hgenA : genA.IsFiniteType)
    (V : DifferentialStackModules (schemeStack X)) (e : (normalChartEtaleModule X).obj A ≅ V) :
    ∃ G : V.GeneratingSections, G.IsFiniteType := by
  let FEt := normalChartEtaleModule X
  have : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift X).Additive :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).1
  have : Limits.PreservesFiniteLimits (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift X) :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).2.1
  have : Limits.PreservesFiniteColimits (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift X) :=
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_exact X).2.2
  have : Limits.PreservesFiniteColimits
      (Sheaf.modulePullback.{1} _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)) := by
    have := Adjunction.leftAdjoint_preservesColimits
      (modulePullbackDirectImageAdjunction _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X))
    infer_instance
  have : (Sheaf.modulePullback.{1} _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).Additive := by
    have : (Sheaf.modulePullback.{1} _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_preserves_initial_object
    have := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
      (Sheaf.modulePullback.{1} _ _
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X))
    exact Functor.additive_of_preservesBinaryBiproducts _
  have : FEt.Additive :=
    inferInstanceAs ((normalChartEtaleModule X).Additive)
  have : Limits.PreservesFiniteColimits FEt :=
    inferInstanceAs (Limits.PreservesFiniteColimits (normalChartEtaleModule X))
  have : (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift X).Monoidal :=
    (HodgeAtoms.nativeZariskiModuleLift_monoidal_exists X).choose
  have : (Sheaf.modulePullback.{1} _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).Monoidal :=
    Sheaf.modulePullbackMonoidal _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)
  have hunit : SheafOfModules.unit
        (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor)) ≅
      FEt.obj (SheafOfModules.unit X.ringCatSheaf) :=
    CategoryTheory.Functor.Monoidal.εIso FEt
  have : Finite genA.I := hgenA.finite
  let eFreeA : (SheafOfModules.free
        (R := ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))
        (ULift genA.I)) ≅
      FEt.obj (SheafOfModules.free (R := X.ringCatSheaf) genA.I) :=
    Limits.Sigma.mapIso (fun _ => hunit) ≪≫
      (Limits.PreservesCoproduct.iso FEt
        (fun _ => SheafOfModules.unit X.ringCatSheaf)).symm ≪≫
      FEt.mapIso (Limits.Sigma.whiskerEquiv Equiv.ulift
        (fun _ => Iso.refl (SheafOfModules.unit X.ringCatSheaf)))

  let q := eFreeA.hom ≫ FEt.map genA.π ≫ e.hom
  refine ⟨⟨ULift genA.I, V.freeHomEquiv q, ?_⟩, ⟨Finite.of_equiv _ Equiv.ulift.symm⟩⟩
  rw [Equiv.symm_apply_apply]
  have : Epi (FEt.map genA.π) := by
    have := genA.epi
    infer_instance
  dsimp only [q]
  infer_instance


/-- For a complex scheme the sheaf of relative differentials for the map to the spectrum of the complex numbers is isomorphic to the sheaf of relative differentials over the coefficient field. -/
theorem qrrDifferentialsComparison (X : Scheme.{0}) (f : X ⟶ B₀) :
    letI : X.Over B₀ := ⟨f⟩
    Nonempty (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f ≅
      X.relativeDifferentials ℂ) := by
  let : X.Over B₀ := ⟨f⟩
  obtain ⟨e⟩ := schemeDifferentialPair_relativeDifferentials_specIso (R := ℂ) (Y := X)
  exact ⟨Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
    (Stacks.AlgebraicGeometry.inverseImageStructureMap f) ≪≫ e⟩

/-- For an isomorphism of schemes, if finitely many global sections generate the dual of a finite locally free module, the dual of any module isomorphic to its pullback also has finite generating sections. -/
theorem qrrTangentPullbackGenerated {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
    (V : Y.Modules) (W : X.Modules) (e : (Scheme.Modules.pullback f).obj V ≅ W)
    (hV : SheafOfModules.isFiniteLocallyFree Y.ringCatSheaf V)
    (gen : ((ihom V).obj (𝟙_ Y.Modules)).GeneratingSections) (hg : gen.IsFiniteType) :
    ∃ G : ((ihom W).obj (𝟙_ X.Modules)).GeneratingSections, G.IsFiniteType := by
  let F := Scheme.Modules.pullback f
  have : V.IsFinitePresentation := hV.2
  have hi := Scheme.Hom.isIso_pullback_ihomComparison_app f V (𝟙_ Y.Modules)
  let i : F.obj ((ihom V).obj (𝟙_ Y.Modules)) ≅ (ihom W).obj (𝟙_ X.Modules) :=
    asIso ((F.ihomComparison V).app (𝟙_ Y.Modules)) ≪≫
      (ihom (F.obj V)).mapIso (Functor.Monoidal.εIso F).symm ≪≫
      (MonoidalClosed.internalHom.mapIso e.symm.op).app (𝟙_ X.Modules)
  let q := (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackFreeIso f gen.I).inv ≫
    F.map gen.π ≫ i.hom
  let M := (ihom W).obj (𝟙_ X.Modules)
  refine ⟨⟨gen.I, M.freeHomEquiv q, ?_⟩, ⟨hg.finite⟩⟩
  rw [Equiv.symm_apply_apply]
  have : Epi gen.π := gen.epi
  have : F.IsEquivalence := Scheme.Modules.isEquivalence_pullback f
  have : Epi (F.map gen.π) := Functor.map_epi F gen.π
  dsimp only [q]
  infer_instance

open TauCeti.AlgebraicGeometry.Spaces
set_option quotPrecheck false in
local notation "rk(" Y "," F "," n ")" =>
  EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1} (structureSheafComparison (StackOver.X Y)).inv).obj F) n

/-- On a nonempty Deligne–Mumford stack over the complex numbers, the constant rank of the middle term of a short exact sequence of étale modules is the sum of the constant ranks of the two outer terms. -/
theorem qrrEtaleRankSum (Y : StackOver B₀) (hY : IsDeligneMumford Y.X)
    (hp : Nonempty (StackPoints Y.X))
    (S : ShortComplex (DifferentialStackModules Y.X)) (hS : S.ShortExact)
    (a b c : ℕ) (ha : rk(Y,S.X₁,a)) (hb : rk(Y,S.X₂,b)) (hc : rk(Y,S.X₃,c)) : b = a + c := by
  classical
  let X : Stacks.AlgebraicGeometry.RingedSite.{1, 1, 1} :=
    { C := AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor
      J := etaleTopology Y.X.toSchPseudofunctor
      O := structureSheafCommRing Y.X.toSchPseudofunctor }

  have hrank (F : DifferentialStackModules Y.X) (n : ℕ) (hf : rk(Y,F,n)) :
      X.IsFiniteLocallyFreeOfRank F n := by
    obtain ⟨q, hq, hqn⟩ := hf.exists_frames
    obtain ⟨q', hq', hq'n⟩ := rankData_of_restrictScalars_cancel (structureSheafComparison Y.X)
      F n q hq hqn
    refine Stacks.AlgebraicGeometry.RingedSite.isFiniteLocallyFreeOfRank_of_sheafOfModules X F n ?_
    exact ⟨q', hq', hq'n⟩
  have hmiddle := hrank _ _ hb
  have hadd : X.IsFiniteLocallyFreeOfRank S.X₂ (a + c) :=
    Stacks.AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank.of_shortExact X hS
      (hrank _ _ ha) (hrank _ _ hc)
  have hP : ∀ (U : X.C), Nonempty (Points U.V.obj) → ∀ T ∈ X.J U,
      ∃ (W : X.C) (g : W ⟶ U), T g ∧ Nonempty (Points W.V.obj) := by
    intro U ⟨x⟩ T hT
    obtain ⟨W, g, hg, y, hy⟩ := etaleTopology_pointSurj_of_mem Y.X hY hT x
    exact ⟨W, g, hg, ⟨y⟩⟩
  have hnt : ∀ (U : X.C), Nonempty (Points U.V.obj) →
      Nontrivial (X.O.obj.obj (op U)) := by
    intro U ⟨p⟩
    obtain ⟨a, ha⟩ := Points.exists_rep p
    have hne : Nonempty a.S := by
      obtain ⟨L, hL, ⟨e⟩⟩ := a.isSpecOfField
      let : Field L := hL.toField
      exact ⟨e.inv ⟨⊥, ⟨by simp, fun {x y} h => by simpa [mul_eq_zero] using h⟩⟩⟩
    let : Nonempty a.S := hne
    have : Nonempty (⊤ : a.S.Opens) := ⟨⟨Classical.choice hne, trivial⟩⟩
    have hF := EtaleDiffLF.structurePresheaf_isSheaf_commRing Y.X hY
    have : IsIso (toSheafify (etaleTopology Y.X.toSchPseudofunctor)
        (structurePresheaf Y.X.toSchPseudofunctor)) := isIso_toSheafify _ hF
    let φ : X.O.obj.obj (op U) →+* Γ(a.S, ⊤) :=
      (representedGlobalSectionsEvaluation a.S).toRingHom.comp
        ((globalFunctionsMap (yonedaEquiv.symm a.x)).comp
          (((inv (toSheafify (etaleTopology Y.X.toSchPseudofunctor)
            (structurePresheaf Y.X.toSchPseudofunctor))).app (op U)).hom))
    have h01 : (0 : X.O.obj.obj (op U)) ≠ 1 := by
      intro hz
      have hz' := congrArg φ hz
      simp only [map_zero, map_one] at hz'
      exact zero_ne_one hz'
    exact nontrivial_of_ne _ _ h01
  have hW : ∃ U : X.C, Nonempty (Points U.V.obj) := by
    obtain ⟨U, t, ht, hs⟩ := hY.exists_etale_atlas
    have hsm : IsRepresentableWith (HoldsViaSome @Smooth) t := by
      refine ⟨ht.1, ht.2.1, fun T v => ?_⟩
      obtain ⟨V, π, hπ⟩ := ht.2.2 T v
      exact ⟨V, π, inferInstance⟩
    let A : SmoothAtlas Y.X.toSchPseudofunctor := ⟨U, t, hsm, hs⟩
    have hpp : Nonempty (dmFiniteTypeProperStacks.points Y.X) := by
      rw [dmFiniteTypeProperStacks_points_eq_stackPoints]
      exact hp
    obtain ⟨x, hx⟩ := smoothAtlas_pointOfScheme_surjective Y.X A (Classical.choice hpp)
    exact ⟨⟨AlgSpace.ofScheme.obj U, t, ht⟩, ⟨schemePoint U x⟩⟩
  obtain ⟨U, hU⟩ := hW
  exact hmiddle.rank_eq hadd (fun U => Nonempty (Points U.V.obj)) hP hnt hU


open Stacks.AlgebraicGeometry in
/-- Let smooth complex schemes of dimensions d and e map smoothly to a smooth complex scheme of dimension N. If the fibre product is nonempty, it is smooth of relative dimension d + e − N over the complex numbers. -/
theorem qrrMatchChartDimension {P Q Z : Over B₀} (i : P ⟶ Z) (j : Q ⟶ Z)
    [Smooth i.left] [Smooth j.left] {N : ℕ} [SmoothOfRelativeDimension N Z.hom]
    (d e : ℕ) [SmoothOfRelativeDimension d P.hom] [SmoothOfRelativeDimension e Q.hom]
    (h : Nonempty ((pullback i.left j.left : Scheme.{0}))) :
    ∃ t : ℕ, (d : ℤ) + e - N = (t : ℤ) ∧
      SmoothOfRelativeDimension t (pullback.fst i.left j.left ≫ P.hom) := by
  have sj : SmoothOfRelativeDimension (e - N) j.left := by
    refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq j.left (e - N) fun x => ?_
    let n := relativeDimensionFunction j.left (isCohenMacaulay_fiber_of_smooth j.left) x
    let V := relativeDimensionOpen j.left (isCohenMacaulay_fiber_of_smooth j.left) n
    have hx : x ∈ V := (mem_relativeDimensionOpen j.left _ _ x).2 rfl
    have hn : SmoothOfRelativeDimension n (V.ι ≫ j.left) :=
      smoothOfRelativeDimension_relativeDimensionOpen j.left n
    have he : SmoothOfRelativeDimension (n + N) (V.ι ≫ Q.hom) := by
      rw [← Over.w j, ← Category.assoc]
      exact smoothOfRelativeDimension_comp n N _ _
    have ha : SmoothOfRelativeDimension (0 + e) (V.ι ≫ Q.hom) := inferInstance
    have eq : n + N = 0 + e :=
      SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension (V.ι ≫ Q.hom) ⟨x, hx⟩
    rw [show e - N = n by omega]
    exact fiberDimensionAt_eq_of_smoothOfRelativeDimension_ι (n := n) j.left (U := V) ⟨x, hx⟩
  have hj : SmoothOfRelativeDimension (e - N + N) Q.hom := by
    rw [← Over.w j]
    exact smoothOfRelativeDimension_comp _ _ _ _
  have eq : e - N + N = e :=
    SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension Q.hom (pullback.snd i.left j.left h.some)
  exact ⟨e - N + d, by omega, smoothOfRelativeDimension_comp (e - N) d _ _⟩

end HodgeAtoms

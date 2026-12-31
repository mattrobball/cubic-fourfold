module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import StacksFrontier.AlgebraicGeometry.Flatness.PureModules.PurityCriterion

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A base change of a section of an étale morphism, with proper source and connected separated
target, is an isomorphism. -/
private theorem isIso_of_isPullback_etale_section {P Z B : Over S} (Ψ : P ⟶ Z) (q : Z ⟶ B)
    (r : P ⟶ 𝟙_ (Over S)) (b : 𝟙_ (Over S) ⟶ B) (hpb : IsPullback Ψ r q b)
    [Etale B.hom] [IsProper P.hom] [IsSeparated Z.hom] [ConnectedSpace Z.left] [Nonempty P.left] :
    IsIso Ψ := by
  have hb : IsOpenImmersion b.left :=
    Stacks.AlgebraicGeometry.isOpenImmersion_of_section B.hom b.left (Over.w b)
  have hΨ : IsOpenImmersion Ψ.left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hpb.map (Over.forget S)).flip hb
  have hproper : IsProper Ψ.left := by
    have : IsProper (Ψ.left ≫ Z.hom) := by rw [Over.w Ψ]; infer_instance
    exact IsProper.of_comp Ψ.left Z.hom
  have hsurj : Surjective Ψ.left := by
    refine ⟨Set.range_eq_univ.mp ?_⟩
    exact IsClopen.eq_univ ⟨Ψ.left.isClosedMap.isClosed_range, Ψ.left.isOpenEmbedding.isOpen_range⟩
      (Set.range_nonempty _)
  have : IsIso Ψ.left := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨hΨ, hsurj⟩
  exact (Over.isoMk (asIso Ψ.left) (Over.w Ψ)).isIso_hom

/-- **The three-point cycle at stage zero.** At the stage of dimension zero the evaluation cycle of
class zero with three markings is the push forward of the fundamental class of `Y` along a map all
of whose evaluations are the inclusion of the fibre. -/
theorem IsGeometricStableMapBorelStage.threePoint_cycle_zero
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)]
    {st : FiniteBorelDescendantStage PUnit.{1} 3 0 (2 * 0)
      (borelApproximation (ComplexPoint Y.over) 0) (borelApproximation PUnit.{1} 0)}
    (h : IsGeometricStableMapBorelStage Y 3 0 0 st)
    (hd : st.v PUnit.unit + (0 : ℕ) = ((TopologicalSpace.dim Y.over.left + 0 : ℕ) : ℤ)) :
      letI := st.integral
      letI := st.noetherian
      letI := st.projective
      letI := st.finiteType
      let t := TopologicalSpace.dim Y.over.left + 0
      let i := PUnit.unit
      let vir := (Equiv.ofBijective _ (st.homotopy i)).symm (st.cone i)
      let e := (exists_addEquiv_chowGroup_schemeStack ℂ st.P.left (t : ℤ)).choose
      let z : Homology ℚ (TopCat.of (ComplexPoint st.P)) (2 * t) :=
        projectiveCycleClass st.P (t : ℤ)
          ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
            (chowProperPushforward ℂ (t : ℤ) (st.hM i) st.hP (st.ev i) (st.proper i)
              (hd ▸ vir)))
      letI : SmoothOfRelativeDimension t Y.over.hom :=
        (inferInstance : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
      ∃ δ : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint st.P),
        z = homologyMap ℚ (2 * t) δ (rationalFundamentalClass t Y.over) ∧
        δ ≫ st.p = borelFibreInclusion (ComplexPoint Y.over) 0 ≫
          borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
            (fun _ _ => rfl) 0 ∧
        ∀ i, δ ≫ st.pr i = borelFibreInclusion (ComplexPoint Y.over) 0 := by
  intro t i vir e z
  letI hYs : SmoothOfRelativeDimension t Y.over.hom :=
    (inferInstance : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  obtain ⟨v₀, d₀, hc, W, eB, coordinates, labels, cover, eY, hI, hS, hP, δ, hcoord, hchart, hAlg,
    hz, hp, hpr⟩ := h.threePoint_cycle hd
  let a := mkStandardStablePair (k := ℂ) (r := 1) v₀ d₀ (0 + 1) hc
  letI := a.pair.action
  let B := a.pair.quotient
  let U := a.pair.torsorObject.E
  let u₀ : ComplexPoint U := coordinates.symm
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (0 + 1) → ℂ); simp⟩
  let u' : 𝟙_ (Over S) ⟶ U := u₀
  let j : Y.over ⟶ U ⊗ Y.over := lift (toUnit _ ≫ u') (𝟙 _)
  let Ψ : Y.over ⟶ (Over.map B.hom).obj W := j ≫ cover
  have hpb1 : IsPullback j (toUnit Y.over) (fst U Y.over) u' := by
    refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk (lift_fst _ _)
      (fun s' => s'.fst ≫ snd U Y.over) ?_ ?_ ?_)
    · intro s'
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, toUnit_unique (_ ≫ toUnit _) s'.snd]
        exact s'.condition.symm
      · rw [Category.assoc, lift_snd, Category.comp_id]
    · intro s'; exact toUnit_unique _ _
    · intro s' m hm _
      rw [← hm, Category.assoc, lift_snd, Category.comp_id]
  have hpb := hpb1.paste_horiz ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAlg).1
  have hdim : a.pair.dimension = 1 := by
    have := Fintype.card_congr labels
    simpa using this
  haveI hB : Etale B.hom := by
    have hb := pair_quotient_smoothOfRelativeDimension 1 a
    rw [hdim] at hb
    exact (Etale.iff_smoothOfRelativeDimension_zero _).mpr hb
  haveI : IsProper Y.over.hom := IsProjective.isProper (f := Y.over.hom)
  haveI : IsProper ((Over.map B.hom).obj W).hom := IsProjective.isProper (f := _)
  haveI : IsIso Ψ := isIso_of_isPullback_etale_section Ψ _ _ _ hpb
  let Ψi := asIso Ψ
  have hΨ : (complexAnalytification.map Ψ ≫ TopCat.ofHom eY.toContinuousMap) =
      borelFibreInclusion (ComplexPoint Y.over) 0 := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    obtain ⟨-, hchart2⟩ := (borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hchart
    have h1 := (hchart2 u₀).2 x
    have h2 : Point.map Ψ x = Point.map cover (lift u₀ x) := by
      show x ≫ (lift (toUnit _ ≫ u') (𝟙 _) ≫ cover) = lift u₀ x ≫ cover
      have h3 : x ≫ lift (toUnit Y.over ≫ u') (𝟙 Y.over) = lift u₀ x := by
        apply CartesianMonoidalCategory.hom_ext
        · refine (Category.assoc _ _ _).trans ?_
          rw [lift_fst]
          refine Eq.trans ?_ (lift_fst u₀ x).symm
          refine (Category.assoc x (toUnit Y.over) u').symm.trans ?_
          rw [toUnit_unique (x ≫ toUnit Y.over) (𝟙 _)]
          exact Category.id_comp u'
        · refine (Category.assoc _ _ _).trans ?_
          rw [lift_snd]
          exact (Category.comp_id x).trans (lift_snd u₀ x).symm
      exact (Category.assoc x _ cover).symm.trans (congrArg (· ≫ cover) h3)
    refine Eq.trans ?_ (borelFibreInclusion_apply (Y := ComplexPoint Y.over) 0 x).symm
    show eY (Point.map Ψ x) = _
    rw [h2, h1, Homeomorph.apply_symm_apply]
  refine ⟨complexAnalytification.map Ψ ≫ δ, ?_, ?_, ?_⟩
  · refine hz.trans ?_
    refine (congrArg (homologyMap ℚ (2 * t) δ)
      (rationalFundamentalClass_map_iso t Y.over _ Ψi).symm).trans ?_
    exact (LinearMap.congr_fun (homologyMap_comp ℚ (2 * t) (complexAnalytification.map Ψ) δ)
      (rationalFundamentalClass t Y.over)).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (complexAnalytification.map Ψ ≫ ·) hp).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
      (fun _ _ => rfl) 0) hΨ
  · intro k
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (complexAnalytification.map Ψ ≫ ·) (hpr k)).trans hΨ

end HodgeAtoms

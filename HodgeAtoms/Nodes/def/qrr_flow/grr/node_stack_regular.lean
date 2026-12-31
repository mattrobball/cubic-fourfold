module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_chart_str
import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- The smooth scheme criterion in codimension two implies the corresponding criterion for separated DM stacks. -/
theorem isStackRegularClosedImmersionOfCodimension_two_of_smooth {X Z : StackOver B₀} (d : ℤ)
    (hX : IsSeparatedDMFiniteType X) (hZ : IsSeparatedDMFiniteType Z)
    (sX : SmoothAlgebraicStackOfDimension X (d+2)) (sZ : SmoothAlgebraicStackOfDimension Z d)
    (i : StackOver.Hom Z X) (hi : Stack.IsClosedImmersion i.left)
    (hreg : ∀ {U V : Scheme.{0}} (n : ℕ) (j : V ⟶ U) [AlgebraicGeometry.IsClosedImmersion j]
      (f : U ⟶ Spec (CommRingCat.of ℂ)) [SmoothOfRelativeDimension (n+2) f]
      [SmoothOfRelativeDimension n (j ≫ f)], j.ker.IsLocallyRegular 2) :
    IsStackRegularClosedImmersionOfCodimension 2 i.left := by
  obtain ⟨hXalg, hXsm, hXdim⟩ := sX
  obtain ⟨hZalg, hZsm, hZdim⟩ := sZ
  obtain ⟨hXDM, -, hXft⟩ := hX
  obtain ⟨hZDM, -, hZft⟩ := hZ
  obtain ⟨U0, p0, hp0_et, hp0_surj⟩ := hXDM.exists_etale_atlas
  have holdsMono : ∀ {F G : SchPseudofunctor.{0}} {m : F.StrongTrans G}
      {P Q : MorphismProperty Scheme.{0}},
      (∀ {A B : Scheme.{0}} (g : A ⟶ B), P g → Q g) →
      IsRepresentableWith (HoldsViaSome P) m → IsRepresentableWith (HoldsViaSome Q) m := by
    intro F G m P Q hPQ hm
    refine ⟨hm.1, hm.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hm.2.2 T t
    exact ⟨R, π, hPQ _ hπ⟩
  let c : SmoothAtlas X.X.toSchPseudofunctor :=
    { U := U0
      map := p0
      isSmooth := holdsMono (fun g hg => by have := hg; infer_instance) hp0_et
      isSurjective := hp0_surj }
  have hc_et : IsRepresentableWith (HoldsViaSome @Etale) c.map := hp0_et
  have hc_surj : IsRepresentableWith (HoldsViaSome @Surjective) c.map := hp0_surj
  obtain ⟨Q, j₀, hj₀, b, hsq, hb_et, hb_surj, hb_sm⟩ :=
    exists_isClosedImmersion_chart hi c hc_et hc_surj
  have : AlgebraicGeometry.IsClosedImmersion j₀ := hj₀
  let B : SmoothAtlas Z.X.toSchPseudofunctor :=
    { U := Q, map := b, isSmooth := hb_sm, isSurjective := hb_surj }
  have hcomm_b : b.vcomp Z.toBase = schemeStackMap (j₀ ≫ X.atlasStr c) := by
    obtain ⟨e⟩ := IsTwoCartesian.twoCell hsq
    have hi' : i.left.vcomp X.toBase = Z.toBase := Over.w i
    rw [← hi', schemeStackMap_comp_eq, ← vcomp_eq_schemeStackMap_atlasStr c]
    apply hom_schemeStack_eq_of_iso
    exact (Bicategory.associator (B := SchPseudofunctor.{0}) b i.left X.toBase).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e X.toBase ≪≫ (α_ _ _ _)
  have hBstr : Z.atlasStr B = j₀ ≫ X.atlasStr c := by
    have h := (vcomp_eq_schemeStackMap_atlasStr (B := Z) B).symm.trans hcomm_b
    have ht := congrArg (fun m : (schemeStack Q).toSchPseudofunctor ⟶
      (schemeStack (Spec (.of ℂ))).toSchPseudofunctor =>
        (m.app ⟨op Q⟩).toFunctor.obj (show ULift.{1} (Discrete (Q ⟶ Q)) from ⟨⟨𝟙 Q⟩⟩)) h
    rw [schemeStackMap_app_id, schemeStackMap_app_id] at ht
    exact congrArg (fun y => y.down.as) ht
  have : LocallyOfFiniteType (X.atlasStr c) :=
    atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hXft c
  have : LocallyOfFiniteType (j₀ ≫ X.atlasStr c) := by
    have h := atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hZft B
    rwa [hBstr] at h
  have hsmc : Smooth (X.atlasStr c) := (isSmoothOver_iff_forall_atlas X hXalg).mp hXsm c
  have hsmit : Smooth (j₀ ≫ X.atlasStr c) := by
    have h : Smooth (Z.atlasStr B) := (isSmoothOver_iff_forall_atlas Z hZalg).mp hZsm B
    rwa [hBstr] at h
  have hnoeth : ∀ a : SmoothAtlas X.X.toSchPseudofunctor, IsLocallyNoetherian a.U :=
    fun a => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hXft a
  by_cases hd : 0 ≤ d
  · have hd_eq : d = (d.toNat : ℤ) := (Int.toNat_of_nonneg hd).symm
    have : SmoothOfRelativeDimension (d.toNat + 2) (X.atlasStr c) :=
      smoothOfRelativeDimension_of_atlas hXalg (X.atlasStr c) c.map
        (vcomp_eq_schemeStackMap_atlasStr c) hc_et hc_surj hsmc
          (show d + 2 = ((d.toNat + 2 : ℕ) : ℤ) by omega) hXdim
    have : SmoothOfRelativeDimension d.toNat (j₀ ≫ X.atlasStr c) :=
      smoothOfRelativeDimension_of_atlas hZalg (j₀ ≫ X.atlasStr c) b hcomm_b hb_et hb_surj
        hsmit hd_eq hZdim
    exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c j₀ b hsq
      (hreg d.toNat j₀ (X.atlasStr c)) hnoeth
  · have hQempty : IsEmpty Q :=
      isEmpty_atlas_of_hasDimensionAt_neg hZalg hZft B hb_et hb_surj hZdim (by omega)
    refine isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c j₀ b hsq ?_ hnoeth
    rw [Scheme.IdealSheafData.isLocallyRegular_iff]
    intro y hy
    have hsupp : ↑(j₀.ker.support) = (∅ : Set c.U) := by
      rw [Scheme.Hom.support_ker]
      have hrange : Set.range j₀.base = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨q, _⟩
        exact hQempty.false q
      rw [hrange, closure_empty]
    exact (Set.notMem_empty y (hsupp ▸ hy)).elim

end HodgeAtoms

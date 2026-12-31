module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
import TauCeti.AlgebraicGeometry.Curves.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_nonneg_globally_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.genus_zero_globally_generated_acyclic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeExtension
public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Integral case: on a proper integral curve of dimension at most one over a field, with
`H¹(𝒪_X) = 0`, a line bundle of nonnegative Euler degree has vanishing `H¹`. A nonzero section
(if one exists) cuts out a finite effective Cartier divisor and the tensored ideal sequence
`0 → L ⊗ I → L → L ⊗ 𝒪_D → 0`, with `L ⊗ I ≅ 𝒪_X`, applies the long exact sequence; if there is
no nonzero section, the Euler-characteristic formula forces `H¹(L)` to have dimension zero. -/
private theorem integral_cohomology_h1_subsingleton_of_eulerDegree_nonneg
    {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [AlgebraicGeometry.IsIntegral X]
    [IsProper (X ↘ Spec (.of K))] [RelativeDimensionLE 1 (X ↘ Spec (.of K))]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (L : InvertibleSheaf X)
    (hO1 : Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1))
    (hdeg : 0 ≤ InvertibleSheaf.eulerDegree K L) :
    Subsingleton (Scheme.Modules.Cohomology L.obj 1) := by
  classical
  have := hO1
  have : FiniteDimensional K (Scheme.Modules.Cohomology L.obj 1) :=
    L.finiteDimensional_cohomology_of_isIntegral K (i := 1) (by norm_num)
  by_cases hsec : ∃ v : Scheme.Modules.Cohomology L.obj 0, v ≠ 0
  · obtain ⟨v, hv⟩ := hsec
    let s : Γ(L.obj, ⊤) := Scheme.Modules.cohomologyZeroEquiv L.obj v
    have hs : s ≠ 0 := (AddEquiv.map_ne_zero_iff _).mpr hv
    obtain ⟨I, hI, hclass, -⟩ :=
      L.exists_isEffectiveCartier_eulerDegree_eq_of_ne_zero K s hs
    have : IsFinite (I.subschemeι ≫ X ↘ Spec (.of K)) :=
      hI.isFinite_subschemeι_comp
    -- `L ⊗ I` is the trivial line bundle, since `[I] = [L]⁻¹`.
    have htens : Subsingleton
        (Scheme.Modules.Cohomology (L.tensorProduct hI.toInvertibleSheaf).obj 1) := by
      have hmk : LineBundleClass.mk (L.tensorProduct hI.toInvertibleSheaf) = 1 := by
        rw [LineBundleClass.mk_tensorProduct, hclass, mul_inv_cancel]
      rw [← LineBundleClass.mk_trivial, LineBundleClass.mk_eq_mk_iff] at hmk
      obtain ⟨e⟩ := hmk
      exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e 1).toEquiv
        |>.subsingleton_congr.mpr hO1
    have h₁ : Subsingleton (Scheme.Modules.Cohomology (L.obj ⊗ I.sheaf) 1) :=
      (hI.subsingleton_cohomology_tensor_sheaf_iff L 1).mp htens
    have h₃ : Subsingleton (Scheme.Modules.Cohomology (L.obj ⊗ I.pushforwardSubscheme) 1) := by
      have h := I.subsingleton_cohomology_succ_tensor_pushforwardSubscheme K
        ((InvertibleSheaf.toFixedRankOne X).obj L) 0
      simpa only [InvertibleSheaf.toFixedRankOne_obj_obj,
        ObjectProperty.ιOfLE_obj_obj] using h
    have hS := I.shortExact_tensor_toPushforwardSubscheme L.obj
    have h₂ := Scheme.Modules.subsingleton_cohomology_X₂ hS 1 h₁ h₃
    -- Identify the middle term `L ⊗ 𝒪_X` with `L`.
    let e₂ : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
      eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫
        MonoidalCategory.rightUnitor L.obj
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e₂ 1).toEquiv
      |>.subsingleton_congr.mp h₂
  · push Not at hsec
    have : Subsingleton (Scheme.Modules.Cohomology L.obj 0) :=
      ⟨fun a b ↦ by rw [hsec a, hsec b]⟩
    have he := L.eulerDegree_eq_finrank_sub K
    have hfL0 : Module.finrank K (Scheme.Modules.Cohomology L.obj 0) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hfO1 : Module.finrank K
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hfL0, hfO1] at he
    have h1L : Module.finrank K (Scheme.Modules.Cohomology L.obj 1) = 0 := by
      have hnn := Int.natCast_nonneg
        (Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0))
      have hnn' := Int.natCast_nonneg
        (Module.finrank K (Scheme.Modules.Cohomology L.obj 1))
      omega
    rw [← not_nontrivial_iff_subsingleton]
    intro hnt
    have := hnt
    have hpos := Module.finrank_pos (R := K)
      (M := Scheme.Modules.Cohomology L.obj 1)
    omega

/-- Normalized-component step: under the parent hypotheses, the pullback of `L` to the
normalization of any irreducible component has vanishing first cohomology. The normalization
is proper and integral of relative dimension at most one, its structure sheaf has vanishing
`H¹` by the genus-zero component lemma, and the integral case applies. -/
private theorem h1_subsingleton_pullback_normalization_of_irreducibleComponent
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (hgenus : Stack.GenusZero (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (hnonneg : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L))
    (v : Set X) (hv : v ∈ irreducibleComponents X) :
    let g := X.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
    Subsingleton (Scheme.Modules.Cohomology ((InvertibleSheaf.pullback ν).obj L).obj 1) := by
  classical
  dsimp only
  let g := X.fromSpecResidueField hv.1.genericPoint
  let ν := g.fromNormalization
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
  haveI : IsFinite ν :=
    isFinite_fromNormalization_fromSpecResidueField K (X ↘ Spec (.of K)) hv.1.genericPoint
  haveI : AlgebraicGeometry.IsIntegral g.normalization :=
    Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField hv.1.genericPoint
  haveI hProp : IsProper (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ν ≫ (X ↘ Spec (.of K))))
  haveI hRelDim : RelativeDimensionLE 1 (g.normalization ↘ Spec (.of K)) := by
    have h : RelativeDimensionLE (0 + 1) (ν ≫ (X ↘ Spec (.of K))) := inferInstance
    exact h
  haveI hFd1 : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField K
      (X ↘ Spec (.of K)) hv.1.genericPoint
  haveI hFd0 : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 0) := by
    have hdim : topologicalKrullDim g.normalization ≤ 1 :=
      (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
        (g.normalization ↘ Spec (.of K))).mp hRelDim
    exact Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
      K hdim 0
  have hXunit := genusZeroCurve_structure_sheaf_h1_vanishing hgenus
  have hsub := subsingleton_cohomology_one_normalization_of_irreducibleComponent
    K (X ↘ Spec (.of K)) hXunit hv
  have hO1 : Subsingleton
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) := by
    rw [InvertibleSheaf.trivial_obj]
    exact (Scheme.Modules.subsingleton_cohomology_congr
      (TauCeti.SheafOfModules.freePUnitIsoUnit g.normalization.ringCatSheaf) 1).mpr hsub
  exact integral_cohomology_h1_subsingleton_of_eulerDegree_nonneg
    ((InvertibleSheaf.pullback ν).obj L) hO1 (hnonneg v hv)

/-- On a proper scheme over a field, the global sections of the pushforward of a finitely
presented module to the point are a finite module over the functions of the point. -/
private theorem finite_sections_pushforward_of_isProper
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] (M : X.Modules) [M.IsFinitePresentation] :
    Module.Finite Γ(Spec (.of K), ⊤)
      Γ((Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj M, ⊤) := by
  have h0 : Module.Finite K (Scheme.Modules.Cohomology M 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K M 0
  have h1 : Module.Finite K Γ(M, ⊤) :=
    Module.Finite.equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv K X M)
  let σ : K →+* Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).inv.hom
  have : RingHomSurjective σ :=
    ⟨(ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2⟩
  let f : Γ(M, ⊤) →ₛₗ[σ] Γ((Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj M, ⊤) :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        refine (Scheme.Modules.base_smul_globalSections K X M r x).trans ?_
        rw [Scheme.Modules.baseRingToGlobalSections_apply]
        exact (TauCeti.AlgebraicGeometry.pushforward_obj_smul
          (X ↘ Spec (.of K)) M (U := ⊤) (σ r) x).symm }
  exact Module.Finite.of_surjective f (fun x => ⟨x, rfl⟩)

/-- The vanishing part of the componentwise nonnegative-degree cohomology theorem. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology.h1_vanishing"]
theorem genusZeroCurve_cohomology_h1_vanishing
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (hgenus : Stack.GenusZero (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (hnonneg : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L)) :
    Subsingleton (Scheme.Modules.Cohomology L.obj 1) := by
  have hepi := genusZero_nonneg_globallyGenerated hgenus L hnonneg
  have hdim : topologicalKrullDim X ≤ 1 :=
    ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field (X ↘ Spec (.of K))).mp
      inferInstance).2
  have hO1 := genusZeroCurve_structure_sheaf_h1_vanishing hgenus
  have hfin := finite_sections_pushforward_of_isProper (K := K) L.obj
  obtain ⟨I, hI, π, hπ⟩ := Scheme.Modules.exists_epi_free_of_finite
    ((Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj L.obj)
  have hπ' : @Epi (SheafOfModules (Spec (.of K)).ringCatSheaf) _ _ _ π := hπ
  let s := Stacks.SheafOfModules.generatingSectionsOfEpi
    (M := (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj L.obj) π
  let s' : SheafOfModules.GeneratingSections (R := X.ringCatSheaf)
      ((Scheme.Modules.pullback (X ↘ Spec (.of K))).obj
        ((Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj L.obj)) :=
    @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ s
      (Scheme.Modules.pullback (X ↘ Spec (.of K)))
      (CategoryTheory.Adjunction.leftAdjoint_preservesColimits
        (Scheme.Modules.pullbackPushforwardAdjunction (X ↘ Spec (.of K))))
      (Scheme.Modules.pullbackObjUnitIso (X ↘ Spec (.of K))).symm
  let q : (Scheme.Modules.pullback (X ↘ Spec (.of K))).obj
      ((Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj L.obj) ⟶ L.obj :=
    (Scheme.Modules.pullbackPushforwardAdjunction (X ↘ Spec (.of K))).counit.app L.obj
  have hq : @Epi (SheafOfModules X.ringCatSheaf) _ _ _ q := hepi
  let s'' : SheafOfModules.GeneratingSections (R := X.ringCatSheaf) L.obj :=
    SheafOfModules.GeneratingSections.ofEpi s' q
  have hs'' : s''.IsFiniteType := ⟨hI⟩
  exact (genus_zero_globally_generated_acyclic (X ↘ Spec (.of K)) hdim hO1).1 L.obj
    inferInstance ⟨s'', hs''⟩ 1 le_rfl

end HodgeAtoms

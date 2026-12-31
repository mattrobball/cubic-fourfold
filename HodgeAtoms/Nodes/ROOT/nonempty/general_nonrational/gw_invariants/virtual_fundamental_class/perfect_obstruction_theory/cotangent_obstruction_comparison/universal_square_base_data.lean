module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_unramified_base_change_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.core_data
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.unramified_relative_diagonal_of_isom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.two_fibre_product_lift_fst_snd_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Opposite

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The base geometric, base-structure, diagonal, properness, nodal-trace, and cotangent-morphism
descent package on a fixed comparison square `(B, C, p, q, h, iU, eAbs)` for `(Y, n, β)`, where
`iU` and `eAbs` are bare inputs carrying no slice-inclusion or fibrewise-equivalence hypotheses,
and the duality complex places the pullback of the relative differentials of `y` in degree `0`
and the line of the descent datum `(system.descent π hU hM hc).data` in degree `-1`. -/
def cotangentObstructionComparisonBaseDataOnSquare
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1))
    (eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) : Prop :=
  let S : Scheme := Spec (.of ℂ)
  let moduli := stableMapDMRealization Y n β
  let M := moduli.X
  let U := twoFibreProductStack p q
  let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
  let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
  let y := schemeStackMap Y.structureMap
  ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
    (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π),
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
    IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
    Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
    Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
    IsNormalizedSchemeTraceFamily tr ∧
    nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
    CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
      (twoFibreProductComm p q) hM hU hB hC (SDM Y.scheme) (SDM S) hρ h F eF system hc ∧
    let P := inducedEtaleRingedToposMorphism π hM hU
    let R := unboundedTotalDirectImage P
    let D := (system.descent π hU hM hc).data
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y.scheme)).structureMap).1
    let ΩU := dmModulePullbackObj (SDM Y.scheme) hU F Ω
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj D.line
    let E := R.obj (A ⊗ H)
    Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.scheme) hU hM Ω) ∧
    IsProperStack π

/-- Unfolding characterization of `cotangentObstructionComparisonBaseDataOnSquare`. -/
theorem cotangentObstructionComparisonBaseDataOnSquare_iff
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1))
    (eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) :
    cotangentObstructionComparisonBaseDataOnSquare Y n β p q h iU eAbs ↔
      let S : Scheme := Spec (.of ℂ)
      let moduli := stableMapDMRealization Y n β
      let M := moduli.X
      let U := twoFibreProductStack p q
      let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
      let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
      let y := schemeStackMap Y.structureMap
      ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
        (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
        (b : StackInGroupoids.Hom B (schemeStack S))
        (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
        (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
        (hp : HasSeparatedUnramifiedDiagonal p)
        (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
        (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
        (hc : hasAffineNodalSchemeCharts π),
        IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
        IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
        Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
        Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
        IsNormalizedSchemeTraceFamily tr ∧
        nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
        CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
          (twoFibreProductComm p q) hM hU hB hC (SDM Y.scheme) (SDM S) hρ h F eF system hc ∧
        let P := inducedEtaleRingedToposMorphism π hM hU
        let R := unboundedTotalDirectImage P
        let D := (system.descent π hU hM hc).data
        let Ω := (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y.scheme)).structureMap).1
        let ΩU := dmModulePullbackObj (SDM Y.scheme) hU F Ω
        let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
        let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj D.line
        let E := R.obj (A ⊗ H)
        Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.scheme) hU hM Ω) ∧
        IsProperStack π := by
  rfl

/-- A strong transformation between slice extensions whose restriction along slice inclusions
agrees with a slice-level transformation preserves the structure map of every object. -/
theorem cotangentObstructionComparisonBasePreservation
    {Q₁ Q₂ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (f : sliceExtension Q₁ ⟶ sliceExtension Q₂)
    (i₁ : Q₁ ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (sliceExtension Q₁))
    (i₂ : Q₂ ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (sliceExtension Q₂))
    (φ : Q₁ ⟶ Q₂)
    (hi₁ : IsSliceInclusion.{1, 0, 0, 1} Q₁ i₁)
    (hi₂ : IsSliceInclusion.{1, 0, 0, 1} Q₂ i₂)
    (hι : i₁ ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft f ≅ φ ≫ i₂)
    (T : Scheme.{0}) (a : (totalProj Q₁).Fiber T) :
    SliceExtension.g ((f.app ⟨op T⟩).toFunctor.obj a) = SliceExtension.g a := by
  have hi₁' := hi₁.1
  have hi₂' := hi₂.1
  set g := SliceExtension.g a with hg
  set ξ : Q₁.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber with hξ
  have hia : (i₁.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ = a := by
    rw [hi₁' (Over.mk g)]
    exact SliceExtension.mk_eta a
  have e := (hι.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ
  have hgg : SliceExtension.g (((i₁ ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft f).app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)
      = SliceExtension.g (((φ ≫ i₂).app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) :=
    SliceExtension.g_eq_of_hom e
  have hR : SliceExtension.g (((φ ≫ i₂).app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) = g := by
    show SliceExtension.g ((i₂.app ⟨op (Over.mk g)⟩).toFunctor.obj
      ((φ.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)) = g
    rw [hi₂' (Over.mk g)]
    rfl
  have hL : SliceExtension.g (((i₁ ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft f).app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)
      = SliceExtension.g ((f.app ⟨op T⟩).toFunctor.obj a) := by
    show SliceExtension.g ((f.app ⟨op T⟩).toFunctor.obj
      ((i₁.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)) = _
    rw [hia]
  rw [hL, hR] at hgg
  exact hgg

/-- A strong transformation between slice extensions compatible with slice inclusions is
compatible with the structure maps to the base, up to a 2-isomorphism. -/
theorem cotangentObstructionComparisonBaseCell
    {Q₁ Q₂ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (f : sliceExtension Q₁ ⟶ sliceExtension Q₂)
    (i₁ : Q₁ ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (sliceExtension Q₁))
    (i₂ : Q₂ ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (sliceExtension Q₂))
    (φ : Q₁ ⟶ Q₂)
    (hi₁ : IsSliceInclusion.{1, 0, 0, 1} Q₁ i₁)
    (hi₂ : IsSliceInclusion.{1, 0, 0, 1} Q₂ i₂)
    (hι : i₁ ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft f ≅ φ ≫ i₂) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := sliceExtension Q₁) (G := Pseudofunctor.ofPresheaf.{1}
        (yoneda.obj (Spec (.of ℂ)))))
      (f.vcomp (sliceToBase Q₂)) (sliceToBase Q₁)) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun a => ?_) (fun {a b} f => ?_)⟩
  · obtain ⟨⟨T⟩⟩ := a
    exact Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (by
      have hgg := cotangentObstructionComparisonBasePreservation f i₁ i₂ φ hi₁ hi₂ hι T x
      exact congrArg (fun g : T ⟶ Spec (.of ℂ) =>
        (⟨⟨g⟩⟩ : ULift (Discrete (T ⟶ Spec (.of ℂ))))) hgg)) (fun φ => Discrete.hom_eq))
  · ext x
    exact Discrete.hom_eq


/-- The extended forgetful morphism of the universal stable-map square has separated
unramified relative diagonal: its Isom spaces are pullbacks of the separated unramified
Isom spaces of the stable-map stack along sections, and inherit the properties. -/
theorem cotangentObstructionComparisonForgetfulDiagonal
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [inst : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ))}
    {hBG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid ((prestableCurveStack n (Spec (.of ℂ))).obj ⟨T⟩)}
    {hBS : (prestableCurveStack n (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ)))}
    {iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)}
    {iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n (Spec (.of ℂ))))}
    {p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
      (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X}
    (hSliceM : IsSliceInclusion.{1, 0, 0, 1}
      (degreeStableMapProperty Y n β).fullsubcategory iM)
    (hSliceB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n (Spec (.of ℂ))) iB)
    (hAlgB : IsAlgebraicStack
      (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
    (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB) :
    HasSeparatedUnramifiedDiagonal p := by
  obtain ⟨-, hAlgM, -, hDMstack, hSepStack, -⟩ := stableMapDMRealization_properties.{0} Y n β
  let p' : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))) := p
  have hstrg : ∀ (T : Scheme.{0})
      (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op T⟩),
      (stableMapDMRealization Y n β).str x = SliceExtension.g x := fun T x => rfl
  refine (hasSeparatedUnramifiedDiagonal_iff p).mpr
    ⟨fun T => inferInstance, fun T => inferInstance, ?_⟩
  intro T t
  obtain ⟨eA, eB, hcompat⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{0, 1} p p
      (stableMapDMRealization Y n β).X.toSchPseudofunctor).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at hcompat
  obtain ⟨R, Srep, Urep, m, s, i, -, hm, hs, hpb⟩ :=
    relativeDiagonalTest_isomPullback hAlgM hAlgB
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) p)
      eA eB hcompat T t
  let a : (schemeStack T).toSchPseudofunctor.StrongTrans
      (stableMapDMRealization Y n β).X.toSchPseudofunctor :=
    t ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} p p
  let b : (schemeStack T).toSchPseudofunctor.StrongTrans
      (stableMapDMRealization Y n β).X.toSchPseudofunctor :=
    t ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} p p
  have hRi : i ≫ Srep.isomToBase = R.toBase := by
    rw [← hm, ← Category.assoc, hpb.w, Category.assoc, hs, Category.comp_id]
  have hcomm := ((twoFibreProductComm p' p').hom.as.app ⟨op T⟩).toNatTrans.app
    ((t.app ⟨op T⟩).toFunctor.obj (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
  have hgg2 : SliceExtension.g ((p'.app ⟨op T⟩).toFunctor.obj
        ((a.app ⟨op T⟩).toFunctor.obj (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))
      = SliceExtension.g ((p'.app ⟨op T⟩).toFunctor.obj
        ((b.app ⟨op T⟩).toFunctor.obj (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) :=
    SliceExtension.g_eq_of_hom hcomm
  have hstr : (stableMapDMRealization Y n β).str
        ((a.app ⟨op T⟩).toFunctor.obj (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
      = (stableMapDMRealization Y n β).str
        ((b.app ⟨op T⟩).toFunctor.obj (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) :=
    calc (stableMapDMRealization Y n β).str
          ((a.app ⟨op T⟩).toFunctor.obj (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
        = SliceExtension.g
          ((a.app ⟨op T⟩).toFunctor.obj (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) :=
          hstrg T _
      _ = SliceExtension.g ((p'.app ⟨op T⟩).toFunctor.obj
          ((a.app ⟨op T⟩).toFunctor.obj
            (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) :=
          (cotangentObstructionComparisonBasePreservation p' iM iB p₀
            hSliceM hSliceB ip T _).symm
      _ = SliceExtension.g ((p'.app ⟨op T⟩).toFunctor.obj
          ((b.app ⟨op T⟩).toFunctor.obj
            (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) := hgg2
      _ = SliceExtension.g
          ((b.app ⟨op T⟩).toFunctor.obj (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) :=
          cotangentObstructionComparisonBasePreservation p' iM iB p₀
            hSliceM hSliceB ip T _
      _ = (stableMapDMRealization Y n β).str
          ((b.app ⟨op T⟩).toFunctor.obj
          (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := (hstrg T _).symm
  have hPropS : IsProperHom Srep.isomToBase :=
    ((dmFiniteTypeProperStacks_isSeparated_iff
      (stableMapDMRealization Y n β)).mp hSepStack).2 T a b hstr Srep
  have hSepS : IsSeparatedHom Srep.isomToBase :=
    ((isProperHom_iff Srep.isomToBase).mp hPropS).1
  have hMono : Mono i := by
    have hsMono : Mono s := ⟨fun {Z} f g hfg => by
      have h2 := congrArg (· ≫ Urep.isomToBase) hfg
      simp only [Category.assoc, hs, Category.comp_id] at h2
      exact h2⟩
    refine ⟨fun {Z} f g hfg => hpb.hom_ext hfg ?_⟩
    haveI := hsMono
    apply (cancel_mono s).mp
    rw [Category.assoc, Category.assoc, ← hpb.w, ← Category.assoc, ← Category.assoc, hfg]
  have hSepR : IsSeparatedHom R.toBase := by
    rw [← hRi]
    exact isSeparatedHom_comp_of_mono i Srep.isomToBase hSepS
  have hUnram : HoldsViaSome @Unramified R.toBase := by
    obtain ⟨π, hfu, hlft⟩ := unramified_diagonal_of_dm
      (stableMapDMRealization Y n β).X hDMstack T a b Srep
    have hS : HoldsViaSome @Unramified (m ≫ Urep.isomToBase) := by
      rw [hm]
      exact (holdsViaSome_iff_exists (P := @Unramified) (q := Srep.isomToBase)).mpr
        ⟨π, { toLocallyOfFiniteType := hlft, toFormallyUnramified := hfu }⟩
    exact holdsViaSome_unramified_baseChange_of_comp
      (relativeDiagonalTest_isomSpace_algebraic Urep)
      m s Urep.isomToBase i R.toBase hpb hS
  refine ⟨R, hSepR, ?_⟩
  exact hUnram

/-- Packaging: core data with the absolute lift, composite-test trace compatibility, the
duality isomorphism, cotangent descent, base cells, the diagonal of `p` and properness of
`π` assemble into the base-data package on a fixed comparison square. -/
theorem cotangentObstructionComparisonBaseDataOfCoreData
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (data : UniversalCotangentMorphismDescentCoreData Y n β p q h iU eAbs)
    (hFull : IsUniversalStableMapTargetAbsoluteLift Y n β p q h data.F)
    (hNodal : nodalTraceOnCompositeSchemeTests (TauCeti.Stack.twoFiberProduct.fst p q) p
      data.hU data.hM data.hc data.system)
    (hEiso : Nonempty ((unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism (TauCeti.Stack.twoFiberProduct.fst p q)
          data.hM data.hU)).obj
      (((DerivedCategory.singleFunctor
          (DifferentialStackModules (twoFibreProductStack p q)) 0).obj
        (dmModulePullbackObj data.hY data.hU data.F
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism
            (schemeStackMap Y.structureMap) data.hS data.hY).structureMap).1)) ⊗
      ((DerivedCategory.singleFunctor
          (DifferentialStackModules (twoFibreProductStack p q)) (-1)).obj
        (data.system.descent (TauCeti.Stack.twoFiberProduct.fst p q)
          data.hU data.hM data.hc).data.line))
      ≅ relativeMapObstructionComplex data.F (TauCeti.Stack.twoFiberProduct.fst p q)
          data.hY data.hU data.hM
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism
            (schemeStackMap Y.structureMap) data.hS data.hY).structureMap).1))
    (hDesc : let U : StackInGroupoids.{0} := twoFibreProductStack p q;
      let π : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X :=
        TauCeti.Stack.twoFiberProduct.fst p q;
      let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q;
      CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
        (twoFibreProductComm p q) data.hM data.hU data.hB data.hC data.hY data.hS data.hp'
        h data.F data.eF data.system data.hc)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (hbq : Nonempty (Cell(C, schemeStack (Spec (.of ℂ)); q.vcomp b, h)))
    (hbp : Nonempty (Cell((stableMapDMRealization Y n β).X, schemeStack (Spec (.of ℂ));
      p.vcomp b, (stableMapDMRealization Y n β).toBase)))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (hproper : IsProperStack (TauCeti.Stack.twoFiberProduct.fst p q)) :
    cotangentObstructionComparisonBaseDataOnSquare Y n β p q h iU eAbs :=
  ⟨data.hM, data.hU, data.hB, data.hC, b, data.F, data.eF, hp, data.hp',
    data.tr, data.system, data.hc, data.absoluteLiftComparison, hFull, hbq, hbp,
    data.normalizedTrace, hNodal, hDesc, hEiso, hproper⟩

/-- Assembly on a fixed universal square: the core descent package from
`relativeDualityAndCotangentMorphism`, whose structure map is identified with the slice
structure map of the universal prestable curve, together with the base cells from the slice
compatibilities, the separated unramified diagonal of the forgetful morphism, and properness
of the universal curve projection, gives the base-data package on the square. -/
theorem cotangentObstructionComparisonBaseDataOfSquareData
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [inst : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ))}
    {hBG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid ((prestableCurveStack n (Spec (.of ℂ))).obj ⟨T⟩)}
    {hBS : (prestableCurveStack n (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ)))}
    {hCG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid (((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨T⟩)}
    {hCS : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ)))}
    {iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)}
    {iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n (Spec (.of ℂ))))}
    {iC : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))}
    {p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
      (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X}
    {q : StackInGroupoids.Hom
      (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
      (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X}
    {iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1)}
    {eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}}
    (hSliceM : IsSliceInclusion.{1, 0, 0, 1}
      (degreeStableMapProperty Y n β).fullsubcategory iM)
    (hSliceB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n (Spec (.of ℂ))) iB)
    (hSliceC : IsSliceInclusion.{1, 0, 0, 1}
      ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) iC)
    (hAlgB : IsAlgebraicStack
      (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
    (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q ≅
      ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫ iB)
    (h' : StackInGroupoids.Hom
      (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
      (schemeStack (Spec (.of ℂ))))
    (data : UniversalCotangentMorphismDescentCoreData Y n β p q h' iU eAbs)
    (hFull : IsUniversalStableMapTargetAbsoluteLift Y n β p q h' data.F)
    (hNodal : nodalTraceOnCompositeSchemeTests (TauCeti.Stack.twoFiberProduct.fst p q) p
      data.hU data.hM data.hc data.system)
    (hEiso : let U : StackInGroupoids.{0} := twoFibreProductStack p q;
      let π : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X :=
        TauCeti.Stack.twoFiberProduct.fst p q;
      let D := (data.system.descent π data.hU data.hM data.hc).data;
      let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
        (schemeStackMap Y.structureMap) data.hS data.hY).structureMap).1;
      let FΩ := (modulePullback (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism data.F data.hY data.hU)).obj Ω;
      let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj FΩ;
      let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D.line;
      let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π data.hM data.hU);
      Nonempty (R.obj (A ⊗ H) ≅ relativeMapObstructionComplex data.F π data.hY data.hU data.hM Ω))
    (hDesc : let U : StackInGroupoids.{0} := twoFibreProductStack p q;
      let π : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X :=
        TauCeti.Stack.twoFiberProduct.fst p q;
      let ρ : StackInGroupoids.Hom U
          (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X :=
        TauCeti.Stack.twoFiberProduct.snd p q;
      CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
        (twoFibreProductComm p q) data.hM data.hU data.hB data.hC data.hY data.hS data.hp'
        h' data.F data.eF data.system data.hc) :
    cotangentObstructionComparisonBaseDataOnSquare Y n β p q
      (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase
      iU eAbs := by
  have hh : h' = (StackOver.ofSlice ((universalPrestableCurve.{0} n).over
      (Spec (.of ℂ))) hCG hCS).toBase := by
    have hh2 := IsUniversalStableMapTargetAbsoluteLift.eq_sliceToBase Y n β _ _ _ _ hFull
    obtain ⟨hC', hh'⟩ := hh2
    exact hh'.trans rfl
  subst hh
  have hcell_q := cotangentObstructionComparisonBaseCell q iC iB
    ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) hSliceC hSliceB iq
  have hcell_p := cotangentObstructionComparisonBaseCell p iM iB p₀ hSliceM hSliceB ip
  have hproper : IsProperStack (TauCeti.Stack.twoFiberProduct.fst p q) :=
    (nodalSchemeCharts_proper_flat_fp (TauCeti.Stack.twoFiberProduct.fst p q)
      data.hU data.hM data.hc).1
  have hp := cotangentObstructionComparisonForgetfulDiagonal Y n β
    hSliceM hSliceB hAlgB ip
  exact cotangentObstructionComparisonBaseDataOfCoreData Y n β _ _ _ _ _ data hFull
    hNodal hEiso hDesc _ hcell_q hcell_p hp hproper

/-- The universal stable-map comparison square carries the base-structure morphism `b : B ⟶ Spec ℂ`
compatible with `q` and `p`, separated unramified diagonal for `p`, properness of the universal
curve `π`, the absolute target lift `F`, normalized nodal trace descent data with composite-test
compatibility, cotangent-morphism descent on the square, and the isomorphism identifying the
duality complex with `relativeMapObstructionComplex`. -/
@[blueprint "cotangent_obstruction_comparison_universal_square_base_data"]
theorem cotangentObstructionComparisonUniversalSquareBaseData
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    stableMapUniversalSquareWith Y n β none (some (fun {B C} p q h iU eAbs =>
      cotangentObstructionComparisonBaseDataOnSquare Y n β p q h iU eAbs)) := by
  classical
  have hRel := relativeDualityAndCotangentMorphism Y n β
  rw [stableMapUniversalSquareWith_eq] at hRel ⊢
  rcases hRel with ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq, hData⟩
  rcases hData with ⟨hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC, hFaith, hRepP, hRepQ,
    hHom, hComp⟩
  rcases hComp with ⟨hUG, hUS, hDMU, hRepPi, hPullback, iU, eAbs, eπ, ep', hNatPi, hNatP',
    hSliceU, hEquiv, hCell, hRel'⟩
  refine ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC, hFaith, hRepP, hRepQ, hHom, ?_⟩
  refine ⟨hUG, hUS, hDMU, hRepPi, hPullback, iU, eAbs, eπ, ep', hNatPi, hNatP',
    hSliceU, hEquiv, hCell, ?_⟩
  obtain ⟨h', data, hFull, hNodal, hEiso, -, hDesc⟩ := hRel'
  exact cotangentObstructionComparisonBaseDataOfSquareData Y n β
    (inst := degreeStableMapProperty_isClosed Y n β) hSliceM hSliceB hSliceC
    hAlgB ip iq h' data hFull hNodal hEiso hDesc

end HodgeAtoms.Stack

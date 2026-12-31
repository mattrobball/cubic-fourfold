module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)
/-- Every leg from a scheme object to a nodal chart admits an étale scheme marking and an identity section pair inducing a bijection on sections. -/
theorem nodalSchemeSlice_mark
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) {I : Type v}
    (U : I → NodalSchemeChart f)
    (hu : ∀ a, IsRepresentableWith (HoldsViaSome @Etale) (U a).toCurve) :
    let A := fun a => (⟨AlgSpace.ofScheme.obj (U a).curve, (U a).toCurve, hu a⟩ : Site(X))
    ∀ d : ∀ a, NodalSchemeSliceData hX (A a),
    let D := fun z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g}) => (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))
    let M := fun a : I => (letI := sliceForget_isContinuous hX (A a)
      SheafOfModules.pushforward.{u+1} (F := sliceForgetFunctor hX (A a)) (d a).φ).obj (U a).etaleLine
    ∀ (a : I) (z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g}))
      (u : D z ⟶ A a),
    ∃ (i : z.1 ⟶ (U a).curve)
      (l : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap i).vcomp (U a).toCurve))
      (p : (sectionPairPresheaf (schemeStackMap i) ((sliceForgetFunctor hX (A a)).obj (Over.mk u))
        DM[(U a).curve] DM[z.1]).obj (op (identityChart (AlgSpace.ofScheme.obj z.1)))),
      Etale i ∧ u.φ.hom = yoneda.map i ∧ HEq u.iso l ∧
      p.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) ∧
      Function.Bijective (fun x : (M a).val.obj (op (Over.mk u)) =>
        etaleSectionPullbackPub (schemeStackMap i) DM[(U a).curve] DM[z.1] (U a).etaleLine
          ((sliceForgetFunctor hX (A a)).obj (Over.mk u)) _ p x) := by
  intro A d D M a z u
  let i : z.1 ⟶ (U a).curve := AlgSpace.ofScheme.preimage u.φ
  have hi : u.φ.hom = yoneda.map i := by
    exact congrArg (fun k : AlgSpace.ofScheme.obj z.1 ⟶ AlgSpace.ofScheme.obj (U a).curve =>
      k.hom) (AlgSpace.ofScheme.map_preimage u.φ).symm
  let V := (sliceForgetFunctor hX (A a)).obj (Over.mk u)
  have he : schemeStackMap i = V.v := by
    rw [schemeStackMap_def, ← hi]
    rfl
  have ei := etale_of_isRepresentableWith_etale_schemeStackMap i (he.symm ▸ V.isEtale)
  refine Exists.intro i ?_
  rw [he]
  let p := chartIdentityPair DM[(U a).curve] V
  have hp : p.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) :=
    chartIdentityPair_fst DM[(U a).curve] V
  refine ⟨u.iso, p, ei, hi, HEq.rfl, hp, ?_⟩
  have : IsIso p.1 := by
    rw [hp]
    suffices IsIso (sliceMap (identityChart (AlgSpace.ofScheme.obj z.1))) from this
    rw [identityChart_eq]
    change IsIso (𝟙 (AlgSpace.ofScheme.obj z.1))
    infer_instance
  exact etaleSectionPullbackPub_bijective_of_isIso DM[(U a).curve] DM[z.1]
    V.v V.isEtale (U a).etaleLine V _ p

end HodgeAtoms

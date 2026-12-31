module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_point_rank
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Kb(" U "," t ")" => AlgebraicClosure ↥(Scheme.residueField U t)
local notation "gm(" U "," t ")" =>
  (Spec.map (CommRingCat.ofHom (algebraMap ↥(Scheme.residueField U t)
    (AlgebraicClosure ↥(Scheme.residueField U t)))) ≫ Scheme.fromSpecResidueField U t)
local notation "St(" X ")" => StackInGroupoids.toSchPseudofunctor X

variable {Q : StackInGroupoids.{0}}

/-- A map of schemes over a stack, given by an isomorphism of the object over the source
with the pullback of the object over the target, gives an isomorphism between the map of the
source to the stack and the composite through the target. -/
theorem bigJFixed_test_point_cell {y' y : Q.toSchPseudofunctor.CoGrothendieck}
    (b : y'.base ⟶ y.base)
    (φ : y'.fiber ≅ (Q.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y.fiber) :
    Nonempty (@Iso (St(schemeStack y'.base) ⟶ St(Q)) _ (projectiveBundlePoint y')
      ((schemeStackMap b).vcomp (projectiveBundlePoint y))) := by
  let η : St(schemeStack y'.base) ⟶ St(Q) := (schemeStackMap b).vcomp (projectiveBundlePoint y)
  have h : (Q.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y.fiber =
      (Pseudofunctor.yonedaEvaluation Q.toSchPseudofunctor y'.base).obj η := by
    change _ = (Q.toSchPseudofunctor.map (𝟙 y'.base ≫ b).op.toLoc).toFunctor.obj y.fiber
    rw [Category.id_comp]
  exact ⟨(Pseudofunctor.yonedaPullback Q.toSchPseudofunctor y'.base).mapIso (φ ≪≫ eqToIso h) ≪≫
    (Pseudofunctor.yonedaUnitIsoApp Q.toSchPseudofunctor y'.base η).symm⟩

/-- The rank of a complex perfect of amplitude in `[-1, 0]` at the geometric point over a point
of a scheme over the stack is the rank at the geometric point over its image under a map of
schemes over the stack. -/
theorem bigJFixed_test_rank_hom (hQ : IsDeligneMumford Q) {A : D[Q]}
    (hA : PerfectAmplitudeComplex Q hQ A) (y' y : Q.toSchPseudofunctor.CoGrothendieck)
    (b : y'.base ⟶ y.base)
    (φ : y'.fiber ≅ (Q.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y.fiber) (t : y'.base) :
    bigJFixed_point_rank hQ (GeometricPoint.mk Kb(y'.base,t)
      ((schemeStackMap gm(y'.base,t)).vcomp (projectiveBundlePoint y'))) A =
    bigJFixed_point_rank hQ (GeometricPoint.mk Kb(y.base,b t)
      ((schemeStackMap gm(y.base,b t)).vcomp (projectiveBundlePoint y))) A := by
  obtain ⟨ω, hω⟩ := bigJFixed_closure_point_map b t
  obtain ⟨β⟩ := bigJFixed_test_point_cell b φ
  have e₁ : bigJFixed_point_rank hQ (GeometricPoint.mk Kb(y'.base,t)
      ((schemeStackMap ω).vcomp ((schemeStackMap gm(y.base,b t)).vcomp
        (projectiveBundlePoint y)))) A =
      bigJFixed_point_rank hQ (GeometricPoint.mk Kb(y.base,b t)
        ((schemeStackMap gm(y.base,b t)).vcomp (projectiveBundlePoint y))) A :=
    bigJFixed_point_rank_extend hQ hA
      (GeometricPoint.mk Kb(y.base,b t)
        ((schemeStackMap gm(y.base,b t)).vcomp (projectiveBundlePoint y)))
      (GeometricPoint.mk Kb(y'.base,t) (schemeStackMap ω))
  rw [← e₁]
  have hc : (schemeStackMap gm(y'.base,t)).vcomp (schemeStackMap b) =
      (schemeStackMap ω).vcomp (schemeStackMap gm(y.base,b t)) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hω]
  let f₁ : St(schemeStack (Spec (CommRingCat.of Kb(y'.base,t)))) ⟶ St(schemeStack y'.base) :=
    schemeStackMap gm(y'.base,t)
  let f₂ : St(schemeStack y'.base) ⟶ St(schemeStack y.base) := schemeStackMap b
  let f₃ : St(schemeStack (Spec (CommRingCat.of Kb(y'.base,t)))) ⟶
      St(schemeStack (Spec (CommRingCat.of Kb(y.base,b t)))) := schemeStackMap ω
  let f₄ : St(schemeStack (Spec (CommRingCat.of Kb(y.base,b t)))) ⟶ St(schemeStack y.base) :=
    schemeStackMap gm(y.base,b t)
  let p : St(schemeStack y.base) ⟶ St(Q) := projectiveBundlePoint y
  have hc' : f₁ ≫ f₂ = f₃ ≫ f₄ := hc
  exact bigJFixed_point_rank_cell hQ hA
    (Bicategory.whiskerLeftIso f₁ β ≪≫ (α_ f₁ f₂ p).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hc') p ≪≫ α_ f₃ f₄ p)

end HodgeAtoms.Stack

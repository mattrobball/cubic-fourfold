module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.map_dual_evaluation

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)

/-- In the canonical identification of its terms with duals, the differential of the signed dual
is signed precomposition with the differential of the complex. -/
private theorem sheafCochainDual_d_scale {C : Type w} [SmallCategory.{w} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (i j : ℤ) :
    let r : ∀ i, ((sheafCochainDual R).obj (op P)).X i ≅ (ihom (P.X (-i))).obj (𝟙_ _) :=
      fun i => CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
    ((sheafCochainDual R).obj (op P)).d i j ≫ (r j).hom =
      ((i + 1).negOnePow : ℤ) • ((r i).hom ≫ (pre (P.d (-j) (-i))).app (𝟙_ _)) := by
  intro r
  let A := SheafOfModules.{w} (ringCatSheaf R)
  let U : CochainComplex A ℤ := ((MonoidalClosed.internalHom.flip.obj
    (𝟙_ A)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((CochainComplex.opEquivalence A).functor.obj (op P))
  have h := CochainComplex.scaleDifferential_d U (fun k => (k + 1).negOnePow) i j
  have hu : U.d i j = (pre (P.d (-j) (-i))).app (𝟙_ A) := by
    simp [U, A, CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence]
  rw [hu] at h
  exact h

/-- For a morphism of ringed topoi and a complex of modules, the map from the pullback of the
signed termwise dual to the signed termwise dual of the pullback, given in each degree by the
comparison of the pullback of a dual with the dual of the pullback. -/
@[blueprint "pullback_cochain_dual_comparison"]
noncomputable def pullbackCochainDualComparison
    [hadd : (modulePullback R S g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    ((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((sheafCochainDual R).obj (op P)) ⟶
      (sheafCochainDual S).obj
        (op (((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) :=
  letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
  let F := (modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)
  let r : ∀ i, ((sheafCochainDual R).obj (op P)).X i ≅ (ihom (P.X (-i))).obj (𝟙_ _) :=
    fun i => CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
  let t : ∀ i, ((sheafCochainDual S).obj (op (F.obj P))).X i ≅
      (ihom ((modulePullback R S g).obj (P.X (-i)))).obj (𝟙_ _) :=
    fun i => CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
  { f i := (modulePullback R S g).map (r i).hom ≫
      monoidalInternalDualComparison (modulePullback R S g) (P.X (-i)) ≫ (t i).inv
    comm' i j _ := monoidalInternalDualComparison_signed_comm (modulePullback R S g)
      (P.d (-j) (-i)) (r i) (r j) (t i) (t j) ((i + 1).negOnePow : ℤ) _ _
      (sheafCochainDual_d_scale R P i j) (sheafCochainDual_d_scale S (F.obj P) i j) }

/-- The comparison of the pullback of the signed dual with the signed dual of the pullback is, in
each degree, the comparison of the pullback of a dual with the dual of the pullback. -/
theorem pullbackCochainDualComparison_f [hadd : (modulePullback R S g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (i : ℤ) :
    letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
    let F := (modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)
    let r : ((sheafCochainDual R).obj (op P)).X i ≅ (ihom (P.X (-i))).obj (𝟙_ _) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
    let t : ((sheafCochainDual S).obj (op (F.obj P))).X i ≅
        (ihom ((modulePullback R S g).obj (P.X (-i)))).obj (𝟙_ _) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
    (pullbackCochainDualComparison R S g P).f i ≫ t.hom = (modulePullback R S g).map r.hom ≫
      monoidalInternalDualComparison (modulePullback R S g) (P.X (-i)) := by
  intro F r t
  letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
  exact (Category.assoc _ _ _).trans (congrArg (fun u => (modulePullback R S g).map r.hom ≫ u)
    (((Category.assoc _ _ _).trans (congrArg _ t.inv_hom_id)).trans (Category.comp_id _)))

end HodgeAtoms.Stack

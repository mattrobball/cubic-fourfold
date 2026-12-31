module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain

import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)

/-- Both maps of the action groupoid have exact pullback, so either
cochain comparison is invertible. -/
theorem actionPullbackCochainComparison :
    let p := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
    IsIso (Sheaf.ringedToposPullbackCochainComparison _ _
      (inducedEtaleRingedToposMorphism p hX hG)) ∧
    IsIso (Sheaf.ringedToposPullbackCochainComparison _ _
      (inducedEtaleRingedToposMorphism a.smul hX hG)) := by
  have hg : IsRepresentableWith (HoldsViaSome @Flat) (groupToBase (G := G)) :=
    schemeStackMap_representableFlat G.hom
  constructor
  · have he := isRepresentableWith_fst_of_isTwoCartesian
      (isTwoCartesian_groupSchemeActionProjection (G := G) (toBaseX := toBase)) hg
    have ⟨h₁, h₂⟩ := representableFlat_modulePullback_exact _ hX hG he
    exact exactPullbackCochainComparison_isIso _ _ _
  · have he := isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_groupSchemeAction a) hg
    have ⟨h₁, h₂⟩ := representableFlat_modulePullback_exact _ hX hG he
    exact exactPullbackCochainComparison_isIso _ _ _

/-- The derived projection-to-action isomorphism of a marked linearized
complex, using the exact pullback comparisons on the two sides. -/
def linearizedCochainDescentIso
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {K : DerivedCategory (DifferentialStackModules X)}
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d n (n + 1)))
    (e : DerivedCategory.Q.obj C ≅ K) :
    (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).obj K ≅
    (dmStackDerivedPullback a.smul hX hG).obj K := by
  let U := (groupSchemeActionProduct G ⟨X, toBase⟩).X
  let p := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
  let φ := inducedEtaleRingedToposMorphism p hX hG
  let ψ := inducedEtaleRingedToposMorphism a.smul hX hG
  let F := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing U.toSchPseudofunctor) φ
  let A := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing U.toSchPseudofunctor) ψ
  have : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  have : A.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ ψ).choose
  let F' := dmModulePullback p hX hG
  let A' := dmModulePullback a.smul hX hG
  letI : F'.Additive := by
    unfold F' dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  letI : A'.Additive := by
    unfold A' dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ ψ).choose
  let j : (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C ⟶
      (A'.mapHomologicalComplex (ComplexShape.up ℤ)).obj C :=
    { f := fun n => (lin n).lin.hom
      comm' := fun i j hij => by
        change i + 1 = j at hij
        subst j
        exact (diff i).symm }
  have hj : ∀ n, IsIso (j.f n) := fun n => (lin n).lin.isIso_hom
  have hj' := HomologicalComplex.Hom.isIso_of_components j
  let m : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C ⟶
      (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj C := by
    have t := j
    unfold F' A' dmModulePullback at t
    exact t
  have hm : IsIso m := by
    unfold F' A' dmModulePullback at hj'
    exact hj'
  have hP : IsIso (Sheaf.ringedToposPullbackCochainComparison _ _ φ) :=
    (actionPullbackCochainComparison hX a hG).1
  have hA : IsIso (Sheaf.ringedToposPullbackCochainComparison _ _ ψ) :=
    (actionPullbackCochainComparison hX a hG).2
  unfold dmStackDerivedPullback
  exact (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing U.toSchPseudofunctor) φ).mapIso e.symm ≪≫
    asIso ((Sheaf.ringedToposPullbackCochainComparison _ _ φ).app C) ≪≫
    asIso ((DerivedCategory.Q (C := DifferentialStackModules U)).map m) ≪≫
    (asIso ((Sheaf.ringedToposPullbackCochainComparison _ _ ψ).app C)).symm ≪≫
    (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing U.toSchPseudofunctor) ψ).mapIso e

/-- The comparison constructed using flat pullback commutes with the marking. -/
theorem linearizedCochainCompat
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {K : DerivedCategory (DifferentialStackModules X)}
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d n (n + 1)))
    (e : DerivedCategory.Q.obj C ≅ K)
    (desc : EquivariantActionGroupoidDescent S G hX a K hG (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _))
    (h : desc.descentIso = linearizedCochainDescentIso hX a hG hT C lin diff e) :
    CochainPresentationCompatSquare hX a hG hT desc C lin diff e := by
  rw [CochainPresentationCompatSquare_iff]
  dsimp only
  rw [h]
  simp only [linearizedCochainDescentIso, id_eq, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    asIso_hom, asIso_inv, Category.assoc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id]
  rw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp,
    IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.presentation_square_cochain_compat_double

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.quotient
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.comparisons
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import StacksFrontier.Algebra.Homology.Embedding.TruncLEDegreewise
import TauCeti.Algebra.Homology.Embedding.CochainComplex

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On a Deligne–Mumford stack with a group scheme action and DM action and triple products, let a termwise quasi-coherent linearized complex with equivariant differential represent a perfect object of amplitude [−1,0]. It admits an equivariant quasi-isomorphism to a termwise linearized complex with equivariant differential, zero below degree −1 and quasi-coherent in nonnegative degrees. -/
theorem exists_equivariantLowerTruncation {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {t : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X t)
    (hp : IsDeligneMumford (groupSchemeActionProduct G ⟨X, t⟩).X)
    (ht : IsDeligneMumford (tripDom (G := G) t))
    {K : DerivedCategory (DifferentialStackModules X)}
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (l : ∀ i, DmStackModuleLinearization S G hX a hp ht (C.X i))
    (hl : ∀ i, (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩)
      hX hp).map (C.d i (i+1)) ≫ (l (i+1)).lin.hom =
      (l i).lin.hom ≫ (dmModulePullback a.smul hX hp).map (C.d i (i+1)))
    (m : DerivedCategory.Q.obj C ≅ K) (hK : PerfectAmplitudeComplex X hX K)
    (hq : ∀ i, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (C.X i)) :
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp
    let A := dmModulePullback a.smul hX hp
    ∃ (D : CochainComplex (DifferentialStackModules X) ℤ)
      (r : ∀ i, DmStackModuleLinearization S G hX a hp ht (D.X i))
      (_ : ∀ i, P.map (D.d i (i+1)) ≫ (r (i+1)).lin.hom =
        (r i).lin.hom ≫ A.map (D.d i (i+1)))
      (e : C ⟶ D), QuasiIso e ∧ D.IsStrictlyGE (-1) ∧
      (∀ i : ℤ, 0 ≤ i → SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (D.X i)) ∧
      ∀ i, P.map (e.f i) ≫ (r i).lin.hom = (l i).lin.hom ≫ A.map (e.f i) := by
  intro P A
  let e := C.πTruncGE (-1)
  have he : QuasiIso e := by
    apply (C.quasiIso_πTruncGE_iff (-1)).2
    rw [CochainComplex.isGE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact ((perfectAmplitudeComplex_qc_bounded hX K hK).2 i (by omega) (by omega)).of_iso
      (((DerivedCategory.homologyFunctorFactors _ i).app C).symm ≪≫
        (DerivedCategory.homologyFunctor _ i).mapIso m)
  have hi : ∀ i : ℤ, -1 < i → IsIso (e.f i) :=
    Stacks.CochainComplex.isIso_πTruncGE_f_of_lt C (-1)
  have hep : ∀ i, Epi (e.f i) := fun i => by
    exact (HomologicalComplex.eval _ _ i).map_epi e
  let p := groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩
  have : P.Additive := dmModulePullback_additive p hX hp
  have : A.Additive := dmModulePullback_additive a.smul hX hp
  have : P.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_adjunction
    (dmModulePullbackAdj p hX hp)
  choose f hf using truncatedProjectionQuotient P A e (fun i => (l i).lin) hl
    (dmModulePullbackAdj p hX hp) (dmModulePullbackAdj a.smul hX hp) hi
  choose r hr using fun i => dmLinearizationOfEpi hX a hp ht (e.f i) (l i) (f i) (hf i)
  have hh : ∀ i, P.map (e.f i) ≫ (r i).lin.hom = (l i).lin.hom ≫ A.map (e.f i) := by
    intro i
    rw [hr i]
    exact hf i
  refine ⟨C.truncGE (-1), r, truncatedProjectionIntertwines P A e (fun i => (l i).lin)
    hl (fun i => (r i).lin) hh, e, he, inferInstance, ?_, hh⟩
  intro i h
  have := hi i (by omega)
  exact (SheafOfModules.isQuasicoherent.{1,1,1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso (asIso (e.f i)) (hq i)

end HodgeAtoms

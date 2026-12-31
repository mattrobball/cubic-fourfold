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

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.linearized.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.double_map
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Let a flat group scheme act on a Deligne–Mumford stack with DM action and triple products. Let C be a termwise linearized complex with equivariant differentials, zero below −1 and representing a perfect object of amplitude [−1,0]. Given a linearized module B mapping to cycles in degree zero equivariantly in C⁰ and surjectively on H⁰, there is an equivariant arrow N → B with a quasi-isomorphism from its double to C. The quasi-isomorphism intertwines every termwise linearization agreeing with those of N and B in the two indicated degrees with that of C. -/
theorem equivariantPullbackDouble {S : Scheme.{0}} {G : Over S} [GrpObj G] [AlgebraicGeometry.Flat G.hom]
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
    (hC : C.IsStrictlyGE (-1))
    (B : DifferentialStackModules X)
    (b : DmStackModuleLinearization S G hX a hp ht B)
    (u : B ⟶ C.cycles 0) (hu : Epi (u ≫ C.homologyπ 0))
    (he : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩)
      hX hp).map (u ≫ C.iCycles 0) ≫ (l 0).lin.hom =
      b.lin.hom ≫ (dmModulePullback a.smul hX hp).map (u ≫ C.iCycles 0)) :
    ∃ (N : DifferentialStackModules X) (d : N ⟶ B)
      (v : DmStackModuleLinearization S G hX a hp ht N)
      (hd : (projectionModulePullback S G hX a hp).map d ≫ b.lin.hom =
        v.lin.hom ≫ (actionModulePullback S G hX a hp).map d)
      (f : (cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj (Arrow.mk d) ⟶ C),
      QuasiIso f ∧
      ∀ r : ∀ i, DmStackModuleLinearization S G hX a hp ht
          (((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj (Arrow.mk d)).X i),
        r (-1) = dmStackModuleLinearizationCast hX hp ht
          (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk d)).symm v →
        r ((-1 : ℤ) + 1) = dmStackModuleLinearizationCast hX hp ht
          (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk d)).symm b →
        ∀ i : ℤ, (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩)
          hX hp).map (f.f i) ≫ (l i).lin.hom =
          (r i).lin.hom ≫
            (dmModulePullback a.smul hX hp).map (f.f i) := by
  have hz (i : ℤ) (hi : i ≠ -1) (hj : i ≠ 0) : Limits.IsZero (C.homology i) := by
    exact ((perfectAmplitudeComplex_qc_bounded hX K hK).2 i hi hj).of_iso
      ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) i).symm.app C ≪≫
        (DerivedCategory.homologyFunctor (DifferentialStackModules X) i).mapIso m)
  have sq := IsPullback.of_hasPullback (C.d (-1) 0) (u ≫ C.iCycles 0)
  obtain ⟨v, hv, hd⟩ := equivariantPullbackLinearization hX a hp ht sq
    (l (-1)) b (l 0) (hl (-1)) he
  obtain ⟨f, hf, h₁, h₀⟩ := quasiIsoPullbackDouble C hC hz u hu _ _ sq
  refine ⟨_, _, v, hd, f, hf, ?_⟩
  intro r hr₁ hr₀ i
  let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp
  let A := dmModulePullback a.smul hX hp
  have transported {D E F : DifferentialStackModules X} (e : D = E) (p : E ⟶ F)
      (s : DmStackModuleLinearization S G hX a hp ht E)
      (z : DmStackModuleLinearization S G hX a hp ht F)
      (w : P.map p ≫ z.lin.hom = s.lin.hom ≫ A.map p) :
      P.map (eqToHom e ≫ p) ≫ z.lin.hom =
        (dmStackModuleLinearizationCast hX hp ht e.symm s).lin.hom ≫ A.map (eqToHom e ≫ p) := by
    subst e
    rw [dmStackModuleLinearizationCast_lin_hom, eqToHom_refl, Category.id_comp]
    change P.map p ≫ z.lin.hom = (P.map (𝟙 D) ≫ s.lin.hom ≫ A.map (𝟙 D)) ≫ A.map p
    rw [P.map_id, A.map_id, Category.id_comp, Category.comp_id]
    exact w
  by_cases hi : i = -1
  · subst i
    rw [h₁, hr₁]
    exact transported _ _ v (l (-1)) hv
  by_cases hj : i = 0
  · subst i
    change r 0 = _ at hr₀
    rw [h₀, hr₀]
    exact transported _ _ b (l 0) he
  have : P.Additive := dmModulePullback_additive _ _ _
  exact (P.map_isZero (HomologicalComplex.isZero_double_X
    (Limits.pullback.snd (C.d (-1) 0) (u ≫ C.iCycles 0))
    (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) i hi hj)).eq_of_src _ _

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.natural
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.equivariant_edge
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.exact
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.linearize
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.linearize_subquotient
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.derived
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

public noncomputable section
open CategoryTheory Pretriangulated Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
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

/-- Remove complementary summands in cohomology by modifying the two end terms. -/
theorem linearizedCochainCorrection
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {K : DerivedCategory (DifferentialStackModules X)}
    (J : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (J.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (J.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (J.d n (n + 1)))
    (hj : (∀ n, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (J.X n))) (_ : J.IsStrictlyGE (-1)) (_ : J.IsStrictlyLE 0)
    (h : K ⟶ DerivedCategory.Q.obj J) :
    let P := @dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
      (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    let F := @dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
      a.smul hX hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    let θ := linearizedCochainDescentIso (K := DerivedCategory.Q.obj J) hX a hG hT J lin diff
        (Iso.refl (DerivedCategory.Q.obj J))
    (∀ n : ℤ, let H := @DerivedCategory.homologyFunctor (DifferentialStackModules X) _ _ (smallEtaleHasDerivedCategory X) n
      ∃ (r : H.obj (DerivedCategory.Q.obj J) ⟶ H.obj K)
        (b : DmStackModuleLinearization S G hX a hG hT (H.obj (DerivedCategory.Q.obj J))),
        H.map h ≫ r = 𝟙 _ ∧
        @IsInducedCohomologyLinearization (groupSchemeActionProduct G ⟨X, toBase⟩).X X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.smul hX hG
          (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _)
          (DerivedCategory.Q.obj J) θ.hom n b.lin.hom ∧
        (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (r ≫ H.map h) ≫ b.lin.hom =
          b.lin.hom ≫ (dmModulePullback a.smul hX hG).map (r ≫ H.map h)) →
    ∃ (V W : DerivedCategory (DifferentialStackModules X))
      (l : V ⟶ DerivedCategory.Q.obj J) (p : DerivedCategory.Q.obj J ⟶ W)
      (δ : W ⟶ V⟦(1 : ℤ)⟧) (v : P.obj V ⟶ F.obj V)
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d n (n + 1)))
      (q : V ⟶ DerivedCategory.Q.obj C),
      W.IsGE 0 ∧ Triangle.mk l p δ ∈ distTriang _ ∧
      (DerivedCategory.homologyFunctor _ 0).map h ≫ (DerivedCategory.homologyFunctor _ 0).map p = 0 ∧
      (∀ n, let H := @DerivedCategory.homologyFunctor (DifferentialStackModules X) _ _ (smallEtaleHasDerivedCategory X) n
        ∃ (r : H.obj (DerivedCategory.Q.obj J) ⟶ H.obj K)
          (e : H.obj (DerivedCategory.Q.obj C) ≅ H.obj K),
          H.map h ≫ r = 𝟙 _ ∧ H.map l ≫ r = H.map q ≫ e.hom) ∧
      (∀ n, Mono ((DerivedCategory.homologyFunctor _ n).map (F.map l))) ∧
      P.map l ≫ θ.hom = v ≫ F.map l ∧
      P.map q ≫ (linearizedCochainDescentIso (K := DerivedCategory.Q.obj C) hX a hG hT C lin diff
        (Iso.refl (DerivedCategory.Q.obj C))).hom = v ≫ F.map q ∧
      (∀ n, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (C.X n)) ∧ (∃ j, C.IsStrictlyLE j) := by
  intro P F θ hh
  have hexP := (actionPullback_exact hX a hG hT).1
  have hexA := (actionPullback_exact hX a hG hT).2.1
  have := hexP.2
  have := hexA.1
  have := dmModulePullback_additive (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
  have := dmModulePullback_additive a.smul hX hG
  have hi0 : IsIso (J.iCycles 0) := J.isIso_iCycles 0 1 (by simp)
    ((CochainComplex.isZero_of_isStrictlyLE J 0 1 (by omega)).eq_of_tgt _ _)
  have hi1 : IsIso (J.pOpcycles (-1)) := J.isIso_pOpcycles (-2) (-1) (by simp)
    ((CochainComplex.isZero_of_isStrictlyGE J (-1) (-2) (by omega)).eq_of_src _ _)
  obtain ⟨r0, b0, hr0, hb0, hc0⟩ := hh 0
  obtain ⟨r1, b1, hr1, hb1, hc1⟩ := hh (-1)
  have hqH := fun n => isQuasicoherent_of_iso hX (isQuasicoherent_homology hX J hj n)
    ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).app J).symm
  obtain ⟨V, C, W, l, p, q, w, linV, linC, hS, hW, hC, hhp, hmono, ⟨e0, he0⟩, ⟨e1, he1⟩, hother,
    dV, dC, hl, hq⟩ := twoTermCorrection_linearized
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG)
    (dmModulePullback a.smul hX hG)
    (fun M => {x : DmStackModuleLinearization S G hX a hG hT M //
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M})
    (fun _ x => x.1.lin.hom)
    (fun x y φ hφ ι w hK => by
      obtain ⟨k, hk⟩ := exists_linearization_of_isKernel hX a hG hT x.1 y.1 φ hφ ι w hK
      exact ⟨⟨k, isQuasicoherent_of_isKernel hX x.2 y.2 φ ι w hK⟩, hk⟩)
    (fun x y φ hφ π w hQ => by
      obtain ⟨k, hk⟩ := exists_linearization_of_isCokernel hX a hG hT x.1 y.1 φ hφ π w hQ
      exact ⟨⟨k, isQuasicoherent_of_isCokernel hX x.2 y.2 φ π w hQ⟩, hk⟩)
    (fun hZ => by
      obtain ⟨k⟩ := exists_linearization_of_isZero hX a hG hT hZ
      exact ⟨⟨k, isQuasicoherent_of_isZero hX (hj 0) hZ⟩⟩)
    (fun x e => by
      obtain ⟨k, hk⟩ := exists_linearization_of_iso hX a hG hT x.1 e
      exact ⟨⟨k, isQuasicoherent_of_iso hX x.2 e⟩, hk⟩)
    J (fun n => ⟨lin n, hj n⟩) diff
    ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) 0).app J)
    ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) (-1)).app J)
    r0 _ hr0 r1 _ hr1 ⟨b0, hqH 0⟩ ⟨b1, hqH (-1)⟩
    (linearizedCochain_projection_square hX a hG hT J lin diff 0 _ hb0)
    (linearizedCochain_inclusion_square hX a hG hT J lin diff (-1) _ hb1) hc0 hc1
  refine ⟨DerivedCategory.Q.obj V, DerivedCategory.Q.obj W, DerivedCategory.Q.map l,
    DerivedCategory.Q.map p, DerivedCategory.triangleOfSESδ hS,
    (linearizedCochainDescentIso (K := DerivedCategory.Q.obj V) hX a hG hT V (fun n => (linV n).1) dV
      (Iso.refl (DerivedCategory.Q.obj V))).hom,
    C, fun n => (linC n).1, dC, DerivedCategory.Q.map q, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun n => (linC n).2, ⟨0, hC⟩⟩
  · exact (DerivedCategory.isGE_Q_obj_iff W 0).mpr inferInstance
  · exact DerivedCategory.triangleOfSES_distinguished hS
  · exact derivedHomology_comp_zero 0 p _ hhp
  · intro n
    by_cases h0 : n = 0
    · subst h0
      obtain ⟨e, he⟩ := derivedHomology_retraction 0 l q r0 e0 he0
      exact ⟨r0, e, hr0, he⟩
    by_cases h1 : n = -1
    · subst h1
      obtain ⟨e, he⟩ := derivedHomology_retraction (-1) l q r1 e1 he1
      exact ⟨r1, e, hr1, he⟩
    obtain ⟨r, _, hr, _, _⟩ := hh n
    obtain ⟨hJn, hCn⟩ := hother n h1 h0
    obtain ⟨e, he⟩ := derivedHomology_retraction_zero n l q _ r hr hJn hCn
    exact ⟨r, e, hr, he⟩
  · intro n
    have := hmono n
    have := derivedHomology_mono n l
    exact dmDerivedPullback_homology_mono a.smul hX hG hexA.1 hexA.2 (DerivedCategory.Q.map l) n
  · exact linearizedCochainDescentIso_naturality hX a hG hT (fun n => (linV n).1) dV lin diff l hl
  · exact linearizedCochainDescentIso_naturality hX a hG hT (fun n => (linV n).1) dV
      (fun n => (linC n).1) dC q hq

end HodgeAtoms

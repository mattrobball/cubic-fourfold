module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cohomology_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_split
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_projection_affine
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.induced_map.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.adjoint_model.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cohomology_retraction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_coinduced
public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Embed the given two-term model into a linearized one, split on cohomology. -/
theorem stableMapFibreCoinduce
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let a := act.descendedAction
    let projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ (hM : IsDeligneMumford M.X)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (K E L : DerivedCategory (DifferentialStackModules M.X))
      (dE : EquivariantActionGroupoidDescent S T.X hM a E hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (dL : EquivariantActionGroupoidDescent S T.X hM a L hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (i : K ⟶ E) (u : K ⟶ L)
      (hm : ∀ j, Mono ((DerivedCategory.homologyFunctor _ j).map (biprod.lift i u)))
      (hp : PerfectAmplitudeComplex M.X hM K)
      (k : (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj K ⟶
        (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          a.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj K)
      (hk : IsIso k)
      (hi : (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i ≫ dE.descentIso.hom =
        k ≫ (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          a.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i)
      (hu : (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u ≫ dL.descentIso.hom =
        k ≫ (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          a.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u),
      ∀ (D : CochainComplex (DifferentialStackModules M.X) ℤ)
        (hD : ∀ j, (SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (D.X j))
        (_ : D.IsStrictlyGE (-1)) (_ : D.IsStrictlyLE 0) (e : DerivedCategory.Q.obj D ≅ K),
    let P := @dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
      (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    let F := @dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
      a.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    ∃ (J : CochainComplex (DifferentialStackModules M.X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S T.X hM a hG hTriple (J.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG).map
          (J.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hM hG).map (J.d n (n + 1)))
      (h : K ⟶ DerivedCategory.Q.obj J),
      let θ := linearizedCochainDescentIso (K := DerivedCategory.Q.obj J) hM a hG hTriple J lin diff
        (Iso.refl (DerivedCategory.Q.obj J))
      (∀ n, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) (J.X n)) ∧ J.IsStrictlyGE (-1) ∧ J.IsStrictlyLE 0 ∧
      (∀ n, (DerivedCategory.homologyFunctor _ n).map (P.map h ≫ θ.hom) =
        (DerivedCategory.homologyFunctor _ n).map (k ≫ F.map h)) ∧
      (∀ n : ℤ, let H := @DerivedCategory.homologyFunctor (DifferentialStackModules M.X) _ _ (smallEtaleHasDerivedCategory M.X) n
      ∃ (r : H.obj (DerivedCategory.Q.obj J) ⟶ H.obj K)
        (b : DmStackModuleLinearization S T.X hM a hG hTriple (H.obj (DerivedCategory.Q.obj J))),
        H.map h ≫ r = 𝟙 _ ∧
        @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X M.X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) a.smul hM hG
          (smallEtaleHasDerivedCategory M.X) (smallEtaleHasDerivedCategory _)
          (DerivedCategory.Q.obj J) θ.hom n b.lin.hom ∧
        (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG).map
          (r ≫ H.map h) ≫ b.lin.hom =
          b.lin.hom ≫ (dmModulePullback a.smul hM hG).map (r ≫ H.map h)) := by
  refine fun hM hG hTriple K E L dE dL i u hm hp k hk hi hu D hD hge hle e => ?_
  exact actionCoinducedComplex T hT hM act.descendedAction hG hTriple D hD e k
    (actionCohomologyComparison Y T hT n β act hM hG hTriple K E L dE dL i u hm hp k hk hi hu)

end HodgeAtoms

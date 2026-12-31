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
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Assemble the coinduced complex given the actions on the source cohomology. -/
theorem actionCoinducedComplex
    (T : Grp (Over (Spec (.of ℂ)))) (hs : IsSplitTorusOver T) [IsAffineHom T.X.hom] [Smooth T.X.hom]
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack (Spec (.of ℂ)))}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := T.X) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := T.X) toBase))
    (D : CochainComplex (DifferentialStackModules X) ℤ)
    (hD : ∀ i, (D.X i).IsQuasicoherent)
    [D.IsStrictlyGE (-1)] [D.IsStrictlyLE 0]
    {K : DerivedCategory (DifferentialStackModules X)}
    (e : DerivedCategory.Q.obj D ≅ K) :
    let p := groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩
    ∀ (k : (@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X p hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).obj K ⟶ (@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X a.smul hX hG
        (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).obj K),
    (∀ j : ℤ,
    let b := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
    let Q := dmModulePullback a.faceDrop hG hT
    let M := dmModulePullback a.mulWhisker hG hT
    let B := dmModulePullback b hG hT
    let m := (dmModulePullbackSquare hT hG hG hX a.mulWhisker p a.faceDrop p
      (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm
    let w := (dmModulePullbackSquare hT hG hG hX b p a.faceDrop a.smul
      (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm
    let z := dmModulePullbackSquare hT hG hG hX a.mulWhisker a.smul b a.smul a.mul_smul
    let P := dmModulePullback p hX hG
    let A := dmModulePullback a.smul hX hG
    let H := @DerivedCategory.homologyFunctor (DifferentialStackModules X) _ _ (smallEtaleHasDerivedCategory X) j
    let N := H.obj K
    ((SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) N ∧
    ∃ y : P.obj N ≅ A.obj N,
      @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨X, toBase⟩).X X
          p a.smul hX hG (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _) K k j y.hom ∧
      M.map y.inv ≫ m.inv.app N =
      z.hom.app N ≫ B.map y.inv ≫ w.inv.app N ≫ Q.map y.inv)) →
    let P := @dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X
      (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    let F := @dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X
      a.smul hX hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    ∃ (J : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization (Spec (.of ℂ)) T.X hX a hG hT (J.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).map
          (J.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (J.d n (n + 1)))
      (h : K ⟶ DerivedCategory.Q.obj J),
      let θ := linearizedCochainDescentIso (K := DerivedCategory.Q.obj J) hX a hG hT J lin diff
        (Iso.refl (DerivedCategory.Q.obj J))
      (∀ n, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (J.X n)) ∧ J.IsStrictlyGE (-1) ∧ J.IsStrictlyLE 0 ∧
      (∀ n, (DerivedCategory.homologyFunctor _ n).map (P.map h ≫ θ.hom) =
        (DerivedCategory.homologyFunctor _ n).map (k ≫ F.map h)) ∧
      (∀ n : ℤ, let H := @DerivedCategory.homologyFunctor (DifferentialStackModules X) _ _ (smallEtaleHasDerivedCategory X) n
      ∃ (r : H.obj (DerivedCategory.Q.obj J) ⟶ H.obj K)
        (b : DmStackModuleLinearization (Spec (.of ℂ)) T.X hX a hG hT (H.obj (DerivedCategory.Q.obj J))),
        H.map h ≫ r = 𝟙 _ ∧
        @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨X, toBase⟩).X X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.smul hX hG
          (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _)
          (DerivedCategory.Q.obj J) θ.hom n b.lin.hom ∧
        (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).map
          (r ≫ H.map h) ≫ b.lin.hom =
          b.lin.hom ≫ (dmModulePullback a.smul hX hG).map (r ≫ H.map h)) := by
  refine fun k hc => ?_
  have ht := @exists_affineCoinducedMap X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.smul hX hG D K e k
    (groupSchemeActionProjection_affineOverTest (G := T.X) (toBase := toBase)) hD (by infer_instance) (by infer_instance)
  refine ht.elim fun J hj' => ?_
  refine hj'.elim fun h hj => ?_
  have hv := actionCoinductionEvaluation T hX a hG hT D hD e k J h hj.2.2.2
  refine hv.elim fun lin hl => ?_
  refine hl.elim fun diff hd => ?_
  have hr := fun j : ℤ => actionCohomologyRetraction T hs hX a hG hT h j k
    (linearizedCochainDescentIso (K := DerivedCategory.Q.obj J) hX a hG hT
      J lin diff (Iso.refl (DerivedCategory.Q.obj J))).hom (hc j) (hd j)
  exact ⟨J, lin, diff, h, hj.1, hj.2.1, hj.2.2.1, fun j => (hr j).1, fun j => (hr j).2⟩


end HodgeAtoms

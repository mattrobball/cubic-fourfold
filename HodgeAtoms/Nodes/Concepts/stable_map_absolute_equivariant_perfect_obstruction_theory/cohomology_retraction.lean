module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_evaluation.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.ringed_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.adjoint_model
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_split
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.induced_map.api
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Combine the two induced actions with the degreewise coefficient retraction. -/
theorem actionCohomologyRetraction
    (T : Grp (Over (Spec (.of ℂ)))) (hs : IsSplitTorusOver T)
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack (Spec (.of ℂ)))}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := T.X) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := T.X) toBase))
    {K L : DerivedCategory (DifferentialStackModules X)} (h : K ⟶ L) (j : ℤ) :
    let p := groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩
    ∀ (k : (@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X p hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).obj K ⟶ (@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X a.smul hX hG
        (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).obj K)
      (v : (@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X p hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).obj L ⟶ (@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X a.smul hX hG
        (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).obj L),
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
      z.hom.app N ≫ B.map y.inv ≫ w.inv.app N ≫ Q.map y.inv) →
    (∃ x : DmStackModuleLinearization (Spec (.of ℂ)) T.X hX a hG hT (H.obj L),
      @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨X, toBase⟩).X X
          p a.smul hX hG (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _) L v j x.lin.hom ∧
      ∀ y : P.obj N ≅ A.obj N, @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨X, toBase⟩).X X
          p a.smul hX hG (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _) K k j y.hom →
        IsCoinductionEvaluation (P := P) (A := A) (M := M) (Q := Q) (B := B)
          m w z y x.lin (H.map h)) →
    (@DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct T.X ⟨X, toBase⟩).X) _ _ (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X) j).map ((@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X p hX hG (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).map h ≫ v) =
      (@DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct T.X ⟨X, toBase⟩).X) _ _ (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X) j).map (k ≫ (@dmStackDerivedPullback X (groupSchemeActionProduct T.X ⟨X, toBase⟩).X a.smul hX hG (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)).map h) ∧
    ∃ (r : H.obj L ⟶ H.obj K)
      (c : DmStackModuleLinearization (Spec (.of ℂ)) T.X hX a hG hT (H.obj L)),
      H.map h ≫ r = 𝟙 _ ∧
      @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨X, toBase⟩).X X
        p a.smul hX hG (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _) L v j c.lin.hom ∧
      P.map (r ≫ H.map h) ≫ c.lin.hom = c.lin.hom ≫ A.map (r ≫ H.map h) := by
  refine fun k v hc hd => ?_
  refine hc.2.elim fun y hy => ?_
  refine hd.elim fun x hx => ?_
  have ht := actionCohomologySplit T hs hX a hG hT _ hc.1 _
    ((@DerivedCategory.homologyFunctor (DifferentialStackModules X) _ _ (smallEtaleHasDerivedCategory X) j).map h) y x.lin hy.2 (hx.2 y hy.1)
  refine ⟨IsInducedCohomologyLinearization.map_eq hy.1 hx.1 h ht.1, ?_⟩
  refine ht.2.elim fun r hr => ?_
  exact ⟨r, x, hr.1, hx.1, hr.2⟩

end HodgeAtoms

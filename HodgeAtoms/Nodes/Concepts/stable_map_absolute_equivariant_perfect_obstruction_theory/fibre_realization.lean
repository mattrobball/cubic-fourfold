module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_qc_model
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_linearize_qc
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_descent.api

public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Realize the two cohomology actions of a perfect complex by a linearized complex.
The comparison need only intertwine maps that are jointly monic on cohomology. -/
theorem stableMapFibreRealization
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
      ∃ (desc : EquivariantActionGroupoidDescent S T.X hM a K hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (C : CochainComplex (DifferentialStackModules M.X) ℤ)
      (linearization : ∀ j : ℤ, DmStackModuleLinearization S T.X hM a hG hTriple (C.X j))
      (naturality : ∀ j : ℤ,
        (dmModulePullback projection hM hG).map (C.d j (j + 1)) ≫
            (linearization (j + 1)).lin.hom =
          (linearization j).lin.hom ≫ (dmModulePullback a.smul hM hG).map (C.d j (j + 1)))
      (marking : DerivedCategory.Q.obj C ≅ K),
      (∀ j, (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (C.X j)) ∧
      (∃ j : ℤ, C.IsStrictlyLE j) ∧
      CochainPresentationCompatSquare hM a hG hTriple desc C linearization naturality marking ∧
      ∀ j : ℤ, (DerivedCategory.homologyFunctor _ j).map desc.descentIso.hom =
        (DerivedCategory.homologyFunctor _ j).map k := by
  refine fun hM hG hTriple K E L dE dL i u hm hp k hk hi hu => ?_
  refine (stableMapFibreQcModel Y n β hM K hp).elim fun D hD => ?_
  refine hD.2.2.2.elim fun e => ?_
  have ht := stableMapFibreLinearizeQc Y T hT n β act hM hG hTriple K E L dE dL
    i u hm hp k hk hi hu D hD.1 hD.2.1 hD.2.2.1 e
  refine ht.elim fun C hl => ?_
  refine hl.elim fun lin hd => ?_
  refine hd.elim fun diff he => ?_
  refine he.elim fun mark h => ?_
  have hdesc := linearizedCochainDescent hM act.descendedAction hG hTriple C lin diff mark hp
  refine hdesc.elim fun desc hc => ?_
  refine ⟨desc, C, lin, diff, mark, h.1, h.2.1, hc.1, ?_⟩
  rw [hc.2]
  exact h.2.2

end HodgeAtoms

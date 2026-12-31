module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_subquotient
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_coinduce
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.marking.api

public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Strictify a given quasi-coherent two-extension with the prescribed actions on cohomology. -/
theorem stableMapFibreLinearizeQc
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
      ∃ (C : CochainComplex (DifferentialStackModules M.X) ℤ)
      (linearization : ∀ j : ℤ, DmStackModuleLinearization S T.X hM a hG hTriple (C.X j))
      (naturality : ∀ j : ℤ,
        (dmModulePullback projection hM hG).map (C.d j (j + 1)) ≫
            (linearization (j + 1)).lin.hom =
          (linearization j).lin.hom ≫ (dmModulePullback a.smul hM hG).map (C.d j (j + 1)))
      (marking : DerivedCategory.Q.obj C ≅ K),
      (∀ j, (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (C.X j)) ∧
      (∃ j : ℤ, C.IsStrictlyLE j) ∧
      ∀ j : ℤ, (DerivedCategory.homologyFunctor _ j).map
        (linearizedCochainDescentIso hM a hG hTriple C linearization naturality marking).hom =
          (DerivedCategory.homologyFunctor _ j).map k := by
  refine fun hM hG hTriple K E L dE dL i u hm hp k hk hi hu D hD hge hle e => ?_
  have ht := stableMapFibreCoinduce Y T hT n β act hM hG hTriple K E L dE dL
    i u hm hp k hk hi hu D hD hge hle e
  refine ht.elim fun J hj => ?_
  refine hj.elim fun lin hd => ?_
  refine hd.elim fun diff hh => ?_
  refine hh.elim fun h hr => ?_
  have hc := linearizedCochainCorrection hM act.descendedAction hG hTriple J lin diff
    hr.1 hr.2.1 hr.2.2.1 h hr.2.2.2.2
  refine hc.elim fun V hv => ?_
  refine hv.elim fun W hw => ?_
  refine hw.elim fun l hl => ?_
  refine hl.elim fun p h₁ => ?_
  refine h₁.elim fun δ h₂ => ?_
  refine h₂.elim fun v h₃ => ?_
  refine h₃.elim fun C h₄ => ?_
  refine h₄.elim fun lin' h₅ => ?_
  refine h₅.elim fun diff' h₆ => ?_
  refine h₆.elim fun q hq => ?_
  haveI : W.IsGE 0 := hq.1
  haveI : K.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    have hb := (DerivedCategory.isLE_Q_obj_iff D 0).mpr (by infer_instance)
    exact ((DerivedCategory.isLE_iff _ 0).mp hb n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e.symm)
  have hz := hq.2.2.2.2
  have hiso := stableMapFibreSubquotient h l p δ q hq.2.1 hq.2.2.1 hq.2.2.2.1
    _ _ k _ v _ hz.1 hr.2.2.2.1 hz.2.1 hz.2.2.1
  refine hiso.elim fun mark he => ?_
  refine ⟨C, lin', diff', mark, hz.2.2.2.1, hz.2.2.2.2, ?_⟩
  rw [linearizedCochainDescentIso_marking]
  exact he

end HodgeAtoms

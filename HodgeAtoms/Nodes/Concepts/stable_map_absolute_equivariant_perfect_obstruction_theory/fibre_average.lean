module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_average_coord
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_average_group_action
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_average_transport
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.groupSchemeActionTriple_isDeligneMumford


public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Average two maps into an equivariant span, preserving their common composite
relation and their maps on cohomology when those already intertwine the actions. -/
theorem stableMapFibreAverage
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
      (K E L B : DerivedCategory (DifferentialStackModules M.X))
      (dK : EquivariantActionGroupoidDescent S T.X hM a K hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (dE : EquivariantActionGroupoidDescent S T.X hM a E hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (dL : EquivariantActionGroupoidDescent S T.X hM a L hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (dB : EquivariantActionGroupoidDescent S T.X hM a B hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (i : K ⟶ E) (u : K ⟶ L)
      (φ : E ⟶ B) (r : L ⟶ B)
      (hφ : IsEquivariantDerivedHom hM a dE dB φ)
      (hr : IsEquivariantDerivedHom hM a dL dB r)
      (hs : i ≫ φ = u ≫ r)
      (hi : (∀ j : ℤ, (DerivedCategory.homologyFunctor _ j).map
        ((@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i ≫ dE.descentIso.hom) =
        (DerivedCategory.homologyFunctor _ j).map
          (dK.descentIso.hom ≫ (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          a.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i)))
      (hu : (∀ j : ℤ, (DerivedCategory.homologyFunctor _ j).map
        ((@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u ≫ dL.descentIso.hom) =
        (DerivedCategory.homologyFunctor _ j).map
          (dK.descentIso.hom ≫ (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          a.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u))),
      ∃ (i' : K ⟶ E) (u' : K ⟶ L), i' ≫ φ = u' ≫ r ∧
        (∀ j, (DerivedCategory.homologyFunctor _ j).map i' =
          (DerivedCategory.homologyFunctor _ j).map i) ∧
        (∀ j, (DerivedCategory.homologyFunctor _ j).map u' =
          (DerivedCategory.homologyFunctor _ j).map u) ∧
        IsEquivariantDerivedHom hM a dK dE i' ∧ IsEquivariantDerivedHom hM a dK dL u' := by
  intro S M a projection hM hG hTriple K E L B dK dE dL dB i u φ r_mor hφ hr hs hi hu
  obtain ⟨r, ⟨gIso⟩⟩ := exists_coordSplitTorusOver_iso T hT
  let T₀ := splitTorusOver S (ULift.{0} (Fin r))
  let Yslice : StackInGroupoidsOn.{1, 0, 0, 1} (Scheme.fppfTopology.over S) :=
    ⟨_, HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
  obtain ⟨a₁, h, hInv, hh, hmul, h_hInv, hInv_h, h_proj, h_smul, h_unit, h_faceDrop,
      h_mulWhisker, h_actWhisker⟩ :=
    exists_groupIsoActionTransport T₀ T gIso (trivialDmStackGroupAction T₀ Yslice) a
  let hProd₁ := groupSchemeActionProduct_isDeligneMumford T₀ M hM
  let hTriple₁ := groupSchemeActionTriple_isDeligneMumford T₀ M hM
  exact splitTorusFibreAverage_of_actionTransport T₀ T hM a₁ a hProd₁ hG hTriple₁ hTriple
    h hInv hh h_hInv hInv_h h_proj h_smul h_unit h_faceDrop h_mulWhisker h_actWhisker
    (splitTorusFibreAverage_coord r Yslice a₁ hM hProd₁ hTriple₁ hmul)
    K E L B dK dE dL dB i u φ r_mor hφ hr hs hi hu

end HodgeAtoms

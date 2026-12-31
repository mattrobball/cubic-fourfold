module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.basic
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padding_complex
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.double_square
import HodgeAtoms.Nodes.Concepts.equivariant_two_term_linearization.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
import HodgeAtoms.Nodes.Concepts.double_to_map_complex_is_iso
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import TauCeti.Algebra.Homology.HomologicalComplex.Double

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- Compatibility of a linearized two-term presentation with a descent structure is inherited along
a homotopy equivalence of two-term complexes whose two components are equivariant. -/
theorem presentationSquare_of_homotopyEquiv
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (act : DmStackGroupAction (G := G) X toBase)
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    [hpD : HasDerivedCategory.{u+1} (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    [htD : HasDerivedCategory.{u+1} (DifferentialStackModules (tripDom (G := G) toBase))]
    {K : DerivedCategory (DifferentialStackModules X)}
    (D : EquivariantActionGroupoidDescent S G hX act K hP hpD hT htD)
    (P : GlobalTwoTermPresentation X hX K)
    (lin : EquivariantTwoTermLinearization S G hX act K P hP)
    (hs : lin.PresentationSquare S G hX hpD D)
    (P' : GlobalTwoTermPresentation X hX K)
    (lin' : EquivariantTwoTermLinearization S G hX act K P' hP)
    (πn : P'.neg ⟶ P.neg) (πz : P'.zero ⟶ P.zero)
    (hπ : πn ≫ P.differential = P'.differential ≫ πz)
    (he : HomotopyEquiv
      ((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj (Arrow.mk P'.differential))
      ((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj (Arrow.mk P.differential)))
    (hehom : he.hom = (cochainDoubleFunctor (DifferentialStackModules X) (-1)).map
      (Arrow.homMk (f := Arrow.mk P'.differential) (g := Arrow.mk P.differential) πn πz hπ))
    (hiso : P'.iso.hom = DerivedCategory.Q.map he.hom ≫ P.iso.hom)
    (hn : lin'.linNeg.lin.hom ≫ (dmModulePullback act.smul hX hP).map πn =
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hP).map πn ≫ lin.linNeg.lin.hom)
    (hz : lin'.linZero.lin.hom ≫ (dmModulePullback act.smul hX hP).map πz =
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hP).map πz ≫ lin.linZero.lin.hom) :
    lin'.PresentationSquare S G hX hpD D := by
  have hl : (projectionModulePullback S G hX act hP).map πn ≫
        (EquivariantTwoTermLinearization.pullbackArrowIso S G hX lin).hom.left =
      (EquivariantTwoTermLinearization.pullbackArrowIso S G hX lin').hom.left ≫
        (actionModulePullback S G hX act hP).map πn :=
    (congrArg (fun t => (projectionModulePullback S G hX act hP).map πn ≫ t)
      (EquivariantTwoTermLinearization.pullbackArrowIso_hom_left hX lin)).trans
      (hn.symm.trans (congrArg (fun t => t ≫ (actionModulePullback S G hX act hP).map πn)
        (EquivariantTwoTermLinearization.pullbackArrowIso_hom_left hX lin').symm))
  have hr : (projectionModulePullback S G hX act hP).map πz ≫
        (EquivariantTwoTermLinearization.pullbackArrowIso S G hX lin).hom.right =
      (EquivariantTwoTermLinearization.pullbackArrowIso S G hX lin').hom.right ≫
        (actionModulePullback S G hX act hP).map πz :=
    (congrArg (fun t => (projectionModulePullback S G hX act hP).map πz ≫ t)
      (EquivariantTwoTermLinearization.pullbackArrowIso_hom_right hX lin)).trans
      (hz.symm.trans (congrArg (fun t => t ≫ (actionModulePullback S G hX act hP).map πz)
        (EquivariantTwoTermLinearization.pullbackArrowIso_hom_right hX lin').symm))
  rw [EquivariantTwoTermLinearization.PresentationSquare_iff] at hs ⊢
  dsimp only [id] at hs ⊢
  have hFP : (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hP)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hP)).choose
  have hFA : (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism act.smul hX hP)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism act.smul hX hP)).choose
  have hmono := isIso_Q_map_mapHomologicalComplex (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism act.smul hX hP)) he
  rw [hehom] at hmono hiso
  generalize Sheaf.ringedToposPullbackCochainComparison
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hP) = cP at hs ⊢
  generalize Sheaf.ringedToposPullbackCochainComparison
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism act.smul hX hP) = cA at hs ⊢
  let α : (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hP)).mapArrow.obj
        (Arrow.mk P.differential) ≅
      (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism act.smul hX hP)).mapArrow.obj
        (Arrow.mk P.differential) := by
    with_unfolding_all
      exact EquivariantTwoTermLinearization.pullbackArrowIso S G hX lin
  let α' : (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hP)).mapArrow.obj
        (Arrow.mk P'.differential) ≅
      (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism act.smul hX hP)).mapArrow.obj
        (Arrow.mk P'.differential) := by
    with_unfolding_all
      exact EquivariantTwoTermLinearization.pullbackArrowIso S G hX lin'
  have step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  have distinct : (-1 : ℤ) ≠ 0 := by decide
  have i1 := doubleToMapComplexIsIso
    (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hP))
    (Arrow.mk P.differential).hom step distinct
  have i2 := doubleToMapComplexIsIso
    (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism act.smul hX hP))
    (Arrow.mk P.differential).hom step distinct
  have i3 := doubleToMapComplexIsIso
    (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) hX hP))
    (Arrow.mk P'.differential).hom step distinct
  have i4 := doubleToMapComplexIsIso
    (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism act.smul hX hP))
    (Arrow.mk P'.differential).hom step distinct
  exact double_presentation_square_transfer DerivedCategory.Q DerivedCategory.Q _ _ _ _ cP cA
    step distinct
    (Arrow.homMk (f := Arrow.mk P'.differential) (g := Arrow.mk P.differential) πn πz hπ)
    α α' (by with_unfolding_all exact hl) (by with_unfolding_all exact hr)
    P.iso P'.iso hiso D.descentIso.hom inferInstance hs

/-- A linearized two-term presentation compatible with a descent structure stays so after adding a
linearized module `F`, with its identity map, to both terms. -/
theorem exists_padded_linearization
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (act : DmStackGroupAction (G := G) X toBase)
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    [hpD : HasDerivedCategory.{u+1} (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    [htD : HasDerivedCategory.{u+1} (DifferentialStackModules (tripDom (G := G) toBase))]
    {K : DerivedCategory (DifferentialStackModules X)}
    (D : EquivariantActionGroupoidDescent S G hX act K hP hpD hT htD)
    (P : GlobalTwoTermPresentation X hX K)
    (lin : EquivariantTwoTermLinearization S G hX act K P hP)
    (hs : lin.PresentationSquare S G hX hpD D)
    (F : DifferentialStackModules X)
    (hNeg : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (P.neg ⊞ F))
    (hZero : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (P.zero ⊞ F))
    (linF : DmStackModuleLinearization S G hX act hP hT F) :
    ∃ (P' : GlobalTwoTermPresentation X hX K)
      (lin' : EquivariantTwoTermLinearization S G hX act K P' hP),
      lin'.PresentationSquare S G hX hpD D ∧ P'.neg = (P.neg ⊞ F) ∧ P'.zero = (P.zero ⊞ F) := by
  let d' : P.neg ⊞ F ⟶ P.zero ⊞ F := biprod.map P.differential (𝟙 F)
  obtain ⟨he, hehom⟩ := exists_homotopyEquiv_double_biprod_id P.differential F
  let πIso : DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d')) ≅
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk P.differential)) :=
    { hom := DerivedCategory.Q.map he.hom
      inv := DerivedCategory.Q.map he.inv
      hom_inv_id := by
        rw [← CategoryTheory.Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy _ he.homotopyHomInvId,
          CategoryTheory.Functor.map_id]
      inv_hom_id := by
        rw [← CategoryTheory.Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy _ he.homotopyInvHomId,
          CategoryTheory.Functor.map_id] }
  let P' : GlobalTwoTermPresentation X hX K :=
    { neg := P.neg ⊞ F
      zero := P.zero ⊞ F
      differential := d'
      neg_locallyFree := hNeg
      zero_locallyFree := hZero
      iso := πIso ≪≫ P.iso }
  let lin' : EquivariantTwoTermLinearization S G hX act K P' hP :=
    { hTriple := hT
      linNeg := dmStackModuleLinearization_biprod S G hX act hP hT lin.linNeg linF
      linZero := dmStackModuleLinearization_biprod S G hX act hP hT lin.linZero linF
      lin_differential :=
        dmStackModuleLinearization_biprod_map S G hX act hP hT lin.linNeg linF lin.linZero linF
          P.differential (𝟙 F) lin.lin_differential
          (by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]) }
  exact ⟨P', lin', presentationSquare_of_homotopyEquiv hX act D P lin hs P' lin'
    biprod.fst biprod.fst (biprod.map_fst P.differential (𝟙 F)).symm he hehom rfl
    (dmStackModuleLinearization_biprod_fst S G hX act hP hT lin.linNeg linF)
    (dmStackModuleLinearization_biprod_fst S G hX act hP hT lin.linZero linF), rfl, rfl⟩

/-- A compatible linearization can be moved along an equality of presentations. -/
theorem exists_linearization_of_presentation_eq
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (act : DmStackGroupAction (G := G) X toBase)
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    [hpD : HasDerivedCategory.{u+1} (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    [htD : HasDerivedCategory.{u+1} (DifferentialStackModules (tripDom (G := G) toBase))]
    {K : DerivedCategory (DifferentialStackModules X)}
    (D : EquivariantActionGroupoidDescent S G hX act K hP hpD hT htD)
    {P P' : GlobalTwoTermPresentation X hX K} (h : P = P')
    (lin' : EquivariantTwoTermLinearization S G hX act K P' hP)
    (hs : lin'.PresentationSquare S G hX hpD D) :
    ∃ lin : EquivariantTwoTermLinearization S G hX act K P hP,
      lin.PresentationSquare S G hX hpD D := by
  subst h
  exact ⟨lin', hs⟩

end HodgeAtoms

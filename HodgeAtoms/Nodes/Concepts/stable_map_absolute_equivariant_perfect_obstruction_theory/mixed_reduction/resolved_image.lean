module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.image_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cotangent_pair
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.line_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tensor_exists
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cotangent_source
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_image
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.mark_transport.api
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

universe u
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option cleanup.letToHave false
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {U M : StackInGroupoids.{0}}
    {u₀ : StackInGroupoids.Hom U (schemeStack S)}
    {m₀ : StackInGroupoids.Hom M (schemeStack S)}
variable {π : StackInGroupoids.Hom U M}
variable {actU : DmStackGroupAction (G := G) U u₀}
variable {actM : DmStackGroupAction (G := G) M m₀}
variable (m : EquivariantDmStackMorphism U M u₀ m₀ π actU actM)

variable (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
variable (hGU : IsDeligneMumford (groupSchemeActionProduct G ⟨U, u₀⟩).X)
variable (hGM : IsDeligneMumford (groupSchemeActionProduct G ⟨M, m₀⟩).X)
variable (sq : DmActionCartesianSquares (C := ⟨U, u₀⟩) (M := ⟨M, m₀⟩) m)
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory
set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "prU" => (groupSchemeActionProjectionPseudofunctor G ⟨U, u₀⟩ : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨U, u₀⟩).X U)
local notation "prM" => (groupSchemeActionProjectionPseudofunctor G ⟨M, m₀⟩ : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨M, m₀⟩).X M)





local notation "PB[" k "]" =>
  ringedToposTotalLeftPullback (structureSheafCommRing U.toSchPseudofunctor)
    (structureSheafCommRing (groupSchemeActionProduct G ⟨U, u₀⟩).X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (X := U) (X' := (groupSchemeActionProduct G ⟨U, u₀⟩).X) k hU hGU)
variable
    (hZ : IsDeligneMumford (tripDom (G := G) u₀))
    (hW : IsDeligneMumford (tripDom (G := G) m₀))
    {B C : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U]) (d : A ⟶ P₀.cotangentObject hU hC)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶
      P₀.cotangentObject hU hC)
    (φ : (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line) ⟶ P.cotangentObject hM hB)
    (hφ : UniversalCotangentMorphismBaseChange π hU hM p q p₀ e₀ hB hC P P₀ system hc A d c φ)
    (dL : EquivariantActionGroupoidDescent S G hM actM (P.cotangentObject hM hB)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))

    (dA : EquivariantActionGroupoidDescent S G hU actU A
      hGU (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _))
    (dR : EquivariantActionGroupoidDescent S G hU actU (P₀.cotangentObject hU hC)
      hGU (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _))
    (hd : IsEquivariantDerivedHom hU actU dA dR d)
/-- The resolution identifies the source action with the direct image of the
tensor action on the differential and the shifted dualizing line. -/
def IsResolvedCotangentImage
    {V : Der[M]}
    (e : V ≅ (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line))
    (dV : EquivariantActionGroupoidDescent S G hM actM V
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _)) : Prop :=
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
      (system.descent π hU hM hc).data.line
    ∃ dE : EquivariantActionGroupoidDescent S G hM actM
      ((unboundedTotalDirectImage E[π,hM,hU]).obj (A ⊗ H)) hGM
      (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom hM actM dE dV e.inv ∧
      ∃ (hp : hasAffineNodalSchemeCharts m.onProduct)
        (η : (PB[prU]).obj H ≅ (PB[actU.smul]).obj H)
        (w : (PB[prU]).obj (A ⊗ H) ≅ (PB[actU.smul]).obj (A ⊗ H)),
        η.hom ≫ shiftedLinePullback E[actU.smul,hU,hGU] _ _
          (system.lineBaseChange sq.action hU hM hGU hGM hc hp).hom =
        shiftedLinePullback E[prU,hU,hGU] _ _
          (system.lineBaseChange sq.projection hU hM hGU hGM hc hp).hom ∧
        μ (PB[prU]) A H ≫ w.hom =
          (dA.descentIso.hom ⊗ₘ η.hom) ≫ μ (PB[actU.smul]) A H ∧
        dE.descentIso.hom ≫ nodalCartesianDerivedComparison sq.action hU hM hGU hGM (A ⊗ H) =
          nodalCartesianDerivedComparison sq.projection hU hM hGU hGM (A ⊗ H) ≫
            (unboundedTotalDirectImage E[m.onProduct,hGM,hGU]).map w.hom

include hφ hd in
/-- Resolve the universal cotangent map with the action defined by the two Cartesian mates. -/
theorem markedResolvedCotangentImage
    {V : Der[M]}
    (e : V ≅ (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line))
    (f : V ⟶ P.cotangentObject hM hB) (hef : e.hom ≫ φ = f) :
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
      (system.descent π hU hM hc).data.line
    let L := dmStackDerivedPullback m.onProduct hGM hGU
    let K := P.cotangentObject hM hB
    let face (g : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨M, m₀⟩).X M)
        (k : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨U, u₀⟩).X U)
        (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct G ⟨U, u₀⟩).X.toSchPseudofunctor) (G := M.toSchPseudofunctor))
          (k.vcomp π) (m.onProduct.vcomp g)) :=
      ((dmDerivedPullbackCompIso g m.onProduct hM hGM hGU).symm ≪≫
        (dmEtaleDerivedTwoMorphism hM hGU v).symm ≪≫
        dmDerivedPullbackCompIso π k hM hU hGU).hom.app K ≫ (dmStackDerivedPullback k hU hGU).map c
    L.map dL.descentIso.hom ≫ face actM.smul actU.smul (cartesianSquareCell sq.action) =
      face prM prU (cartesianSquareCell sq.projection) ≫ dR.descentIso.hom →
    IsDmSmallQcoh hM ((unboundedTotalDirectImage E[π,hM,hU]).obj (A ⊗ H)) →
    ∃ dV : EquivariantActionGroupoidDescent S G hM actM V
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom hM actM dV dL f ∧
      IsResolvedCotangentImage m hU hM hGU hGM sq hZ hW system hc A dA e dV := by
  intro H L K face hcomp hq
  obtain ⟨dE, he, hw⟩ := markedCotangentImageDescent m hU hM hGU hGM sq hZ hW
    p q p₀ e₀ hB hC P P₀ system hc A d c φ hφ dL dA dR hd hcomp hq
  obtain ⟨dV, hf, hi⟩ := transportedDescent_markedArrow (M := ⟨M, m₀⟩) hM hGM hW
    dL e φ f hef dE he
  exact ⟨dV, hf, dE, hi, hw⟩

end HodgeAtoms

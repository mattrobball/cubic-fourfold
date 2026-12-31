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
include hφ hd in
theorem markedCotangentImageDescent :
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
    ∃ dE : EquivariantActionGroupoidDescent S G hM actM
      ((unboundedTotalDirectImage E[π,hM,hU]).obj (A ⊗ H)) hGM
      (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom hM actM dE dL φ ∧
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
            (unboundedTotalDirectImage E[m.onProduct,hGM,hGU]).map w.hom := by
  intro H L K face hcomp hq
  have bc := @universalCotangentBaseMate U M π hU hM B C p q p₀ e₀ hB hC P P₀ tr system hc A d c φ hφ
  have hp := (bc prM prU m.onProduct sq.projection hGM hGU).1
  refine (nodalShiftedLineDescent_exists (C := ⟨U, u₀⟩) (M := ⟨M, m₀⟩) m hU hM hGU hGM
    hZ hW sq dA.faceDropAction dL.faceDropAction system hc hp).elim fun dH hy => ?_
  obtain ⟨D, hμ⟩ := exists_tensorDescent hU hGU hZ dA dH
  have hd' := (isEquivariantDerivedHom_iff hU actU dA dR d).mp hd
  have b₀ := (bc prM prU m.onProduct sq.projection hGM hGU).2
  have b₁ := (bc actM.smul actU.smul m.onProduct sq.action hGM hGU).2
  obtain ⟨dE, he⟩ := exists_directImageDescent (C := ⟨U, u₀⟩) (M := ⟨M, m₀⟩)
    m hU hM hGU hGM sq (A ⊗ H) hZ hW D dL.faceDropAction
    (fun r V => by
      have hb := (bc _ _ r V hW hZ).2
      exact IsIso.mono_of_iso _) hq
  have hz : dE.descentIso.hom ≫
      nodalCartesianDerivedComparison sq.action hU hM hGU hGM (A ⊗ H) =
      nodalCartesianDerivedComparison sq.projection hU hM hGU hGM (A ⊗ H) ≫
        (unboundedTotalDirectImage E[m.onProduct,hGM,hGU]).map D.descentIso.hom := by
    rw [he]
    exact (dmActionDirectImageMarker (C := ⟨U, u₀⟩) (M := ⟨M, m₀⟩)
      m hU hM hGU hGM sq (A ⊗ H) D.descentIso).property
  refine ⟨dE, ?_, hp, dH.descentIso, D.descentIso, hy, hμ, hz⟩
  rw [isEquivariantDerivedHom_iff]
  have applyPair := universalCotangentPairFaces π hU hM p q p₀ e₀ hB hC P P₀ system hc A d c φ hφ
    prM actM.smul prU actU.smul m.onProduct sq.projection sq.action hGM hGU hp
  have h₀ := applyPair dA.descentIso dR.descentIso dL.descentIso
  have h₁ := h₀ hd'.symm
  have h₂ := h₁ D.descentIso.hom dH.descentIso.hom dE.descentIso.hom
  refine h₂ ?_ ?_ ?_ ?_
  · exact hμ
  · exact hy
  · exact hcomp
  · exact hz

end HodgeAtoms

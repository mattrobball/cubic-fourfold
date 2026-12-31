module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.image_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.image_arrow
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tensor_exists

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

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

local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX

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
/-- The direct image of an equivariant coefficient tensored with the shifted
dualizing line of an equivariant nodal curve carries descent data that make the
universal cotangent map equivariant. -/
theorem equivariantCotangentSource_tensor :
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
      face
        (groupSchemeActionProjectionPseudofunctor G ⟨M, m₀⟩ :
          StackInGroupoids.Hom (groupSchemeActionProduct G ⟨M, m₀⟩).X M)
        (groupSchemeActionProjectionPseudofunctor G ⟨U, u₀⟩ :
          StackInGroupoids.Hom (groupSchemeActionProduct G ⟨U, u₀⟩).X U) (cartesianSquareCell sq.projection) ≫ dR.descentIso.hom →
    IsDmSmallQcoh hM ((unboundedTotalDirectImage E[π,hM,hU]).obj (A ⊗ H)) →
    ∃ dE : EquivariantActionGroupoidDescent S G hM actM
      ((unboundedTotalDirectImage E[π,hM,hU]).obj (A ⊗ H)) hGM
      (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom hM actM dE dL φ := by
  exact equivariantCotangentSource m hU hM hGU hGM sq hZ hW p q p₀ e₀ hB hC P P₀ system hc
    A d c φ hφ dL dA dR hd fun B b =>
      (exists_tensorDescent hU hGU hZ dA b).elim fun E hE => ⟨E.descentIso, hE, E, rfl⟩

end HodgeAtoms

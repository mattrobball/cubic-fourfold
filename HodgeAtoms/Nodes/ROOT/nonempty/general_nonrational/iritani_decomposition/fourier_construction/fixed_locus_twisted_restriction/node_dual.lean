module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
/-- The dual of a cotangent section paired with pullback of the ambient tangent is its transpose for the canonical biduality map. -/
theorem bigJFixed_ambientDual {X F : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor) {K : D[X]} {J : D[F]}
    (l : J ⟶ (dmStackDerivedPullback i hX hF).obj K) :
    letI := derivedSheafMonoidalClosedData Ret[F]
    TauCeti.doubleDualMap J ≫ complexDualMap (dualPullback hX hF i K ≫ complexDualMap l) =
      l ≫ pullbackToDual hF hX i K := by
  let : MonoidalClosed D[F] := derivedSheafMonoidalClosedData Ret[F]
  let : MonoidalClosed D[X] := derivedSheafMonoidalClosedData Ret[X]
  let : (dmStackDerivedPullback i hX hF).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism i hX hF)
  have hn : l ≫ TauCeti.doubleDualMap _ =
      TauCeti.doubleDualMap J ≫ complexDualMap (complexDualMap l) :=
    TauCeti.doubleDualMap_naturality l
  rw [complexDualMap_comp, ← Category.assoc, ← hn, Category.assoc]
  congr 1
  rw [dualPullback_eq, pullbackToDual_eq, pullbackToDualMap_eq_map_doubleDualMap]
  exact (CategoryTheory.Functor.map_doubleDualMap_comp_ihomComparison_app
    (dmStackDerivedPullback i hX hF) K).symm

/-- After evaluation at a node, the pulled back tangent projection is dual to the pulled back cotangent section. -/
theorem bigJFixed_nodeDual {X F Q : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hQ : IsDeligneMumford Q) (u : Q.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor) {K : D[X]} {J : D[F]}
    (l : J ⟶ (dmStackDerivedPullback i hX hF).obj K) :
    let L := dmStackDerivedPullback u hF hQ
    let c := dmDerivedPullbackCompIso i u hX hF hQ
    pullbackToDual hQ hF u J ≫ complexDualMap
      (c.hom.app (complexDual K) ≫ L.map (dualPullback hX hF i K ≫ complexDualMap l)) =
      (L.map l ≫ c.inv.app K) ≫ pullbackToDual hQ hX (u.vcomp i) K := by
  intro L c
  let : MonoidalClosed D[F] := derivedSheafMonoidalClosedData Ret[F]
  let : MonoidalClosed D[Q] := derivedSheafMonoidalClosedData Ret[Q]
  let : (dmStackDerivedPullback u hF hQ).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism u hF hQ)
  have h₁ : pullbackToDual hQ hF u J =
      L.map (TauCeti.doubleDualMap J) ≫ dualPullback hF hQ u (complexDual J) := by
    rw [dualPullback_eq, pullbackToDual_eq]
    exact pullbackToDualMap_eq_map_doubleDualMap L J
  let z := dualPullback hX hF i K ≫ complexDualMap l
  have h₂ : pullbackToDual hQ hF u J ≫ complexDualMap (L.map z) =
      L.map l ≫ L.map (pullbackToDual hF hX i K) ≫
        dualPullback hF hQ u ((dmStackDerivedPullback i hX hF).obj (complexDual K)) := by
    have hn := dualPullback_naturality hF hQ u z
    rw [h₁, Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp,
      show TauCeti.doubleDualMap J ≫ complexDualMap z = l ≫ pullbackToDual hF hX i K from
        bigJFixed_ambientDual hX hF i l, Functor.map_comp, Category.assoc]
  have h₃ := pullbackToDual_comp hF hQ hX u i (Iso.refl (show Q.toSchPseudofunctor ⟶ X.toSchPseudofunctor from u.vcomp i)) K
  dsimp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] at h₃
  rw [dmEtaleDerivedTwoMorphism_refl_app hX hQ (u.vcomp i) K,
    dmEtaleDerivedTwoMorphism_refl_app hX hQ (u.vcomp i) (complexDual K),
    Category.comp_id (c.inv.app K), Category.comp_id (c.inv.app (complexDual K))] at h₃
  rw [complexDualMap_comp, ← Category.assoc, h₂, Category.assoc (L.map l), h₃]
  simp only [Category.assoc, c, ← complexDualMap_comp, Iso.hom_inv_id_app,
    complexDualMap_id, Category.comp_id]

/-- A section of the cotangent comparison along a target inclusion gives a section on every node by functoriality of derived pullback. -/
theorem bigJFixed_nodeSplit {X F Q : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hQ : IsDeligneMumford Q) (u : Q.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor) {K : D[X]} {J : D[F]}
    (l : J ⟶ (dmStackDerivedPullback i hX hF).obj K)
    {A : D[X]} {B : D[F]} (φX : K ≅ A) (φF : J ≅ B)
    (p : (dmStackDerivedPullback i hX hF).obj A ⟶ B)
    (hl : l ≫ (dmStackDerivedPullback i hX hF).map φX.hom ≫ p = φF.hom) :
    let L := dmStackDerivedPullback u hF hQ
    let c := dmDerivedPullbackCompIso i u hX hF hQ
    (L.map l ≫ c.inv.app K) ≫ (dmStackDerivedPullback (u.vcomp i) hX hQ).map φX.hom ≫
      c.hom.app A ≫ L.map p = L.map φF.hom := by
  intro L c
  rw [Category.assoc, c.hom.naturality_assoc φX.hom, Iso.inv_hom_id_app_assoc]
  rw [← hl, Functor.map_comp, Functor.map_comp]
  rfl

end HodgeAtoms.Stack

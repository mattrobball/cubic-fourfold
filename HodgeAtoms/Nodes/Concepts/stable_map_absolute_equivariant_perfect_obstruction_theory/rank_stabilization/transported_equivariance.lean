module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padding_chase

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- An isomorphism intertwines the conjugate it defines with the original isomorphism. -/
theorem conj_iso_intertwines {C D : Type*} [Category* C] [Category* D] (F A : C ⥤ D) {L K : C}
    (j : L ≅ K) (δ : F.obj K ≅ A.obj K) :
    F.map j.hom ≫ δ.hom = (F.mapIso j ≪≫ δ ≪≫ A.mapIso j.symm).hom ≫ A.map j.hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← A.map_comp, j.inv_hom_id, A.map_id, Category.comp_id]

/-- Descent for a group action transported along an isomorphism `j : L ≅ K` makes `j` equivariant,
and the composite of `j` with every equivariant map out of `K` is equivariant. -/
theorem exists_equivariant_transportedDescent
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (act : DmStackGroupAction (G := G) X toBase)
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    [hpD : HasDerivedCategory.{u+1} (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    [htD : HasDerivedCategory.{u+1} (DifferentialStackModules (tripDom (G := G) toBase))]
    {K L : DerivedCategory (DifferentialStackModules X)}
    (D : EquivariantActionGroupoidDescent S G hX act K hP hpD hT htD) (j : L ≅ K) :
    ∃ D' : EquivariantActionGroupoidDescent S G hX act L hP hpD hT htD,
      D'.descentIso =
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hP
          (smallEtaleHasDerivedCategory X) hpD).mapIso j ≪≫
        D.descentIso ≪≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          act.smul hX hP (smallEtaleHasDerivedCategory X) hpD).mapIso j.symm ∧
      IsEquivariantDerivedHom hX act D' D j.hom ∧
      ∀ {M : DerivedCategory (DifferentialStackModules X)}
        (DM : EquivariantActionGroupoidDescent S G hX act M hP hpD hT htD) (φ : K ⟶ M),
        IsEquivariantDerivedHom hX act D DM φ → IsEquivariantDerivedHom hX act D' DM (j.hom ≫ φ) := by
  obtain ⟨D', hD'⟩ := exists_transportedDescent hX act D j
  refine ⟨D', hD', ?_, fun DM φ h => ?_⟩
  · rw [isEquivariantDerivedHom_iff, hD']
    exact conj_iso_intertwines _ _ j D.descentIso
  · rw [isEquivariantDerivedHom_iff] at h ⊢
    rw [hD']
    exact intertwine_conj_iso _ _ j φ D.descentIso DM.descentIso.hom h

end HodgeAtoms

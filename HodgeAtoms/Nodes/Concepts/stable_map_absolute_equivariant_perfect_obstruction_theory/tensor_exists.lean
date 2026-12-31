module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tensor_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.descent_faces
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_qcoh_tensor

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Comparisons on two objects give one on their tensor product. -/
private theorem exists_tensorIso {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (P T : C ⥤ D) [P.Monoidal] [T.Monoidal]
    {A B : C} (x : P.obj A ≅ T.obj A) (y : P.obj B ≅ T.obj B) :
    ∃ z : P.obj (A ⊗ B) ≅ T.obj (A ⊗ B),
      μ P A B ≫ z.hom = (x.hom ⊗ₘ y.hom) ≫ μ T A B :=
  ⟨(Functor.Monoidal.μIso P A B).symm ≪≫ (x ⊗ᵢ y) ≪≫ Functor.Monoidal.μIso T A B,
    (Functor.Monoidal.μIso P A B).hom_inv_id_assoc _⟩

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "K[" Y "," X "," f "," hX "," hY "]" =>
  ringedToposTotalLeftPullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
    (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y))
    (inducedEtaleRingedToposMorphism (X := X) (X' := Y) f hX hY)

/-- Two descents for the same action give a descent on the derived tensor
product, whose descent isomorphism is the tensor product of the given ones
under the monoidal comparison of the two pullbacks. -/
theorem exists_tensorDescent
    {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackInGroupoids.{u}}
    {toBase : StackInGroupoids.Hom X (schemeStack S)}
    {act : DmStackGroupAction (G := G) X toBase}
    (hX : IsDeligneMumford X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hZ : IsDeligneMumford (tripDom (G := G) toBase))
    {A B : DerivedCategory.{u + 1} (Mod[X])}
    (a : EquivariantActionGroupoidDescent S G hX act A hGX
      (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _))
    (b : EquivariantActionGroupoidDescent S G hX act B hGX
      (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _)) :
    ∃ E : EquivariantActionGroupoidDescent S G hX act (A ⊗ B) hGX
        (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _),
      μ (K[(groupSchemeActionProduct G ⟨X, toBase⟩).X,X,groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩,hX,hGX]) A B ≫ E.descentIso.hom =
        (a.descentIso.hom ⊗ₘ b.descentIso.hom) ≫ μ (K[(groupSchemeActionProduct G ⟨X, toBase⟩).X,X,act.smul,hX,hGX]) A B := by
  have hq : IsDmSmallQcoh hX (A ⊗ B) :=
    (isDmSmallQcoh_iff hX _).2 (dmAtlasSchemeProjectionQcohTensor hX A B
      ((isDmSmallQcoh_iff hX A).1 a.quasicoherent) ((isDmSmallQcoh_iff hX B).1 b.quasicoherent))
  obtain ⟨z, hz⟩ := exists_tensorIso (K[(groupSchemeActionProduct G ⟨X, toBase⟩).X,X,groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩,hX,hGX])
    (K[(groupSchemeActionProduct G ⟨X, toBase⟩).X,X,act.smul,hX,hGX]) a.descentIso b.descentIso
  refine ⟨{ quasicoherent := hq, descentIso := z, faceDropAction := a.faceDropAction,
            descentCocycle := ?_, descentUnit := ?_ }, hz⟩
  · dsimp only
    rw [actionGroupoidCocycleIso_eq]
    exact dmDerivedCocycleIso_tensor hX hGX hZ _ _ _ A B a.descentIso b.descentIso z hz
      a.cocycle_faces b.cocycle_faces
  · dsimp only
    rw [actionGroupoidUnitIso_eq]
    exact dmDerivedUnitIso_tensor hX hGX _ _ A B a.descentIso b.descentIso z hz
      a.unit_face b.unit_face

end HodgeAtoms

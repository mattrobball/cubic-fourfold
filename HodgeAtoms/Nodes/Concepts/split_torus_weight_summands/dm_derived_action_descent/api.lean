module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api

/-!
# The two sides of the equations of a derived action descent, written out
-/

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
variable (S G) {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}

/-- One side of the cocycle equation of an action descent, as a composite for two maps and three
faces. The derived categories are not instances here. -/
@[blueprint "action_groupoid_cocycle_iso_formula"]
theorem actionGroupoidCocycleIso_eq (hX : IsDeligneMumford X)
    (i₀ : HasDerivedCategory.{u + 1} (DifferentialStackModules X))
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (E : @DerivedCategory (DifferentialStackModules X) _ _ i₀)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (i₁ : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X))
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    (i₂ : HasDerivedCategory.{u + 1} (DifferentialStackModules (tripDom (G := G) toBase)))
    (faceDropAction :
      Pseudofunctor.StrongTrans.vcomp action.faceDrop action.smul =
        Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker)
          (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)) :
    @actionGroupoidCocycleIso S G _ X toBase hX i₀ action E hProd i₁ hTriple i₂ faceDropAction =
      dmDerivedCocycleIso hX hProd hTriple i₀ i₁ i₂
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) faceDropAction
        action.mul_smul.symm E :=
  (rfl)

/-- Rebracketing a composite which passes through a middle object and back. -/
private theorem iso_trans_section {𝒜 : Type*} [Category* 𝒜] {A B C D E' F : 𝒜} (a : A ≅ B)
    (b : B ≅ C) (c : C ≅ D) (b' : C ≅ E') (b'' : E' ≅ C) (h : b' = b''.symm) (d : E' ≅ F) :
    a ≪≫ b ≪≫ c ≪≫ c.symm ≪≫ b' ≪≫ d = (a ≪≫ b ≪≫ c) ≪≫ (d.symm ≪≫ b'' ≪≫ c).symm := by
  subst h
  apply Iso.ext
  simp

/-- One side of the unit equation goes down to the object along the projection and up again along
the action. The derived categories are not instances here. -/
@[blueprint "action_groupoid_unit_iso_formula"]
theorem actionGroupoidUnitIso_eq (hX : IsDeligneMumford X)
    (i₀ : HasDerivedCategory.{u + 1} (DifferentialStackModules X))
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (E : @DerivedCategory (DifferentialStackModules X) _ _ i₀)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (i₁ : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)) :
    @actionGroupoidUnitIso S G _ X toBase hX i₀ action E hProd i₁ =
      dmDerivedUnitIso hX hProd i₀ i₁ action.unitMap_snd action.one_smul E :=
  iso_trans_section _ _ _ _ _
    (dmStackDerivedPullbackEqualityAppIso_symm action.one_smul hX hX E) _

end HodgeAtoms

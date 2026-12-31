module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)

/-- Change of marking conjugates the comparison by the two pulled-back markings. -/
theorem linearizedCochainDescentIso_marking
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {K : DerivedCategory (DifferentialStackModules X)}
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d n (n + 1)))
    (e : DerivedCategory.Q.obj C ≅ K) :
    let θ := linearizedCochainDescentIso (K := DerivedCategory.Q.obj C) hX a hG hT C lin diff (Iso.refl (DerivedCategory.Q.obj C))
    (linearizedCochainDescentIso hX a hG hT C lin diff e).hom =
      (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map e.inv ≫
        θ.hom ≫
          (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X a.smul hX hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map e.hom := by
  dsimp only
  simp only [linearizedCochainDescentIso, id_eq, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.refl_inv, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.assoc, dmStackDerivedPullback]
  iterate 4 apply congrArg (_ ≫ ·)
  exact (Category.id_comp _).symm

end HodgeAtoms

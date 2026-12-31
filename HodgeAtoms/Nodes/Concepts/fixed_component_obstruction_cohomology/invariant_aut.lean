module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.projector_absorb
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.invariant_composite

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (r : ℕ)
  (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
  (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
  {K M : DerivedCategory.{u + 1}
    (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
  (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
    (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
    (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
    (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S)
      (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase)))

/-- Composing two equivariant arrows with trivial linearization on the final
object gives a map invariant under the descent automorphism attached to the
descent data. -/
theorem invariant_composite_aut
    {L : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (φ : K ⟶ L) (δ : L ⟶ M)
    (o : (trivialActionDescentPullback r Y hY).obj L ≅
      (dmStackDerivedPullback
        (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).obj L)
    (v : (trivialActionDescentPullback r Y hY).obj M ≅
      (dmStackDerivedPullback
        (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).obj M)
    (hφ : (trivialActionDescentPullback r Y hY).map φ ≫ o.hom =
      desc.descentIso.hom ≫
        (dmStackDerivedPullback
          (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY
          (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
            ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
             (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).map φ)
    (hδ : o.hom ≫
        (dmStackDerivedPullback
          (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY
          (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
            ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
             (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).map δ =
      (trivialActionDescentPullback r Y hY).map δ ≫ v.hom)
    (hv : v ≪≫ dmStackDerivedPullbackEqualityAppIso
        (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul
        (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩)
        (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) Y)
        hY
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) M =
      Iso.refl _) :
    (trivialActionDescentAut r Y hY K desc).hom ≫
        (trivialActionDescentPullback r Y hY).map (φ ≫ δ) =
      (trivialActionDescentPullback r Y hY).map (φ ≫ δ) := by
  rw [trivialActionDescentAut_def]
  exact invariant_composite_of_trivial_linearization hY
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
    (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul
    (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩)
    (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) Y)
    φ δ desc.descentIso o v hφ hδ hv

end HodgeAtoms

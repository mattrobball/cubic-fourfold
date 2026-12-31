module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism_comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.exists_action_of_fully_faithful

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.IntrinsicConeDescent

universe u

set_option quotPrecheck false

local notation "fibre(" W ", " T ")" => (W).toSchPseudofunctor.obj ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
@[blueprint "closed_substack_etale_descent_cone_action_restrict"]
theorem closedSubstack_etale_descent_cone_action_restrict {S : Scheme.{u}}
    {X Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (G : ClosedSubstack Z) (A : PointedContractingA1Action X Z π p)
    (hZero : ∀ (T : Scheme.{u}) (x : fibre(X, T)),
      G.objects.prop ⟨op T⟩ ((A.zeroSection.app ⟨op T⟩).toFunctor.obj x))
    (hAct : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(Z, T)),
      G.objects.prop ⟨op T⟩ z → G.objects.prop ⟨op T⟩ ((A.m T s).obj z)) :
    let inclusion : G.toStack.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
      let P : Z.toSchPseudofunctor.ObjectProperty := G.objects
      letI : P.IsClosedUnderMapObj := G.isClosedUnderMapObj
      P.ι
    ∃ (A_G : PointedContractingA1Action X G.toStack (inclusion ≫ π) p)
      (E : EquivariantMorphism A_G A) (hE : E.φ = inclusion),
      E.overX = eqToIso (congrArg
        (fun (φ : G.toStack.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) ↦ φ ≫ π) hE) ∧
      (∀ (T : Scheme.{u}) (x : fibre(X, T)),
        (A_G.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x =
          (π.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun φ ↦ (φ.app ⟨op T⟩).toFunctor.obj
                ((A_G.zeroSection.app ⟨op T⟩).toFunctor.obj x)) hE.symm) ≫
              (E.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app x) ≫
            (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x) ∧
      (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (z : fibre(G.toStack, T)),
        scalarOverAt (inclusion ≫ π) p A_G.action A_G.action_over T s z =
          (π.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun φ ↦ (φ.app ⟨op T⟩).toFunctor.obj
                ((A_G.m T s).obj z)) hE.symm) ≫
              (E.actMod T s).hom.app z) ≫
            scalarOverAt π p A.action A.action_over T s ((E.φ.app ⟨op T⟩).toFunctor.obj z) ≫
            (E.overX.hom.as.app ⟨op T⟩).toNatTrans.app z) := by
  letI : G.objects.IsClosedUnderMapObj := G.isClosedUnderMapObj
  intro inclusion
  exact exists_action_of_fullyFaithful p π inclusion
    (fun T => (G.objects.prop ⟨op T⟩).fullyFaithfulι) A
    (fun T x => ⟨⟨_, hZero T x⟩, ⟨Iso.refl _⟩⟩)
    (fun T s w => ⟨⟨_, hAct T s _ w.property⟩, ⟨Iso.refl _⟩⟩)

end HodgeAtoms.IntrinsicConeDescent

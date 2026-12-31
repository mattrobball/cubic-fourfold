module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.strict_fiber_hom_bijection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.terminal_stack.api
public import StacksFrontier.AlgebraicGeometry.Spaces.Representability

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Stacks.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

public noncomputable section

/-- The object of the fibre of a stack `S` over `V.left.obj` attached to an object of the
strict fibre of `toBigFppfProj` over `V`, obtained by transporting the fibre along the
strict-fibre base equality. -/
noncomputable def sectionsObj
    (B : BigFppfSite.{u})
    (hS0 : B.Contains (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (S : StackInGroupoids.{u})
    (V : BigFppfOver B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0)
    (A : (StacksBridge.toBigFppfProj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
        (stackOverTerminal S)).Fiber V) :
    S.toSchPseudofunctor.obj ⟨op V.left.obj⟩ :=
  let h : (StacksBridge.toBigFppfProj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
        (stackOverTerminal S)).obj A.val = V := A.property
  (congrArg (fun W : BigFppfOver B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0 => W.left.obj)
    ((StacksBridge.toBigFppfProj_obj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
        (stackOverTerminal S) A.val).symm.trans h)) ▸ A.val.fiber

/-- On a strict-fibre object presented over its base, `sectionsObj` is its fibre object. -/
theorem sectionsObj_mk
    (B : BigFppfSite.{u})
    (hS0 : B.Contains (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (S : StackInGroupoids.{u})
    (V : BigFppfOver B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0)
    (x : S.toSchPseudofunctor.obj ⟨op V.left.obj⟩)
    (hx : (stackOverTerminal S).str x = V.hom.hom) :
    sectionsObj B hS0 S V
      (Functor.Fiber.mk
        (a := (⟨⟨V, x⟩, hx⟩ : StacksBridge.ToBigFppfObj B
          (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0 (stackOverTerminal S)))
        (StacksBridge.toBigFppfProj_obj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
          (stackOverTerminal S) _)) = x := by
  rfl

/-- An isomorphism of the section objects of two strict-fibre objects gives an isomorphism in
the strict fibre. -/
theorem nonempty_fiber_iso_of_sections_iso
    (B : BigFppfSite.{u})
    (hS0 : B.Contains (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (S : StackInGroupoids.{u})
    (V : BigFppfOver B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0)
    (A C : (StacksBridge.toBigFppfProj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
        (stackOverTerminal S)).Fiber V)
    (e : sectionsObj B hS0 S V A ≅ sectionsObj B hS0 S V C) :
    Nonempty (A ≅ C) := by
  classical
  obtain ⟨⟨⟨Va, xa⟩, hxa⟩, hA⟩ := A
  obtain ⟨⟨⟨Vc, xc⟩, hxc⟩, hC⟩ := C
  have hVa : Va = V :=
    (StacksBridge.toBigFppfProj_obj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
      (stackOverTerminal S) _).symm.trans hA
  have hVc : Vc = V :=
    (StacksBridge.toBigFppfProj_obj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
      (stackOverTerminal S) _).symm.trans hC
  subst Va
  subst Vc
  change Nonempty
    ((Functor.Fiber.mk
        (StacksBridge.toBigFppfProj_obj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
          (stackOverTerminal S)
          (⟨⟨V, xa⟩, hxa⟩ : StacksBridge.ToBigFppfObj B
            (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0 (stackOverTerminal S))) :
        (StacksBridge.toBigFppfProj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
          (stackOverTerminal S)).Fiber V) ≅
      Functor.Fiber.mk
        (StacksBridge.toBigFppfProj_obj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
          (stackOverTerminal S)
          (⟨⟨V, xc⟩, hxc⟩ : StacksBridge.ToBigFppfObj B
            (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0 (stackOverTerminal S))))
  let φ : _ ⟶ _ :=
    (StacksBridge.strictFiberHomEquiv B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
      (stackOverTerminal S) V xa xc hxa hxc).symm e.hom
  haveI : IsGroupoid ((StacksBridge.toBigFppfProj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
        (stackOverTerminal S)).Fiber V) :=
    (StacksBridge.toBigFppfProj_isFiberedInGroupoids B
      (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0 (stackOverTerminal S)).fiber_isGroupoid V
  exact ⟨@asIso _ _ _ _ φ (IsGroupoid.all_isIso φ)⟩

/-- An isomorphism in the strict fibre gives an isomorphism of the section objects. -/
theorem nonempty_sections_iso_of_fiber_iso
    (B : BigFppfSite.{u})
    (hS0 : B.Contains (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (S : StackInGroupoids.{u})
    (V : BigFppfOver B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0)
    (A C : (StacksBridge.toBigFppfProj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
        (stackOverTerminal S)).Fiber V)
    (e : A ≅ C) :
    Nonempty (sectionsObj B hS0 S V A ≅ sectionsObj B hS0 S V C) := by
  classical
  obtain ⟨⟨⟨Va, xa⟩, hxa⟩, hA⟩ := A
  obtain ⟨⟨⟨Vc, xc⟩, hxc⟩, hC⟩ := C
  have hVa : Va = V :=
    (StacksBridge.toBigFppfProj_obj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
      (stackOverTerminal S) _).symm.trans hA
  have hVc : Vc = V :=
    (StacksBridge.toBigFppfProj_obj B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
      (stackOverTerminal S) _).symm.trans hC
  subst Va
  subst Vc
  let φ : xa ⟶ xc :=
    (StacksBridge.strictFiberHomEquiv B (Spec (CommRingCat.of (ULift.{u} ℤ))) hS0
      (stackOverTerminal S) V xa xc hxa hxc) e.hom
  haveI : IsGroupoid (S.toSchPseudofunctor.obj ⟨op V.left.obj⟩) :=
    S.isGroupoid V.left.obj
  exact ⟨@asIso _ _ _ _ φ (IsGroupoid.all_isIso φ)⟩

end

end HodgeAtoms.Stack

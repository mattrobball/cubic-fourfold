module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.change.dm_stack_toSpec_flat

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The map to the equivariant point inherits the pure dimension of the
structural map, and is flat since the base is a field. -/
theorem equivariantChowToPoint_flat_pure
    (V : AffineEquivariantDMStack k r) (n : ℕ)
    (hd : IsPureRelativeDimensionDMStacks V.toStackOver.toBase n) :
    let P := equivariantChowPoint (k := k) r
    let m := coherentActionUnderlyingMap Tgrp V.stack V.action P.stack P.action
      (equivariantChowToPoint V)
    IsFlatMorphismDMStacks m.left ∧ IsPureRelativeDimensionDMStacks m.left n := by
  intro P m
  let S := Spec (CommRingCat.of k)
  let pt : Over S := Over.mk (𝟙 S)
  let N : StackOver S := ⟨schemeStack S, HodgeAtoms.schemeStackMap (𝟙 S)⟩
  have hN : N.toBase = 𝟙 (schemeStack S) := schemeStackMap_id_eq
  have hP : P.stack.val = Pseudofunctor.ofPresheaf.{u+1} (yoneda.obj pt) :=
    (Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).1
  obtain ⟨e, he⟩ := ofSlice_ofPresheaf_equiv_schemeStack pt
    P.stack.property.1 P.stack.property.2 hP
  obtain ⟨g, hg, ⟨counit⟩, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  have hDM : IsSeparatedDMFiniteType N := isSeparatedDMFiniteType_of_isFiberwiseEquiv g hg P.isDM
  let b : StackOver.Hom V.toStackOver N :=
    @CategoryStruct.comp (Over (schemeStack S)) _ V.toStackOver.toOver P.toStackOver.toOver
      N.toOver m g
  have hb : b.left = V.toStackOver.toBase := by
    have hw := Over.w b
    have hi : N.toOver.hom = 𝟙 (schemeStack S) := hN
    erw [hi, Category.comp_id] at hw
    exact hw
  have hfb : IsFlatMorphismDMStacks b.left := by
    erw [hb]
    exact dmStack_toSpec_flat _ V.isDM.1
  have hdb : IsPureRelativeDimensionDMStacks b.left n := by
    erw [hb]
    exact hd
  let f : V.toStackOver.X.toSchPseudofunctor ⟶ P.toStackOver.X.toSchPseudofunctor := m.left
  let t : P.toStackOver.X.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor := g.left
  let s : N.X.toSchPseudofunctor ⟶ P.toStackOver.X.toSchPseudofunctor := e.left
  have hab : f ≫ t = b.left := rfl
  have iso : 𝟙 _ ≫ f ≅ (show V.toStackOver.X.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor
      from b.left) ≫ s :=
    Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm ≪≫
      Bicategory.whiskerLeftIso f counit.symm ≪≫ (Bicategory.associator f t s).symm ≪≫
      eqToIso (congrArg (fun p => p ≫ s) hab)
  have app : ∀ U, IsIso (iso.hom.as.app U) := by
    intro U
    rw [← Pseudofunctor.StrongTrans.isoApp_hom]
    infer_instance
  exact (flat_pure_of_equiv (M₁ := V.toStackOver) (N₁ := P.toStackOver) m b
    (Pseudofunctor.StrongTrans.id _) (StackInGroupoids.Hom.isFiberwiseEquiv_id _) e he
    iso.hom.as app V.isDM hDM).2.2 n hfb hdb

end HodgeAtoms.Stack

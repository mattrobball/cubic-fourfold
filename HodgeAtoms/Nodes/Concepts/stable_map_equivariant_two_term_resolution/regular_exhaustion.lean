module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Coalgebra.Comodule.Regular
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

public noncomputable section

open CategoryTheory TauCeti

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The regular right comodule of a coalgebra over a field in universe zero is the directed union of a diagram of finite-dimensional comodules indexed by a small category in universe one. -/
theorem regularComoduleExhaustion    (K H : Type) [Field K] [AddCommGroup H] [Module K H] [Coalgebra K H] :
    ∃ (I : Type 1) (_ : SmallCategory I) (_ : IsFiltered I)
      (D : I ⥤ ComoduleCat.{0,0,0} K H)
      (ι : D ⟶ (Functor.const I).obj (ComoduleCat.regular K H)),
      (∀ i, Module.Finite K (D.obj i)) ∧
      (∀ i, Function.Injective (ι.app i)) ∧
      ∀ x : H, ∃ (i : I) (y : D.obj i), ι.app i y = x := by
  let J := {N : Subcomodule K H H // Module.Finite K N.toSubmodule}
  let I := ULift.{1} J
  have : Nonempty I := by
    obtain ⟨N,hN,-⟩ := Subcomodule.exists_finite_subcomodule_mem (R := K) (C := H) (0 : H)
    exact ⟨⟨⟨N,hN⟩⟩⟩
  have : IsDirectedOrder I := by
    constructor
    intro i j
    have h : Module.Finite K (i.down.val ⊔ j.down.val).toSubmodule := by
      rw [Subcomodule.sup_toSubmodule, Module.Finite.iff_fg]
      exact (Module.Finite.iff_fg.mp i.down.property).sup
        (Module.Finite.iff_fg.mp j.down.property)
    exact ⟨⟨⟨_,h⟩⟩, show i.down.val ≤ i.down.val ⊔ j.down.val from le_sup_left,
      show j.down.val ≤ i.down.val ⊔ j.down.val from le_sup_right⟩
  let V : I → Subcomodule K H H := fun i => i.down.val
  let D : I ⥤ ComoduleCat.{0,0,0} K H := {
    obj := fun i => ComoduleCat.of K H (V i)
    map := fun {i j} f => ComoduleCat.ofHom K H
      (Subcomodule.inclusion (show V i ≤ V j from (show i ≤ j from leOfHom f)))
    map_id := by
      intro i
      apply ComoduleCat.hom_ext K H
      intro x
      change Subcomodule.inclusion (le_refl (V i)) x = x
      rw [Subcomodule.inclusion_apply]
      rfl
    map_comp := by
      intro i j k f g
      apply ComoduleCat.hom_ext K H
      intro x
      have a : V i ≤ V j := (show i ≤ j from leOfHom f)
      have b : V j ≤ V k := (show j ≤ k from leOfHom g)
      change Subcomodule.inclusion (a.trans b) x =
        Subcomodule.inclusion b (Subcomodule.inclusion a x)
      simp only [Subcomodule.inclusion_apply]
      rfl }
  let ι : D ⟶ (Functor.const I).obj (ComoduleCat.regular K H) :=
    { app := fun i => ComoduleCat.ofHom K H (V i).subtype
      naturality := by
        intro i j f
        apply ComoduleCat.hom_ext K H
        intro x
        have a : V i ≤ V j := (show i ≤ j from leOfHom f)
        change (V j).subtype (Subcomodule.inclusion a x) = (V i).subtype x
        rw [Subcomodule.inclusion_apply, Subcomodule.subtype_apply, Subcomodule.subtype_apply]
        rfl }
  refine ⟨I,inferInstance,inferInstance,D,ι,fun i => i.down.property,?_,?_⟩
  · intro i x y h
    change (V i).subtype x = (V i).subtype y at h
    rw [Subcomodule.subtype_apply, Subcomodule.subtype_apply] at h
    exact Subtype.ext h
  · intro x
    obtain ⟨N,hN,hx⟩ := Subcomodule.exists_finite_subcomodule_mem (R := K) (C := H) x
    refine ⟨⟨⟨N,hN⟩⟩,⟨x,hx⟩,?_⟩
    exact Subcomodule.subtype_apply N ⟨x,hx⟩

end HodgeAtoms

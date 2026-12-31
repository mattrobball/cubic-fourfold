module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

@[expose] public section

universe v u v' u' w

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms

/-- The affine/scalar product pseudofunctor on `C`: at `c` it has objects
`Discrete (O.obj (op c)) × P.obj ⟨op c⟩`. -/
@[blueprint "def.scalar_induced_total_stack_affine_line_action.data_leaf1.child1"]
noncomputable def scalarProdPseudofunctor
    {C : Type u} [Category.{v} C]
    (O : Cᵒᵖ ⥤ CommRingCat.{w}) (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max v' w, max u' w} :=
  LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (Discrete (O.obj b) × P.obj ⟨b⟩))
    (fun u =>
      ((Discrete.functor (fun s => Discrete.mk (O.map u s))).prod
        (P.map u.toLoc).toFunctor).toCatHom)
    (fun b =>
      Cat.Hom.isoMk (NatIso.prod
        (F := Discrete.functor (fun s => Discrete.mk (O.map (𝟙 b) s)))
        (F' := 𝟭 (Discrete (O.obj b)))
        (G := (P.map (𝟙 b).toLoc).toFunctor)
        (G' := 𝟭 (P.obj ⟨b⟩))
        (NatIso.ofComponents
          (fun s => Discrete.eqToIso (O.map_id_apply b s.as))
          (by
            intro s t h
            obtain ⟨s⟩ := s
            obtain ⟨t⟩ := t
            obtain rfl : s = t := Discrete.eq_of_hom h
            simp))
        (Cat.Hom.toNatIso (P.mapId ⟨b⟩))))
    (fun u₁ u₂ =>
      Cat.Hom.isoMk (NatIso.prod
        (F := Discrete.functor (fun s => Discrete.mk (O.map (u₁ ≫ u₂) s)))
        (F' := (Discrete.functor (fun s => Discrete.mk (O.map u₁ s))) ⋙
          (Discrete.functor (fun s => Discrete.mk (O.map u₂ s))))
        (G := (P.map (u₁ ≫ u₂).toLoc).toFunctor)
        (G' := (P.map u₁.toLoc).toFunctor ⋙ (P.map u₂.toLoc).toFunctor)
        (NatIso.ofComponents
          (fun s => Discrete.eqToIso (O.map_comp_apply u₁ u₂ s.as))
          (by
            intro s t h
            obtain ⟨s⟩ := s
            obtain ⟨t⟩ := t
            obtain rfl : s = t := Discrete.eq_of_hom h
            simp))
        (Cat.Hom.toNatIso (P.mapComp u₁.toLoc u₂.toLoc))))
    (by
      intro b₀ b₁ b₂ b₃ u₁ u₂ u₃
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply CategoryTheory.Prod.hom_ext
      · apply Subsingleton.elim
      · rw [Cat.eqToHom_app, CategoryTheory.eqToHom_snd]
        simpa [NatIso.prod, NatTrans.prod, Cat.eqToHom_app,
          CategoryTheory.eqToHom_snd, Strict.associator_eqToIso,
          PrelaxFunctor.map₂_eqToHom] using congrArg
          (fun t => t.toNatTrans.app x.2)
          (P.map₂_associator u₁.toLoc u₂.toLoc u₃.toLoc).symm)
    (by
      intro b₀ b₁ u₁
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply CategoryTheory.Prod.hom_ext
      · apply Subsingleton.elim
      · rw [Cat.eqToHom_app, CategoryTheory.eqToHom_snd]
        convert congrArg (fun t => t.toNatTrans.app x.2)
          (P.map₂_left_unitor u₁.toLoc).symm using 1
        <;> first
          | rfl
          | simp [PrelaxFunctor.map₂_eqToHom, Strict.leftUnitor_eqToIso])
    (by
      intro b₀ b₁ u₁
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      apply CategoryTheory.Prod.hom_ext
      · apply Subsingleton.elim
      · rw [Cat.eqToHom_app, CategoryTheory.eqToHom_snd]
        convert congrArg (fun t => t.toNatTrans.app x.2)
          (P.map₂_right_unitor u₁.toLoc).symm using 1
        <;> first
          | rfl
          | simp [PrelaxFunctor.map₂_eqToHom, Strict.rightUnitor_eqToIso])

end HodgeAtoms

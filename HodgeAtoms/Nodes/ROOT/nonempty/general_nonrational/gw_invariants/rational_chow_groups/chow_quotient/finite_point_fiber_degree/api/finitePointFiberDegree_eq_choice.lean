module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The finite point-fibre degree is the rank of the chosen finite scheme representation, and
is zero when there is no such representation. -/
theorem finitePointFiberDegree_eq_choice {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X) :
    finitePointFiberDegree p t =
      if h : ∃ (R : SpaceRep p t) (T : Scheme.{u})
          (e : yoneda.obj T ≅ R.space),
          IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) then
        (yoneda.preimage
          (h.choose_spec.choose_spec.choose.hom ≫ h.choose.toBase)).finrank
          (IsLocalRing.closedPoint F)
      else 0 := by
  classical
  unfold finitePointFiberDegree
  rfl

/-- Any finite scheme representation of a field fibre computes the finite point-fibre degree. -/
theorem finitePointFiberDegree_eq_of_finiteSpaceRep {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (R : SpaceRep p t) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
    (hfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) :
    finitePointFiberDegree p t =
      (yoneda.preimage (e.hom ≫ R.toBase)).finrank (IsLocalRing.closedPoint F) := by
  classical
  let g := yoneda.preimage (e.hom ≫ R.toBase)
  let hrep : ∃ (R' : SpaceRep p t) (T' : Scheme.{u})
      (e' : yoneda.obj T' ≅ R'.space),
      IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) := ⟨R, T, e, hfin⟩
  rw [finitePointFiberDegree_eq_choice, dif_pos hrep]
  let R₀ := hrep.choose
  let T₀ := hrep.choose_spec.choose
  let e₀ := hrep.choose_spec.choose_spec.choose
  let g₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
  let hfin₀ : IsFinite g₀ := hrep.choose_spec.choose_spec.choose_spec
  letI : IsFinite (Over.mk g₀).hom := hfin₀
  letI : IsFinite (Over.mk g).hom := by simpa [g] using hfin
  obtain ⟨ε, hε⟩ := space_representation_iso_over_base R₀ R
  have he₀ : e₀.hom ≫ R₀.toBase = yoneda.map g₀ := by
    dsimp [g₀]
    simp
  have he : e.hom ≫ R.toBase = yoneda.map g := by
    dsimp [g]
    simp
  let eY : yoneda.obj T₀ ≅ yoneda.obj T := e₀ ≪≫ ε ≪≫ e.symm
  let eT : T₀ ≅ T := yoneda.preimageIso eY
  have heY : eY.hom ≫ yoneda.map g = yoneda.map g₀ := by
    calc
      eY.hom ≫ yoneda.map g = e₀.hom ≫ ε.hom ≫ e.symm.hom ≫ yoneda.map g := rfl
      _ = e₀.hom ≫ ε.hom ≫ R.toBase := by rw [← he]; simp
      _ = e₀.hom ≫ R₀.toBase := by simp [Category.assoc, hε]
      _ = yoneda.map g₀ := he₀
  have heT : eT.hom ≫ g = g₀ := by
    apply yoneda.map_injective
    simpa [eT, heY] using (show yoneda.map (eT.hom ≫ g) = yoneda.map g₀ by simp)
  have hOver : Nonempty (Over.mk g₀ ≅ Over.mk g) :=
    ⟨Over.isoMk eT heT⟩
  have hfinrank := TauCeti.finrank_eq_of_nonempty_iso_over hOver
  simpa [g, g₀] using congrFun hfinrank (IsLocalRing.closedPoint F)

end HodgeAtoms.Stack

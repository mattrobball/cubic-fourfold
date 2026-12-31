module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.dual_frames_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_over_bridge

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] sliceMonoidalCategory sliceSymmetricCategory sliceMonoidalClosed

variable (R : Sheaf J CommRingCat.{u})

/-- A pairing restricted to a slice, composed with two sections, is determined by the value of
the pairing on the two sections over the object of the slice. -/
theorem tensorHom_comp_overPairing_eq
    (E E' : SheafOfModules.{u} (ringCatSheaf R))
    (P : E' ⊗ E ⟶ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) (X : C)
    (a : 𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)) ⟶ E'.over X)
    (b : 𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)) ⟶ E.over X)
    (g : 𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)) ⟶
      𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)))
    (h : ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) E' E) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map P).app (op X)
        (a.val.app (op (Over.mk (𝟙 X))) (1 : (R.over X).obj.obj (op (Over.mk (𝟙 X)))) ⊗ₜ
          b.val.app (op (Over.mk (𝟙 X))) (1 : (R.over X).obj.obj (op (Over.mk (𝟙 X))))) =
      g.val.app (op (Over.mk (𝟙 X))) (1 : (R.over X).obj.obj (op (Over.mk (𝟙 X))))) :
    (a ⊗ₘ b) ≫ overPairing (R := R) P X =
      (ρ_ (𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)))).hom ≫ g := by
  rw [← Iso.inv_comp_eq]
  apply unitMap_eq_of_isTerminal (R := R.over X) (Over.mkIdTerminal (X := X))
  exact (overPairing_apply R E' E P X (Over.mk (𝟙 X)) a b).trans h

/-- If two sheaves of modules have frames over a cover, and over each member of the cover the
pairing of the `k`-th and the `l`-th section of the two frames is `1` if `k = l` and `0`
otherwise, then the map to the internal hom given by the pairing is an isomorphism. -/
theorem isIso_dualMap_of_local_basis
    {ι : Type u} (X : ι → C) (hX : J.CoversTop X)
    {I : ι → Type u} [∀ i, Finite (I i)]
    (E E' : SheafOfModules.{u} (ringCatSheaf R))
    (P : E' ⊗ E ⟶ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    (e : ∀ i, SheafOfModules.free (R := ringCatSheaf (R.over (X i))) (I i) ≅ E.over (X i))
    (e' : ∀ i, SheafOfModules.free (R := ringCatSheaf (R.over (X i))) (I i) ≅ E'.over (X i))
    (hdiag : ∀ (i : ι) (k : I i),
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) E' E) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map P).app (op (X i))
        ((SheafOfModules.ιFree (R := ringCatSheaf (R.over (X i))) k ≫ (e' i).hom).val.app
            (op (Over.mk (𝟙 (X i)))) (1 : (R.over (X i)).obj.obj (op (Over.mk (𝟙 (X i))))) ⊗ₜ
          (SheafOfModules.ιFree (R := ringCatSheaf (R.over (X i))) k ≫ (e i).hom).val.app
            (op (Over.mk (𝟙 (X i)))) (1 : (R.over (X i)).obj.obj (op (Over.mk (𝟙 (X i)))))) =
      (1 : R.obj.obj (op (X i))))
    (hoff : ∀ (i : ι) (k l : I i), k ≠ l →
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) E' E) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map P).app (op (X i))
        ((SheafOfModules.ιFree (R := ringCatSheaf (R.over (X i))) k ≫ (e' i).hom).val.app
            (op (Over.mk (𝟙 (X i)))) (1 : (R.over (X i)).obj.obj (op (Over.mk (𝟙 (X i))))) ⊗ₜ
          (SheafOfModules.ιFree (R := ringCatSheaf (R.over (X i))) l ≫ (e i).hom).val.app
            (op (Over.mk (𝟙 (X i)))) (1 : (R.over (X i)).obj.obj (op (Over.mk (𝟙 (X i)))))) =
      (0 : R.obj.obj (op (X i)))) :
    IsIso (curry ((β_ E E').hom ≫ P)) := by
  refine isIso_dualMap_of_local_free_frames R X hX E E' P e e' ?_ ?_
  · intro i k
    refine (tensorHom_comp_overPairing_eq R E E' P (X i) _ _ (𝟙 _) ((hdiag i k).trans ?_)).trans
      (Category.comp_id _)
    rfl
  · intro i k l hkl
    refine (tensorHom_comp_overPairing_eq R E E' P (X i) _ _ 0 ((hoff i k l hkl).trans ?_)).trans
      comp_zero
    rfl

end HodgeAtoms.Stack

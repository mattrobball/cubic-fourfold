module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.direct_image_adjoint_evaluation

/-!
# Evaluating the counit of pullback and direct image on a cartesian chart
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- Sections of the counit of the pullback-direct-image adjunction, read on a cartesian chart. -/
theorem exists_counit_evaluation {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    (hcart : ∀ T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      Function.Bijective (fun a : T ⟶ W => (sectionPairPresheaf f V hX hY).map a.op s))
    (N : SheafOfModules.{u + 1} (O(Y))) :
    ∃ ev : ((moduleDirectImage Φ(f, hX, hY)).obj N).val.obj (op V) ≃+ N.val.obj (op W),
      ∀ y, ev y = ((modulePullbackDirectImageAdjunction _ _ Φ(f, hX, hY)).counit.app
        N).val.app (op W) (etaleSectionPullbackPub f hX hY
          ((moduleDirectImage Φ(f, hX, hY)).obj N) V W s y) := by
  obtain ⟨ev, hev⟩ := exists_directImage_evaluation f hX hY V W s hcart N
  refine ⟨ev, fun y => ?_⟩
  have h := hev ((moduleDirectImage Φ(f, hX, hY)).obj N)
    (((modulePullbackDirectImageAdjunction _ _ Φ(f, hX, hY)).homEquiv _ _).symm (𝟙 _)) y
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

end HodgeAtoms.Stack

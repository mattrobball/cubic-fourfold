module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.component_norm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tame_field

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

/-- A grouping of distinct branches containing every point over its image
computes the whole fibre norm by finite dominant maps of their closures. -/
theorem regularSpecialization_sharedProduct {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (p : X ⟶ Y) [IsFinite p] {I J : Type} [Fintype J] [DecidableEq I]
    (x : J → X) (y : I → Y) (q : J → I) (hx : Function.Injective x)
    (he : ∀ j, p (x j) = y (q j))
    (hs : ∀ i z, p z = y i → ∃ j, q j = i ∧ x j = z)
    (t : ∀ j, (cycleComponent X (x j)).functionFieldˣ) :
    ∃ (π : ∀ j, cycleComponent X (x j) ⟶ cycleComponent Y (y (q j)))
      (_ : ∀ j, IsFinite (π j)) (_ : ∀ j, IsDominant (π j)),
      (∀ j, π j ≫ cycleComponentι Y (y (q j)) = cycleComponentι X (x j) ≫ p) ∧
      let N := fun j =>
        letI := (π j).functionFieldMap.hom.toAlgebra
        Units.map (Algebra.norm (cycleComponent Y (y (q j))).functionField :
          (cycleComponent X (x j)).functionField →* (cycleComponent Y (y (q j))).functionField) (t j)
      ∀ i, let F := {z : X // p z = y i}
        letI := fun z : F => ((Y.residueFieldCongr z.property).inv ≫ p.residueFieldMap z.val).hom.toAlgebra
        ∀ [Fintype F] (s : ∀ z : F, (X.residueField z.val)ˣ),
        (∀ j (h : q j = i), s ⟨x j, (he j).trans (congrArg y h)⟩ =
          Units.map (cycleComponentFunctionFieldEquiv (x j)).symm.toMonoidHom (t j)) →
        (∏ j : {j // q j = i}, (show (cycleComponent Y (y i)).functionFieldˣ from j.property ▸ N j.val)) =
          Units.map (cycleComponentFunctionFieldEquiv (y i)).toMonoidHom
            (∏ z : F, Units.map (Algebra.norm (Y.residueField (y i)) :
              X.residueField z.val →* Y.residueField (y i)) (s z)) := by
  have maps (j : J) : ∃ π : cycleComponent X (x j) ⟶ cycleComponent Y (y (q j)),
      IsDominant π ∧ π ≫ cycleComponentι Y (y (q j)) = cycleComponentι X (x j) ≫ p := by
    rw [← he j]
    exact regularSpecialization_componentMap p (x j)
  choose π hd hπ using maps
  refine ⟨π, fun j => ?_, hd, hπ, ?_⟩
  · have : IsFinite (π j ≫ cycleComponentι Y (y (q j))) := by rw [hπ]; infer_instance
    exact IsFinite.of_comp _ (cycleComponentι Y (y (q j)))
  intro N i F inst s ht
  let e : {j // q j = i} → F := fun j => ⟨x j.val, (he j.val).trans (congrArg y j.property)⟩
  have bij : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext (hx (congrArg Subtype.val h)), fun z => ?_⟩
    obtain ⟨j, hj, hz⟩ := hs i z.val z.property
    exact ⟨⟨j, hj⟩, Subtype.ext hz⟩
  rw [map_prod]
  refine Fintype.prod_bijective e bij _ _ ?_
  rintro ⟨j, hj⟩
  subst i
  have h := ht j rfl
  dsimp only [e]
  rw [h]
  exact (regularSpecialization_componentNorm p (x j) _ (he j) (π j) (hπ j) (t j)).symm

end HodgeAtoms.Stack

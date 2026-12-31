module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points

/-!
# Closed points of a stable open subscheme with the restricted torus action
-/

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A closed point of a stable open subscheme is a closed point of the ambient scheme with the same
translates. -/
private theorem exists_ambient_closedPoint {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType v] [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) (x : closedPoints U.toScheme) :
    let := openAction v U stable
    let := action v
    let := action (U.ι ≫ v)
    ∃ x' : closedPoints V, x'.val = U.ι x.val ∧
      ∀ u : Kˣ, U.ι (u • x).val = (u • x').val := by
  intro _ _ _
  refine ⟨closedPointEquiv v ((closedPointEquiv (U.ι ≫ v)).symm x ≫ Over.homMk U.ι rfl), ?_,
    fun u => openAction_closedPoints v U stable u x⟩
  have h1 := closedPointEquiv_val (U.ι ≫ v) ((closedPointEquiv (U.ι ≫ v)).symm x)
  rw [Equiv.apply_symm_apply] at h1
  rw [closedPointEquiv_val, h1]
  rfl

/-- The preimage of a stable open in a stable open subscheme is stable for the restricted action. -/
theorem openAction_stable_preimage {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType v] [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) (W : V.Opens)
    (stableW : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W → (u • x).val ∈ W) :
    let := openAction v U stable
    let := action (U.ι ≫ v)
    ∀ (u : Kˣ) (x : closedPoints U.toScheme), x.val ∈ U.ι ⁻¹ᵁ W → (u • x).val ∈ U.ι ⁻¹ᵁ W := by
  intro _ _ u x hx
  obtain ⟨x', h1, h2⟩ := exists_ambient_closedPoint v U stable x
  change U.ι (u • x).val ∈ W
  rw [h2 u]
  refine stableW u x' ?_
  rw [h1]
  exact hx

/-- A closed point of a stable open subscheme has trivial stabilizer for the restricted action if it
has trivial stabilizer in the ambient scheme. -/
theorem openAction_stabilizer_eq_bot {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType v] [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) (W : V.Opens)
    (free : let := action v
      ∀ x : closedPoints V, x.val ∈ W → MulAction.stabilizer Kˣ x = ⊥) :
    let := openAction v U stable
    let := action (U.ι ≫ v)
    ∀ x : closedPoints U.toScheme, x.val ∈ U.ι ⁻¹ᵁ W → MulAction.stabilizer Kˣ x = ⊥ := by
  intro _ _ x hx
  obtain ⟨x', h1, h2⟩ := exists_ambient_closedPoint v U stable x
  refine (Subgroup.eq_bot_iff_forall _).mpr fun u hu => ?_
  let := action v
  have h3 := free x' (by
    rw [h1]
    exact hx)
  refine (Subgroup.eq_bot_iff_forall _).mp h3 u ?_
  rw [MulAction.mem_stabilizer_iff]
  refine Subtype.ext ((h2 u).symm.trans ?_)
  rw [MulAction.mem_stabilizer_iff.mp hu, h1]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

open MonoidalCategory CartesianMonoidalCategory in
/-- The orbit map of a fixed closed point is constant. -/
private lemma orbit_fixed {V : Scheme} (v : V ⟶ 𝐒) [IsSeparated v] [LocallyOfFiniteType v]
    [ModObj 𝐆 (Over.mk v)] (y : closedPoints V)
    (hy : letI := ClosedPointAction.action v
      y ∈ MulAction.fixedPoints Kˣ (closedPoints V)) :
    ClosedPointAction.orbit v y =
      toUnit 𝐆 ≫ (ClosedPointAction.closedPointEquiv v).symm y := by
  let := ClosedPointAction.action v
  apply Over.OverMorphism.ext
  have hw : (ClosedPointAction.orbit v y).left ≫ v = 𝐆.hom := Over.w _
  have hf : LocallyOfFiniteType ((ClosedPointAction.orbit v y).left ≫ v) := by
    rw [hw]; infer_instance
  have : IsReduced 𝐆.left :=
    (congrArg IsReduced (TauCeti.DiagonalizableGroup.groupScheme_X_left K
      (TauCeti.SplitTorus.characterGroup (Fin 1)))).mpr
      (inferInstanceAs (IsReduced (Spec (CommRingCat.of
        (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)))))))
  refine ext_of_apply_eq v Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ ?_
  · intro x _ hx
    let q : 𝟙_ (Over 𝐒) ⟶ 𝐆 := Over.homMk (pointOfClosedPoint 𝐆.hom x hx) (by simp)
    have hq : q.left (IsLocalRing.closedPoint K) = x := pointOfClosedPoint_apply _ _ _ _
    obtain ⟨u, hu⟩ : ∃ u, ClosedPointAction.pointsEquiv.symm u = q :=
      ⟨_, MulEquiv.symm_apply_apply _ q⟩
    have h1 : (ClosedPointAction.orbit v y).left x = y.val := by
      rw [← hq]
      erw [← Scheme.Hom.comp_apply, ← Over.comp_left]
      rw [← ClosedPointAction.closedPointEquiv_val, ← hu, ClosedPointAction.orbit_evaluate,
        MulAction.mem_fixedPoints.1 hy u]
    have h2 : (toUnit 𝐆 ≫ (ClosedPointAction.closedPointEquiv v).symm y).left x = y.val := by
      rw [← hq]
      erw [← Scheme.Hom.comp_apply, ← Over.comp_left]
      rw [← Category.assoc, comp_toUnit, toUnit_unit, Category.id_comp,
        ← ClosedPointAction.closedPointEquiv_val, Equiv.apply_symm_apply]
    rw [h1, h2]
  · rw [hw]
    exact (Over.w (toUnit 𝐆 ≫ (ClosedPointAction.closedPointEquiv v).symm y)).symm

/-- A closed point fixed by the torus is its own limit at both ends of its orbit. -/
@[blueprint "fixed_point_self_limit"]
theorem fixedPoint_selfLimit
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] :
    letI := ClosedPointAction.action v
    ∀ (e : Bool) (y : closedPoints V), y ∈ MulAction.fixedPoints Kˣ (closedPoints V) →
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e y y := by
  intro e y hy
  rw [(OrbitLimits.construction v normal).property.1]
  dsimp only
  refine ⟨⟨CartesianMonoidalCategory.toUnit _ ≫ (ClosedPointAction.closedPointEquiv v).symm y,
    ?_⟩, ?_⟩
  · rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
    exact (orbit_fixed v y hy).symm
  · dsimp only
    rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit,
      CartesianMonoidalCategory.toUnit_unit, Category.id_comp, Equiv.apply_symm_apply]

end

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.Complex.Basic

public noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The rank-two split torus with coordinates `Fin 2` is isomorphic to the split torus with
coordinates `Bool`, in such a way that the Boolean coordinate `i` corresponds to the `Fin 2`
coordinate `finTwoEquiv.symm i` on scheme-valued points. -/
theorem standardPairLoopTorusIso :
    ∃ e : TauCeti.SplitTorus.groupScheme Complex (ULift.{0} (Fin 2)) ≅
        TauCeti.SplitTorus.groupScheme Complex (ULift.{0} Bool),
      ∀ (p : (Spec (CommRingCat.of Complex)).asOver (Spec (CommRingCat.of Complex)) ⟶
          (TauCeti.SplitTorus.groupScheme Complex (ULift.{0} (Fin 2))).X) (i : Bool),
        TauCeti.SplitTorus.schemePointsMulEquiv (R := Complex) (A := Complex)
          (p ≫ e.hom.hom.hom) ⟨i⟩ =
        TauCeti.SplitTorus.schemePointsMulEquiv (R := Complex) (A := Complex) p
          ⟨finTwoEquiv.symm i⟩ := by
  classical
  let f : (ULift.{0} Bool → ℤ) →ₗ[ℤ] (ULift.{0} (Fin 2) → ℤ) :=
    { toFun := fun h k => h ⟨finTwoEquiv k.down⟩
      map_add' := by intro h h'; rfl
      map_smul' := by intro a h; rfl }
  let g : (ULift.{0} (Fin 2) → ℤ) →ₗ[ℤ] (ULift.{0} Bool → ℤ) :=
    { toFun := fun h i => h ⟨finTwoEquiv.symm i.down⟩
      map_add' := by intro h h'; rfl
      map_smul' := by intro a h; rfl }
  have hfg : f ∘ₗ g = LinearMap.id := by
    ext h k
    rcases k with ⟨k⟩
    simp [f, g]
  have hgf : g ∘ₗ f = LinearMap.id := by
    ext h i
    rcases i with ⟨i⟩
    simp [f, g]
  refine ⟨⟨TauCeti.SplitTorus.ofLinearMap Complex f,
      TauCeti.SplitTorus.ofLinearMap Complex g, ?_, ?_⟩, ?_⟩
  · rw [TauCeti.SplitTorus.ofLinearMap_comp (g := f) (f := g), hfg,
      TauCeti.SplitTorus.ofLinearMap_id]
  · rw [TauCeti.SplitTorus.ofLinearMap_comp (g := g) (f := f), hgf,
      TauCeti.SplitTorus.ofLinearMap_id]
  · intro p i
    change TauCeti.SplitTorus.schemePointsMulEquiv (R := Complex) (A := Complex)
        (p ≫ (TauCeti.SplitTorus.ofLinearMap Complex f).hom.hom) ⟨i⟩ =
      TauCeti.SplitTorus.schemePointsMulEquiv (R := Complex) (A := Complex) p
        ⟨finTwoEquiv.symm i⟩
    rw [TauCeti.SplitTorus.schemePointsMulEquiv_ofLinearMap]
    have hfs : f (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{0} Bool)
          (Finsupp.single (⟨i⟩ : ULift.{0} Bool) 1)) =
        Pi.single (⟨finTwoEquiv.symm i⟩ : ULift.{0} (Fin 2)) (1 : ℤ) := by
      rw [Finsupp.linearEquivFunOnFinite_single]
      ext k
      rcases k with ⟨n⟩
      by_cases h : finTwoEquiv n = i
      · have hn : n = finTwoEquiv.symm i := by
          rw [← h, Equiv.symm_apply_apply]
        simp [f, hn]
      · have hn : n ≠ finTwoEquiv.symm i := by
          intro h'
          exact h (by rw [h']; exact Equiv.apply_symm_apply finTwoEquiv i)
        simp [f, h, hn]
    rw [hfs, Finsupp.linearEquivFunOnFinite_symm_single,
      Finsupp.prod_single_index (by simp)]
    simp

end HodgeAtoms

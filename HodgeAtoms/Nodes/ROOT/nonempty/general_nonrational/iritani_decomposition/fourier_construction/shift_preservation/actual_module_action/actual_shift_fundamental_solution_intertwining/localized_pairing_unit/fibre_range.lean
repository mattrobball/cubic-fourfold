module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.Topology.Covering.BalancedProduct.Basic

public section

namespace HodgeAtoms

/-- The range of the fibre inclusion of `X` into its `s`-th finite Borel model is the preimage
under the induced finite Borel map of the range of the fibre inclusion of `Y`. -/
theorem borelFibreInclusion_preimage_range {X Y : Type} [TopologicalSpace X]
    [MulAction ℂˣ X] [TopologicalSpace Y] [MulAction ℂˣ Y] (f : C(X, Y))
    (hf : ∀ (t : ℂˣ) (x : X), f (t • x) = t • f x) (s : ℕ) :
    Set.range (borelFibreInclusion X s) =
      (borelApproximationMap f hf s) ⁻¹' Set.range (borelFibreInclusion Y s) := by
  ext z
  rw [Set.mem_range, Set.mem_preimage, Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨f x, ?_⟩
    let e0 : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
      ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (s + 1) → ℂ); simp⟩
    have hX : (CategoryTheory.ConcreteCategory.hom (borelFibreInclusion X s)) x =
        TauCeti.BalancedProduct.mk ℂˣ e0 x := borelFibreInclusion_apply s x
    have hY : (CategoryTheory.ConcreteCategory.hom (borelFibreInclusion Y s)) (f x) =
        TauCeti.BalancedProduct.mk ℂˣ e0 (f x) := borelFibreInclusion_apply s (f x)
    have hmk : (CategoryTheory.ConcreteCategory.hom (borelApproximationMap f hf s))
          (TauCeti.BalancedProduct.mk ℂˣ e0 x) =
        TauCeti.BalancedProduct.mk ℂˣ e0 (f x) := borelApproximationMap_mk f hf s e0 x
    exact hY.trans (hmk.symm.trans (congrArg
      (fun w => (CategoryTheory.ConcreteCategory.hom (borelApproximationMap f hf s)) w)
      hX.symm))
  · rintro ⟨y, hy⟩
    revert hy
    refine TauCeti.BalancedProduct.ind (motive := fun w =>
      (CategoryTheory.ConcreteCategory.hom (borelFibreInclusion Y s)) y =
        (CategoryTheory.ConcreteCategory.hom (borelApproximationMap f hf s)) w →
        ∃ x, (CategoryTheory.ConcreteCategory.hom (borelFibreInclusion X s)) x = w) ?_ z
    intro e x hy
    let e0 : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
      ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (s + 1) → ℂ); simp⟩
    have hY : (CategoryTheory.ConcreteCategory.hom (borelFibreInclusion Y s)) y =
        TauCeti.BalancedProduct.mk ℂˣ e0 y := borelFibreInclusion_apply s y
    have hmk : (CategoryTheory.ConcreteCategory.hom (borelApproximationMap f hf s))
          (TauCeti.BalancedProduct.mk ℂˣ e x) =
        TauCeti.BalancedProduct.mk ℂˣ e (f x) := borelApproximationMap_mk f hf s e x
    have hEq : TauCeti.BalancedProduct.mk ℂˣ e0 y =
        TauCeti.BalancedProduct.mk ℂˣ e (f x) := hY.symm.trans (hy.trans hmk)
    obtain ⟨g, hgvec, _⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hEq.symm
    refine ⟨g⁻¹ • x, ?_⟩
    have hfib : (CategoryTheory.ConcreteCategory.hom (borelFibreInclusion X s)) (g⁻¹ • x) =
        TauCeti.BalancedProduct.mk ℂˣ e0 (g⁻¹ • x) := borelFibreInclusion_apply s (g⁻¹ • x)
    have hsm : TauCeti.BalancedProduct.mk ℂˣ e0 (g⁻¹ • x) =
        TauCeti.BalancedProduct.mk ℂˣ e x := by
      rw [← hgvec]
      exact (TauCeti.BalancedProduct.mk_smul_left g e0 x).symm
    exact hfib.trans hsm

end HodgeAtoms

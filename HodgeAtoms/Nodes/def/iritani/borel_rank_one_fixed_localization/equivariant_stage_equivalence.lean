module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import Mathlib.Topology.Homotopy.Equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

public section

open CategoryTheory

namespace HodgeAtoms

/-- An equivariant map with an equivariant retraction, whose composite is equivariantly homotopic
to the identity, is a homotopy equivalence on every finite Borel approximation. -/
theorem borelApproximationMap_homotopyEquiv_of_retraction
    {X Y : Type} [TopologicalSpace X] [MulAction ℂˣ X] [ContinuousSMul ℂˣ X]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (f : C(X, Y)) (hf : ∀ (t : ℂˣ) (x : X), f (t • x) = t • f x)
    (g : C(Y, X)) (hg : ∀ (t : ℂˣ) (y : Y), g (t • y) = t • g y)
    (hgf : ∀ x, g (f x) = x)
    (H : C(unitInterval × Y, Y)) (H0 : ∀ y, H (0, y) = y) (H1 : ∀ y, H (1, y) = f (g y))
    (hH : ∀ s (t : ℂˣ) (y : Y), H (s, t • y) = t • H (s, y)) (k : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (borelApproximation X k) (borelApproximation Y k),
      TopCat.ofHom e.toFun = borelApproximationMap f hf k := by
  let E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)
  have hq : IsOpenQuotientMap (fun p : unitInterval × (E × Y) =>
      ((p.1, TauCeti.BalancedProduct.mk ℂˣ p.2.1 p.2.2) :
        unitInterval × TauCeti.BalancedProduct ℂˣ E Y)) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_balancedProductMk
  let K : C(unitInterval × TauCeti.BalancedProduct ℂˣ E Y, TauCeti.BalancedProduct ℂˣ E Y) :=
    { toFun := fun p => TauCeti.BalancedProduct.mapRight (E := E) (fun y => H (p.1, y))
        (hH p.1) p.2
      continuous_toFun := by
        refine hq.isQuotientMap.continuous_iff.2 ?_
        have hc : Continuous fun p : unitInterval × (E × Y) =>
            TauCeti.BalancedProduct.mk ℂˣ p.2.1 (H (p.1, p.2.2)) :=
          isOpenQuotientMap_balancedProductMk.continuous.comp
            ((continuous_fst.comp continuous_snd).prodMk (H.continuous.comp
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
        refine hc.congr fun p => ?_
        exact (TauCeti.BalancedProduct.mapRight_mk (fun y => H (p.1, y)) (hH p.1) p.2.1 p.2.2).symm }
  have hK (s : unitInterval) (e : E) (y : Y) :
      K (s, TauCeti.BalancedProduct.mk ℂˣ e y) = TauCeti.BalancedProduct.mk ℂˣ e (H (s, y)) :=
    TauCeti.BalancedProduct.mapRight_mk (fun y => H (s, y)) (hH s) e y
  refine ⟨⟨(borelApproximationMap f hf k).hom, (borelApproximationMap g hg k).hom, ?_, ?_⟩, rfl⟩
  · have h : (borelApproximationMap g hg k).hom.comp (borelApproximationMap f hf k).hom =
        ContinuousMap.id _ := by
      ext x
      induction x using TauCeti.BalancedProduct.ind with
      | h e x =>
        change borelApproximationMap g hg k (borelApproximationMap f hf k _) = _
        rw [borelApproximationMap_mk, borelApproximationMap_mk, hgf]
        rfl
    rw [h]
  · refine ⟨ContinuousMap.Homotopy.symm ⟨K, fun x => ?_, fun x => ?_⟩⟩
    · induction x using TauCeti.BalancedProduct.ind with
      | h e y =>
        refine (hK 0 e y).trans ?_
        rw [H0]
        rfl
    · induction x using TauCeti.BalancedProduct.ind with
      | h e y =>
        refine (hK 1 e y).trans ?_
        change _ = borelApproximationMap f hf k (borelApproximationMap g hg k
          (TauCeti.BalancedProduct.mk ℂˣ e y))
        rw [borelApproximationMap_mk, borelApproximationMap_mk, H1]

end HodgeAtoms

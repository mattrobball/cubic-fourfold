module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.perm_evaluation.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.pushforward_eq_of_obj_eq
import HodgeAtoms.Nodes.«def».qrr_flow.twisted_descendant

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack HodgeAtoms.QRR HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- It suffices to lift the canonical relabeling to the two presentations of the
universal curve. No coherence between the choices of lifts is needed. -/
theorem qrrFlowTwistedCorrelator_snd_perm_of_lifts
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (d : effectiveNumericalCurveClasses F.structureMap) (k : Fin n → ℕ)
    {I : Type} [Fintype I] [DecidableEq I]
    (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (w : Fin n → I) (σ : Equiv.Perm (Fin n))
    (hmark : ∀ β : IntegralSingularHomology 2 (ComplexPoint F.over),
      let M := (stableMapDMRealization F n β).X
      let r := stableMapRelabelingMorphism F n β σ
      let p := chosenStableMapMarkedCotangentPresentation F n β (stableMapDMRealization_dm F n β).1
      ∀ i : Fin n, ∃ g : StackInGroupoids.Hom p.U p.U, g.IsFiberwiseEquiv ∧
        Nonempty (Cell(p.U,M; g.vcomp p.π, p.π.vcomp r.left)) ∧
        Nonempty (Cell(M,p.U; (p.σ (σ i)).vcomp g, r.left.vcomp (p.σ i))))
    (hmap : ∀ β : IntegralSingularHomology 2 (ComplexPoint F.over),
      let M := (stableMapDMRealization F n β).X
      let r := stableMapRelabelingMorphism F n β σ
      ∃ (U : StableMapUniversalCurve F n β) (g : StackInGroupoids.Hom U.curve U.curve),
        g.IsFiberwiseEquiv ∧ Nonempty (Cell(U.curve,M; g.vcomp U.proj, U.proj.vcomp r.left)) ∧
        Nonempty (Cell(U.curve,schemeStack F.scheme; g.vcomp U.f, U.f))) :
    (qrrFlowTwistedCorrelator F W hW V n (k ∘ σ)).2 d (fun i => φ (w (σ i))) =
      bulkKoszulSign (fun i => (deg (w i) : ℤ)) σ •
        (qrrFlowTwistedCorrelator F W hW V n k).2 d (fun i => φ (w i)) := by
  refine qrrFlowTwistedCorrelator_snd_perm_of_descendant F W hW V n d k σ
    (fun i => deg (w i)) (fun i => φ (w i)) (fun i => hφ (w i)) ?_
  intro β M hM D A z r hr ho _ hv j t m
  let r₀ := stableMapRelabelingMorphism F n β σ
  have hr₀ := properDMStack_hom_isProper hM hM
    (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2 r₀
  have he : r₀.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff r₀.left).mpr
      (stableMapRelabelingMorphism_isEquivalence F n β σ)
  have eq (l : ℤ) : chowProperPushforward ℂ l hM hM r hr =
      chowProperPushforward ℂ l hM hM r₀ hr₀ :=
    chowProperPushforward_eq_of_obj_eq l hM hM r r₀ hr hr₀
      (fun S x => (ho S x).trans (stableMapRelabelingMorphism_obj F n β σ S x).symm)
  rw [eq D] at hv
  rw [eq]
  obtain ⟨U, g, hg, ⟨hp⟩, ⟨hf⟩⟩ := hmap β
  have H := qrrFlowTwistedDescendant_relabel F n β σ r₀ hr₀
    (fun i => by
      obtain ⟨u, hu, ⟨hπ⟩, ⟨hs⟩⟩ := hmark β i
      exact stableMapPsiPower_pushforward_of_curve_equiv F n β σ i r₀ he hr₀ u hu hπ hs)
    W hW V
    (fun α => stableMapIndexChernCharacter_pushforward_of_curve_equiv U r₀ he hr₀ g hg hp hf
      ((normalChartEtaleModule F.scheme).obj (V α).obj)
      (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)))
    k j t D m (virtualFundamentalClass F n β D)
  dsimp only at H
  rw [hv] at H
  exact H

end HodgeAtoms

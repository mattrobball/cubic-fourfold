module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_ideal
public import TauCeti.AlgebraicGeometry.Curves.Node.SingularLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.module_pullback_transport
import Mathlib.AlgebraicGeometry.PullbackCarrier

import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
local notation "Ground" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- The node locus pulled to a smoothing chart is the origin, scheme
theoretically. It maps étale to the parameter divisor and to the node atlas. -/
theorem bigJFixed_smoothing_origin {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) {R : Type} [CommRing R] {T : Scheme.{0}}
    (t : R) (g : T ⟶ A.chart.curve) (b : Spec (.of R) ⟶ A.chart.base)
    (ψ : T ⟶ Spec (.of (NodeAlgebra R t))) [Etale g] [Etale b] [Etale ψ]
    (he : g ≫ A.chart.family = ψ ≫ Spec.algebraMap R (NodeAlgebra R t) ≫ b) :
    let Z := pullback g A.inclusion
    let u := pullback.fst g A.inclusion
    let a := pullback.snd g A.inclusion
    let o := Spec.map (CommRingCat.ofHom (NodeAlgebra.evalZero t).toRingHom)
    Etale a ∧ ∃ l : Z ⟶ Spec (.of (R ⧸ Ideal.span {t})), Etale l ∧ IsPullback u l ψ o := by
  intro Z u a o
  have : AlgebraicGeometry.IsClosedImmersion A.inclusion := A.closed
  have : AlgebraicGeometry.IsClosedImmersion o := by
    unfold o
    rw [← NodeAlgebra.singularLocusIso_inv_subschemeι]
    infer_instance
  let p := Spec.algebraMap R (NodeAlgebra R t)
  let : T.Over (Spec (.of R)) := OverClass.ofHom (ψ ≫ p)
  have hn : AtWorstNodalOfRelativeDimensionOne p := NodeAlgebra.atWorstNodalOfRelativeDimensionOne t
  have hT := hn.comp_of_etale ψ
  have h₁ := bigJFixed_smoothing_ideal A (T := T) hT g b (by change _ = (ψ ≫ p) ≫ b; rw [Category.assoc]; exact he)
  have h₂ := bigJFixed_singular_etale (R := R) (S := R) (X := T)
    (Y := Spec (.of (NodeAlgebra R t))) hT hn ψ (𝟙 _) (by rw [Category.comp_id]; rfl)
  have hk : u.ker = o.ker.comap ψ := by
    have hu := A.inclusion.ker_eq_comap_of_isPullback_of_flat
      (IsPullback.of_hasPullback g A.inclusion).flip
    unfold o
    rw [← NodeAlgebra.singularLocusIso_inv_subschemeι, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_subschemeι]
    exact hu.trans (h₁.trans h₂)
  obtain ⟨l,hl⟩ := exists_isPullback_of_ker_eq_comap u ψ o hk
  exact ⟨inferInstanceAs (Etale (pullback.snd g A.inclusion)),l,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hl inferInstance,hl⟩

end HodgeAtoms.Stack

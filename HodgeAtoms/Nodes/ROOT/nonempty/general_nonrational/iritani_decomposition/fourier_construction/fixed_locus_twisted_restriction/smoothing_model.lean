module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_unramified
public import TauCeti.AlgebraicGeometry.Curves.Node.LocalNormalForm
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth

public section
open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- Each point of the node atlas admits a simultaneous étale refinement
of the total space and the standard model over an étale base, with both
coordinates vanishing at the lifted point. -/
theorem bigJFixed_smoothing_model {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) (x : A.locus) :
    ∃ (R T : Type) (_ : CommRing R) (_ : CommRing T) (t : R)
      (b : Spec (.of R) ⟶ A.chart.base) (g : Spec (.of T) ⟶ A.chart.curve)
      (ψ : Spec (.of T) ⟶ Spec (.of (NodeAlgebra R t))) (y : Spec (.of T)),
      Etale b ∧ Etale g ∧ Etale ψ ∧ g y = A.inclusion x ∧
      g ≫ A.chart.family = ψ ≫ Spec.algebraMap R (NodeAlgebra R t) ≫ b ∧
      NodeAlgebra.coord t 0 ∈ (ψ y).asIdeal ∧ NodeAlgebra.coord t 1 ∈ (ψ y).asIdeal := by
  obtain ⟨_,⟨W,hW,rfl⟩,hx,_⟩ := A.chart.base.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (A.chart.family (A.inclusion x))) isOpen_univ
  let V := A.chart.family ⁻¹ᵁ W
  let U := A.inclusion ⁻¹ᵁ V
  let i := A.inclusion ∣_ V
  let S := Γ(A.chart.base,W)
  let f := (A.chart.family ∣_ W) ≫ hW.isoSpec.hom
  let : V.toScheme.Over (Spec (.of S)) := OverClass.ofHom f
  have : PrestableFamily A.chart.family := A.chart.prestable
  have hn : AtWorstNodalOfRelativeDimensionOne (V.toScheme ↘ Spec (.of S)) :=
    (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
      hW.isoSpec.hom).mpr
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := A.chart.family ∣_ W))
  have := hn.syntomic
  have : AlgebraicGeometry.IsClosedImmersion A.inclusion := A.closed
  have : AlgebraicGeometry.IsClosedImmersion i := by unfold i; infer_instance
  let u : U.toScheme := ⟨x,hx⟩
  have hs : i u ∉ (V.toScheme ↘ Spec (.of S)).smoothLocus := by
    change i u ∈ ((V.toScheme ↘ Spec (.of S)).smoothLocus : Set V.toScheme)ᶜ
    have hi : i.ker = V.toScheme.singularLocus S :=
      gwSmoothingAmbient_chart_inclusion_ker_eq_singularLocus A ⟨W,hW⟩
    rw [← Scheme.support_singularLocus_eq_compl_smoothLocus, ← hi, Scheme.Hom.support_ker]
    exact subset_closure (Set.mem_range_self u)
  obtain ⟨R,_,_,_,T,_,t,g,ψ,y,hg,hψ,hy,he,h₁,h₂⟩ :=
    Scheme.exists_etale_nodeAlgebra_of_notMem_smoothLocus V.toScheme hn hs
  let k := Spec.algebraMap S R
  have : Etale k := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  refine ⟨R,T,_,_,t,k ≫ hW.isoSpec.inv ≫ Scheme.Opens.ι W,g ≫ V.ι,ψ,y,
    inferInstance,inferInstance,hψ,?_,?_,h₁,h₂⟩
  · change V.ι (g y) = _
    rw [hy]
    exact congrArg (fun w : U.toScheme ⟶ A.chart.curve => w u) (morphismRestrict_ι A.inclusion V)
  · change g ≫ f = _ at he
    rw [Category.assoc, show V.ι ≫ A.chart.family = _ from
      (morphismRestrict_ι A.chart.family W).symm]
    rw [← Category.assoc (Spec.algebraMap R (NodeAlgebra R t)) k,
      ← Category.assoc ψ, ← he]
    simp [f]

end HodgeAtoms.Stack

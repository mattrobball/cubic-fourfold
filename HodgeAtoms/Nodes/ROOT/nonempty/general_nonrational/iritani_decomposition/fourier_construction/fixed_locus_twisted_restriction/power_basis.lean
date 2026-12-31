module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis_sequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum
namespace HodgeAtoms
open QRR
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "pb(" p ")" => ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
local notation "gr(" X "," d ")" => DirectSum.summand ℂ (cohomologyPart X) d
open CategoryTheory.Limits
/-- In a positive power the basis is multiplied from last to first,
so its trace-dual is multiplied in the original order of the slots. -/
theorem bigJFixed_power_basis (F : SmoothProjectiveComplexVariety)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (d : I → ℕ) (hφ : ∀ i, φ i ∈ gr(F,d i)) :
    let Y : ℕ → SmoothProjectiveComplexVariety := fun k =>
      @SmoothProjectiveComplexVariety.mk (schemePower F.over k).left
        (schemePower_projective_integral F k).1 (schemePower F.over k).hom
        (by
          have := schemePower_smoothOfRelativeDimension F.over (TopologicalSpace.dim F.over.left) k
          exact SmoothOfRelativeDimension.smooth (k * TopologicalSpace.dim F.over.left) _)
        (schemePower_projective_integral F k).2.2.1
    let π := fun k (i : Fin k) => (Over.homMk (WidePullback.π (fun _ : Fin k => F.over.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F.over k ⟶ F.over)
    ∀ n : ℕ, ∃ c : Module.Basis (Fin (n+1) → I) ℂ (CohomologyRing (Y (n+1))), ∀ v,
      c v = (List.ofFn fun i => pb(π (n+1) i) (φ (v i))).reverse.prod ∧
      c v ∈ gr(Y (n+1), ∑ i, d (v i)) ∧
      dualVectors (Y (n+1)) c v =
        (List.ofFn fun i => pb(π (n+1) i) (dualVectors F φ (v i))).prod := by
  intro Y π
  let q : F.over ⟶ schemePower F.over 1 := schemePowerLift F.over 1 (fun _ => 𝟙 _)
  have qp : q ≫ π 1 0 = 𝟙 _ := Over.OverMorphism.ext (WidePullback.lift_π
    (fun _ : Fin 1 => F.over.hom) F.over.hom (fun _ => 𝟙 _) (fun _ => Category.id_comp _) 0)
  have pq : π 1 0 ≫ q = 𝟙 _ := by
    apply Over.OverMorphism.ext
    apply WidePullback.hom_ext (arrows := fun _ : Fin 1 => F.over.hom)
    · intro i
      rw [Subsingleton.elim i 0]
      exact congrArg Over.Hom.left (show (π 1 0 ≫ q) ≫ π 1 0 = 𝟙 _ ≫ π 1 0 by
        rw [Category.assoc,qp,Category.comp_id,Category.id_comp])
    · exact (Over.w (π 1 0 ≫ q)).trans (Over.w (𝟙 _)).symm
  refine bigJFixed_basis_sequence F φ d hφ Y π q qp pq ?_
  intro k
  obtain ⟨p,h,hp⟩ := bigJFixed_power_split F.over (k+1)
  exact ⟨p,h,fun i => Over.OverMorphism.ext (hp i)⟩
end HodgeAtoms

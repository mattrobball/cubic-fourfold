module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_thickening
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- A vector coming from a smooth affine branch in an étale chart with xy=0
has vanishing product of its two coordinate derivatives. -/
theorem bigJFixed_branch_axis {K B : Type} [CommRing K] [CommRing B]
    {U D : Scheme.{0}} [IsAffine U] (p : U ⟶ Spec (.of K)) [Smooth p]
    (a : U ⟶ D) (g : Spec (.of B) ⟶ D) [Etale g]
    (v : Spec (.of (DualNumber K)) ⟶ U)
    (hv : v ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K)))
    (ρ : B →+* DualNumber K) (hρ : Spec.map (CommRingCat.ofHom ρ) ≫ g = v ≫ a)
    (x y : B) (hxy : x * y = 0) (hx : (ρ x).fst = 0) (hy : (ρ y).fst = 0) :
    (ρ x).snd * (ρ y).snd = 0 := by
  obtain ⟨T, hT, π, ι, hπι, ht, det⟩ := bigJFixed_branch_thickening K
  let _ := TauCeti.AlgebraicGeometry.FormallySmooth.of_smooth_of_isAffine p
  let _ := TauCeti.AlgebraicGeometry.FormallyEtale.of_etale g
  have hs : CommRingCat.ofHom ι ≫ CommRingCat.ofHom π =
      CommRingCat.ofHom (TrivSqZeroExt.inlHom K K) := by
    ext r : 2
    exact hπι r
  obtain ⟨w, hw, _⟩ := TauCeti.AlgebraicGeometry.FormallySmooth.exists_lift (f := p)
    (Spec.map (CommRingCat.ofHom π)) v (Spec.map (CommRingCat.ofHom ι))
    (by rw [hv, ← Spec.map_comp, hs])
  obtain ⟨l, ⟨hl, _⟩, _⟩ := TauCeti.AlgebraicGeometry.FormallyEtale.existsUnique_lift (f := g)
    (Spec.map (CommRingCat.ofHom π)) (Spec.map (CommRingCat.ofHom ρ)) (w ≫ a)
    (by rw [hρ, ← Category.assoc, hw])
  obtain ⟨φ, rfl⟩ := Spec.map_surjective l
  rw [← Spec.map_comp] at hl
  have he (z : B) : π (φ z) = ρ z :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hl)) z
  simp only [← he] at hx hy ⊢
  exact det _ _ (by rw [← map_mul, hxy, map_zero]) hx hy

end HodgeAtoms

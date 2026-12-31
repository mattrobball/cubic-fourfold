module
public import TauCeti.AlgebraicGeometry.Curves.Node.LocalNormalForm
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
open IsLocalRing
namespace HodgeAtoms

/-- Pointed normal form retaining the specified geometric point and
the residue homomorphism on the étale base. -/
theorem bigJFixed_node_chart {R K : Type} [CommRing R] [Field K] [IsAlgClosed K]
    (X : Scheme.{0}) [X.Over (Spec (.of R))]
    (hn : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of R)))
    (x : Spec (.of K) ⟶ X) (hx : letI := hn.syntomic
      x (closedPoint K) ∉ (X ↘ Spec (.of R)).smoothLocus) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra R L) (_ : Algebra.Etale R L)
      (W : Scheme.{0}) (a : L) (g : W ⟶ X)
      (ψ : W ⟶ Spec (.of (NodeAlgebra L a))) (w : Spec (.of K) ⟶ W) (ρ : L →+* K),
      Etale g ∧ Etale ψ ∧ w ≫ g = x ∧
      g ≫ (X ↘ Spec (.of R)) = ψ ≫ Spec.algebraMap L (NodeAlgebra L a) ≫ Spec.algebraMap R L ∧
      w ≫ ψ ≫ Spec.algebraMap L (NodeAlgebra L a) = Spec.map (CommRingCat.ofHom ρ) ∧
      ρ a = 0 ∧ ∀ l, coord a l ∈ (ψ (w (closedPoint K))).asIdeal := by
  obtain ⟨L,_,_,et,T,_,a,g,ψ,y,hg,hψ,gy,base,y₀,y₁⟩ :=
    X.exists_etale_nodeAlgebra_of_notMem_smoothLocus hn hx
  obtain ⟨u,hu,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := x) y (closedPoint K) gy
  let : IsLocallyArtinian (pullback g x) :=
    IsLocallyArtinian.of_locallyQuasiFinite (pullback.snd g x)
  let pt := pointOfClosedPoint (pullback.snd g x) u isClosed_singleton
  let w := pt ≫ pullback.fst g x
  have wy : w (closedPoint K) = y := by
    have eq : pt (closedPoint K) = u :=
      pointOfClosedPoint_apply (pullback.snd g x) u isClosed_singleton (closedPoint K)
    exact (congrArg (fun v => pullback.fst g x v) eq).trans hu
  have wx : w ≫ g = x := by
    dsimp only [w,pt]
    rw [Category.assoc,pullback.condition,← Category.assoc,pointOfClosedPoint_comp,Category.id_comp]
  obtain ⟨r,hr⟩ := Spec.map_surjective (w ≫ ψ ≫ Spec.algebraMap L (NodeAlgebra L a))
  refine ⟨L,_,_,et,_,a,g,ψ,w,r.hom,hg,hψ,wx,base,hr.symm,?_,?_⟩
  · have mem : a ∈ (Spec.map r (closedPoint K)).asIdeal := by
      rw [hr]
      change algebraMap L (NodeAlgebra L a) a ∈ (ψ (w (closedPoint K))).asIdeal
      rw [wy,← coord_zero_mul_coord_one]
      exact Ideal.mul_mem_left _ _ y₁
    change r.hom a ∈ maximalIdeal K at mem
    rwa [maximalIdeal_eq_bot,Ideal.mem_bot] at mem
  · intro l
    rw [wy]
    fin_cases l
    · exact y₀
    · exact y₁

end HodgeAtoms

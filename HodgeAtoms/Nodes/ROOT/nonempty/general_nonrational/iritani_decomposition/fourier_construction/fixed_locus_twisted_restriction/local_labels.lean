module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.puncture_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.raise_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_descent

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- After a smooth affine base change through a prescribed geometric point, two sections of the punctured curve meet every component of the residue fibre there. -/
theorem bigJFixed_local_labels {K : Type} [Field K] [IsAlgClosed K] {D C S : Scheme.{0}}
    (π : C ⟶ S) [PrestableFamily π] (hg : Stack.GenusZero π)
    (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S) (sing : ∀ y : S, σ y ∉ π.smoothLocus)
    (j : D ⟶ C) [IsOpenImmersion j] (hj : Set.range j = (Set.range σ)ᶜ)
    (a : Spec (.of K) ⟶ S) :
    let f := j ≫ π
    ∃ (R : Type) (_ : CommRing R) (b : Spec (.of R) ⟶ S) (y : Spec (.of K) ⟶ Spec (.of R)),
      Smooth b ∧ y ≫ b = a ∧
      let q := pullback.snd f b
      ∃ (r : Fin 2 → (Spec (.of R) ⟶ pullback f b)) (hr : ∀ i, r i ≫ q = 𝟙 _),
        Function.Surjective (β := _root_.ConnectedComponents (q.fiber (y (IsLocalRing.closedPoint K)))) fun i =>
        ((ConnectedAlongSection.mk _ _ q (r i) (hr i)).sectionPoint (y (IsLocalRing.closedPoint K)) :
          _root_.ConnectedComponents (q.fiber (y (IsLocalRing.closedPoint K)))) := by
  intro f
  obtain ⟨x,hx,sm,cover⟩ := bigJFixed_puncture_points π hg σ hs sing j hj a
  obtain ⟨R,_,b,y,t,hb,hy,ht,yt⟩ := bigJFixed_raise_pair f a x hx sm
  let r (i) := pullback.lift (t i) (𝟙 _) ((ht i).trans (Category.id_comp b).symm)
  have hr (i) : r i ≫ pullback.snd f b = 𝟙 _ := pullback.lift_snd ..
  refine ⟨R,_,b,y,hb,hy,r,hr,bigJFixed_label_descent f a x hx cover b y hy r hr ?_⟩
  intro i
  rw [show r i ≫ pullback.fst f b = t i from pullback.lift_fst ..,yt]

end HodgeAtoms

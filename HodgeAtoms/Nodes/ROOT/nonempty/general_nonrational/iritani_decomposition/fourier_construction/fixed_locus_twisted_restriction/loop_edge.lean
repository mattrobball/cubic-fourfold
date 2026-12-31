module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_path
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_spectrum
import StacksFrontier.Algebra.Homology.DerivedCategory.TriangleMorphismHomology

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open scoped ZeroObject
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {K B D S T : DerivedCategory C} {k : K ⟶ B} {d : B ⟶ D} {j : D ⟶ K⟦(1 : ℤ)⟧}

/-- The smoothing conormal injects into relative cotangent homology,
since the normalized domain term has no degree minus two homology. -/
theorem bigJFixed_loop_conormal {b : B ⟶ S} {s : S ⟶ T} {δ : T ⟶ K⟦(1 : ℤ)⟧}
    (h : Triangle.mk (k ≫ b) s δ ∈ distTriang _) (ht : IsZero ((homologyFunctor C (-2)).obj T)) :
    Mono ((homologyFunctor C (-1)).map k) := by
  have hm : Mono ((homologyFunctor C (-1)).map (k ≫ b)) :=
    Stacks.DerivedCategory.mono_homologyFunctor_map_mor₁_of_isZero h (-2) ht
  rw [Functor.map_comp] at hm
  exact mono_of_mono _ ((homologyFunctor C (-1)).map b)

/-- The scalar equation on the conormal determines the action on the
fibre of the change-of-base map and its connecting morphism. -/
theorem bigJFixed_loop_fibre {L : C} (W : Triangle.mk k d j ∈ distTriang _)
    (e : K ≅ ((singleFunctor C 0).obj L)⟦(1 : ℤ)⟧)
    (a : B ⟶ B) (v : D ⟶ D) (w : K ⟶ K) (hd : a ≫ d = d ≫ v)
    (hm : Mono ((homologyFunctor C (-1)).map k))
    (hw : (homologyFunctor C (-1)).map (k ≫ a) = (homologyFunctor C (-1)).map (w ≫ k)) :
    w ≫ k = k ≫ a ∧ v ≫ j = j ≫ w⟦(1 : ℤ)⟧' := by
  obtain ⟨t,ht,hj⟩ := complete_distinguished_triangle_morphism₁ _ _ W W a v hd.symm
  change k ≫ a = t ≫ k at ht
  have eq : t = w := by
    apply bigJFixed_smoothing_projector e
    apply (cancel_mono ((homologyFunctor C (-1)).map k)).mp
    rw [← Functor.map_comp,← Functor.map_comp,← ht,hw]
  subst w
  exact ⟨ht.symm,hj.symm⟩

/-- Prepend a smoothing edge using the scalar at the attaching mark.
The difference on the conormal need only be checked on homology. -/
theorem bigJFixed_loop_edge {I : Type*} [DecidableEq I] (κ i : I) {L : C}
    (W : Triangle.mk k d j ∈ distTriang _)
    (e : K ≅ ((singleFunctor C 0).obj L)⟦(1 : ℤ)⟧)
    (s : I → (K ⟶ K)) (a : B ⟶ B) (v : D ⟶ D) (hd : a ≫ d = d ≫ v)
    (hm : Mono ((homologyFunctor C (-1)).map k))
    (hw : (homologyFunctor C (-1)).map (k ≫ a) =
      (homologyFunctor C (-1)).map ((s κ - s i) ≫ k))
    (hs : ∀ b, b ≠ κ → IsIso (s κ - s b))
    {E : DerivedCategory C} {r : D ⟶ E} {t : E ⟶ E} {P : List (DerivedCategory C)}
    (tail : BigJFixedMovingPath P r v t) :
    BigJFixedMovingPath ((((singleFunctor C 0).obj (if i = κ then L else 0))⟦(1 : ℤ)⟧) :: P)
      (d ≫ r) a t := by
  obtain ⟨hk,hj⟩ := bigJFixed_loop_fibre W e a v (s κ - s i) hd hm hw
  obtain ⟨N,_,lp,lr,il⟩ := bigJFixed_smoothing_spectrum κ e s (s κ) rfl hs i
  exact .cons W N hk hd hj lp lr il tail

end HodgeAtoms.Stack

module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_rank_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_match
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Rk(" h "," x "," M ")" => bigJFixed_point_rank h x M


/-- A selected domain has the same rank on two test stacks at every character: its absolute and
relative weights are pulled back from one connected component, or vanish when the character is
missing. -/
theorem bigJFixed_series_cone {Q Q' F : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hQ' : IsDeligneMumford Q') (hF : IsDeligneMumford F)
    [ConnectedSpace (StackPoints F)]
    (w : StackInGroupoids.Hom Q F) (w' : StackInGroupoids.Hom Q' F)
    (x : GeometricPoint Q) (x' : GeometricPoint Q')
    {I J : Type} (φ : I ↪ J) (i : J) (A R : I → D[F])
    (hA : ∀ j, PerfectAmplitudeComplex F hF (A j)) (hR : ∀ j, PerfectAmplitudeComplex F hF (R j))
    {U V X E : D[Q]} {U' V' X' E' : D[Q']}
    (P : Retract X E) (hE : PerfectAmplitudeComplex Q hQ E)
    (P' : Retract X' E') (hE' : PerfectAmplitudeComplex Q' hQ' E')
    (hu : ∀ j, φ j = i → Nonempty ((dmStackDerivedPullback w hF hQ).obj (A j) ≅ U))
    (mu : i ∉ Set.range φ → IsZero U)
    (hv : ∀ j, φ j = i → Nonempty ((dmStackDerivedPullback w hF hQ).obj (R j) ≅ V))
    (mv : i ∉ Set.range φ → IsZero V)
    (hu' : ∀ j, φ j = i → Nonempty ((dmStackDerivedPullback w' hF hQ').obj (A j) ≅ U'))
    (mu' : i ∉ Set.range φ → IsZero U')
    (hv' : ∀ j, φ j = i → Nonempty ((dmStackDerivedPullback w' hF hQ').obj (R j) ≅ V'))
    (mv' : i ∉ Set.range φ → IsZero V')
    {a : U ⟶ V} {b : V ⟶ X} {δ : X ⟶ U⟦(1 : ℤ)⟧} (h : Triangle.mk a b δ ∈ distTriang D[Q])
    {a' : U' ⟶ V'} {b' : V' ⟶ X'} {δ' : X' ⟶ U'⟦(1 : ℤ)⟧}
    (h' : Triangle.mk a' b' δ' ∈ distTriang D[Q']) :
    Rk(hQ,x,X) = Rk(hQ',x',X') := by
  have perf {T : StackInGroupoids.{0}} (hT : IsDeligneMumford T) (t : StackInGroupoids.Hom T F)
      {G : D[T]} (hG : PerfectAmplitudeComplex T hT G) (S : I → D[F])
      (hS : ∀ j, PerfectAmplitudeComplex F hF (S j)) {W : D[T]}
      (hit : ∀ j, φ j = i → Nonempty ((dmStackDerivedPullback t hF hT).obj (S j) ≅ W))
      (miss : i ∉ Set.range φ → IsZero W) : PerfectAmplitudeComplex T hT W := by
    by_cases hi : i ∈ Set.range φ
    · obtain ⟨j,hj⟩ := hi
      obtain ⟨e⟩ := hit j hj
      exact perfectAmplitudeComplex_of_retract (Retract.ofIso e.symm)
        (perfectAmplitudeComplex_dmPullback t hF hT (hS j))
    · exact perfectAmplitudeComplex_of_retract
        { i := 0, r := 0, retract := (miss hi).eq_of_src _ _ } hG
  exact bigJFixed_point_rank_match_cone hQ hQ' x x' h (perf hQ w hE A hA hu mu)
    (perf hQ w hE R hR hv mv) (perfectAmplitudeComplex_of_retract P hE) h'
    (perf hQ' w' hE' A hA hu' mu') (perf hQ' w' hE' R hR hv' mv')
    (perfectAmplitudeComplex_of_retract P' hE')
    (bigJFixed_series_match hQ hQ' hF w w' x x' φ i A hA hu mu hu' mu')
    (bigJFixed_series_match hQ hQ' hF w w' x x' φ i R hR hv mv hv' mv')

end HodgeAtoms.Stack

module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_rank_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_bundle
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Rk(" h "," x "," M ")" => bigJFixed_point_rank h x M


/-- Two selections from the same perfect weight family have equal rank
on connected support, including all missing characters. -/
theorem bigJFixed_series_match {Q Q' F : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hQ' : IsDeligneMumford Q') (hF : IsDeligneMumford F)
    [ConnectedSpace (StackPoints F)]
    (w : StackInGroupoids.Hom Q F) (w' : StackInGroupoids.Hom Q' F)
    (x : GeometricPoint Q) (x' : GeometricPoint Q')
    {I J : Type} (φ : I ↪ J) (i : J) (A : I → D[F])
    (hA : ∀ j, PerfectAmplitudeComplex F hF (A j))
    {X : D[Q]} {X' : D[Q']}
    (hit : ∀ j, φ j = i → Nonempty ((dmStackDerivedPullback w hF hQ).obj (A j) ≅ X))
    (miss : i ∉ Set.range φ → IsZero X)
    (hit' : ∀ j, φ j = i → Nonempty ((dmStackDerivedPullback w' hF hQ').obj (A j) ≅ X'))
    (miss' : i ∉ Set.range φ → IsZero X') :
    Rk(hQ,x,X) = Rk(hQ',x',X') := by
  by_cases hi : i ∈ Set.range φ
  · obtain ⟨j,hj⟩ := hi
    obtain ⟨e⟩ := hit j hj
    obtain ⟨e'⟩ := hit' j hj
    exact bigJFixed_point_rank_match_pullback hQ hQ' hF (hA j) w w' x x' e.symm e'.symm
  · rw [bigJFixed_point_rank_zero hQ x (miss hi), bigJFixed_point_rank_zero hQ' x' (miss' hi)]

end HodgeAtoms.Stack

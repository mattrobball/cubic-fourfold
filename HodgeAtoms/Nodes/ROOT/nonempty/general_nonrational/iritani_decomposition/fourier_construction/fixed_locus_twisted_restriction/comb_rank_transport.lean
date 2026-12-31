module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_const
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentBiproduct

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Rk(" h "," x "," M ")" => bigJFixed_point_rank h x M

variable {Q Q' : StackInGroupoids.{0}}

/-- The rank at a geometric point of a sum of two perfect complexes is the sum of the ranks. -/
theorem bigJFixed_point_rank_biprod (hQ : IsDeligneMumford Q) (x : GeometricPoint Q)
    {A B : D[Q]} (hA : PerfectAmplitudeComplex Q hQ A) (hB : PerfectAmplitudeComplex Q hQ B) :
    Rk(hQ, x, A ⊞ B) = Rk(hQ, x, A) + Rk(hQ, x, B) :=
  bigJFixed_point_rank_triangle hQ x (binaryBiproductTriangle_distinguished A B) hA
    (bigJFixed_perfect_sum hQ hA hB) hB

/-- A finite nonempty sum of perfect complexes is perfect, and its rank at a geometric point
is the sum of the ranks. -/
theorem bigJFixed_point_rank_biproduct (hQ : IsDeligneMumford Q) (x : GeometricPoint Q)
    {n : ℕ} (Y : Fin (n + 1) → D[Q]) (hY : ∀ i, PerfectAmplitudeComplex Q hQ (Y i)) :
    PerfectAmplitudeComplex Q hQ (⨁ Y) ∧ Rk(hQ, x, ⨁ Y) = ∑ i, Rk(hQ, x, Y i) := by
  induction n with
  | zero =>
    have e : ⨁ Y ≅ Y 0 :=
      { hom := biproduct.π Y 0
        inv := biproduct.ι Y 0
        hom_inv_id := biproduct.hom_ext' _ _ fun j => by
          obtain rfl : j = 0 := Fin.fin_one_eq_zero j
          simp
        inv_hom_id := biproduct.ι_π_self Y 0 }
    refine ⟨perfectAmplitudeComplex_of_iso e.symm (hY 0), ?_⟩
    rw [bigJFixed_point_rank_iso hQ x e, Fin.sum_univ_one]
  | succ n ih =>
    obtain ⟨hp, hr⟩ := ih (fun i : Fin (n + 1) => Y i.succ) (fun i => hY i.succ)
    have e := Stacks.CategoryTheory.Limits.biproductFinSuccIso (n + 1) Y
    refine ⟨perfectAmplitudeComplex_of_iso e.symm (bigJFixed_perfect_sum hQ (hY 0) hp), ?_⟩
    rw [bigJFixed_point_rank_iso hQ x e, bigJFixed_point_rank_biprod hQ x (hY 0) hp, hr]
    exact (Fin.sum_univ_succ fun i => bigJFixed_point_rank hQ x (Y i)).symm

/-- Two complexes, on two stacks, both isomorphic to pullbacks of one perfect complex on a
stack with connected space of points, have the same rank at any two geometric points. -/
theorem bigJFixed_point_rank_match_pullback {F : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hQ' : IsDeligneMumford Q') (hF : IsDeligneMumford F)
    [ConnectedSpace (StackPoints F)] {A : D[F]} (hA : PerfectAmplitudeComplex F hF A)
    (w : StackInGroupoids.Hom Q F) (w' : StackInGroupoids.Hom Q' F)
    (x : GeometricPoint Q) (x' : GeometricPoint Q') {M : D[Q]} {M' : D[Q']}
    (e : M ≅ (dmStackDerivedPullback w hF hQ).obj A)
    (e' : M' ≅ (dmStackDerivedPullback w' hF hQ').obj A) :
    Rk(hQ, x, M) = Rk(hQ', x', M') := by
  rw [bigJFixed_point_rank_iso hQ x e, bigJFixed_point_rank_iso hQ' x' e',
    bigJFixed_point_rank_pullback hF hQ w x A, bigJFixed_point_rank_pullback hF hQ' w' x' A]
  exact bigJFixed_point_rank_const hF hA _ _

/-- Third terms of two distinguished triangles of perfect complexes, on two stacks, have the
same rank at two geometric points as soon as the first terms do and the second terms do. -/
theorem bigJFixed_point_rank_match_cone (hQ : IsDeligneMumford Q) (hQ' : IsDeligneMumford Q')
    (x : GeometricPoint Q) (x' : GeometricPoint Q')
    {U V M : D[Q]} {i : U ⟶ V} {j : V ⟶ M} {k : M ⟶ U⟦(1 : ℤ)⟧}
    (h : Triangle.mk i j k ∈ distTriang _)
    (hU : PerfectAmplitudeComplex Q hQ U) (hV : PerfectAmplitudeComplex Q hQ V)
    (hM : PerfectAmplitudeComplex Q hQ M)
    {U' V' M' : D[Q']} {i' : U' ⟶ V'} {j' : V' ⟶ M'} {k' : M' ⟶ U'⟦(1 : ℤ)⟧}
    (h' : Triangle.mk i' j' k' ∈ distTriang _)
    (hU' : PerfectAmplitudeComplex Q' hQ' U') (hV' : PerfectAmplitudeComplex Q' hQ' V')
    (hM' : PerfectAmplitudeComplex Q' hQ' M')
    (hUU : Rk(hQ, x, U) = Rk(hQ', x', U')) (hVV : Rk(hQ, x, V) = Rk(hQ', x', V')) :
    Rk(hQ, x, M) = Rk(hQ', x', M') := by
  have t := bigJFixed_point_rank_triangle hQ x h hU hV hM
  have t' := bigJFixed_point_rank_triangle hQ' x' h' hU' hV' hM'
  omega

/-- Two entries of smoothing lists, on two stacks: under one and the same condition both are
vector bundles of one constant rank placed in degree minus one, and otherwise both are zero.
They have the same rank at any two geometric points. -/
theorem bigJFixed_point_rank_match_head (hQ : IsDeligneMumford Q) (hQ' : IsDeligneMumford Q')
    (x : GeometricPoint Q) (x' : GeometricPoint Q') (b : Prop) [Decidable b] (r : ℕ)
    (N : DifferentialStackModules Q) (N' : DifferentialStackModules Q')
    (hf : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)) N)
    (hr : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison Q).inv).obj N) r)
    (hf' : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Q'.toSchPseudofunctor)) N')
    (hr' : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison Q').inv).obj N') r) :
    Rk(hQ, x, ((DerivedCategory.singleFunctor _ 0).obj (if b then N else 0))⟦(1 : ℤ)⟧) =
      Rk(hQ', x', ((DerivedCategory.singleFunctor _ 0).obj (if b then N' else 0))⟦(1 : ℤ)⟧) := by
  by_cases hb : b
  · simp only [hb, ↓reduceIte]
    rw [bigJFixed_point_rank_bundle hQ x N r hf hr,
      bigJFixed_point_rank_bundle hQ' x' N' r hf' hr']
  · simp only [hb, ↓reduceIte]
    rw [bigJFixed_point_rank_zero hQ x ((shiftFunctor _ (1 : ℤ)).map_isZero
        ((DerivedCategory.singleFunctor _ 0).map_isZero (isZero_zero _))),
      bigJFixed_point_rank_zero hQ' x' ((shiftFunctor _ (1 : ℤ)).map_isZero
        ((DerivedCategory.singleFunctor _ 0).map_isZero (isZero_zero _)))]

/-- Transport of the rank equation of a comb from one geometric point to another, possibly on
another stack: if the sources have the same rank, the entries of the two smoothing lists have
pairwise the same ranks, and the perfect summands of the two ends have pairwise the same
ranks, then the rank equation at the second point gives the rank equation at the first. -/
theorem bigJFixed_comb_rank_transport (hQ : IsDeligneMumford Q) (hQ' : IsDeligneMumford Q')
    (x : GeometricPoint Q) (x' : GeometricPoint Q') {X : D[Q]} {X' : D[Q']}
    (hX : Rk(hQ, x, X) = Rk(hQ', x', X'))
    {n : ℕ} (Y : Fin (n + 1) → D[Q]) (Y' : Fin (n + 1) → D[Q'])
    (hYp : ∀ i, PerfectAmplitudeComplex Q hQ (Y i))
    (hYp' : ∀ i, PerfectAmplitudeComplex Q' hQ' (Y' i))
    (hY : ∀ i, Rk(hQ, x, Y i) = Rk(hQ', x', Y' i))
    {L : List D[Q]} {L' : List D[Q']}
    (hL : List.Forall₂ (fun A A' => Rk(hQ, x, A) = Rk(hQ', x', A')) L L')
    (h' : Rk(hQ', x', X') = (L'.map (bigJFixed_point_rank hQ' x')).sum + Rk(hQ', x', ⨁ Y')) :
    Rk(hQ, x, X) = (L.map (bigJFixed_point_rank hQ x)).sum + Rk(hQ, x, ⨁ Y) := by
  have hs : (L.map (bigJFixed_point_rank hQ x)).sum =
      (L'.map (bigJFixed_point_rank hQ' x')).sum := by
    clear h'
    induction hL with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h, ih]
  rw [hX, h', hs, (bigJFixed_point_rank_biproduct hQ x Y hYp).2,
    (bigJFixed_point_rank_biproduct hQ' x' Y' hYp').2]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (hY i).symm)

end HodgeAtoms.Stack

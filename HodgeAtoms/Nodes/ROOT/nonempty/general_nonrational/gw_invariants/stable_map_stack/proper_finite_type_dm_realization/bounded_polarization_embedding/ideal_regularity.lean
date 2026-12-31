module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.castelnuovo_mumford_regular_ideal_sheaf
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.data_leaf1
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.fiber_rank_and_very_ampleness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.genus_zero_image_ideal_regular

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "Poly(" K "," n ")" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
local notation "PSpace(" K "," n ")" => Proj (Poly(K, n))

/-- On each geometric fibre of a genus-zero stable map, a basis of the sections of the
polarization gives a closed immersion whose image ideal is 2-regular. The pullback of
the degree-one homogeneous coordinates under the immersion recovers the chosen basis. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity"]
theorem stableMapPolarization_imageIdeal_twoRegular
    (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (ι : Y.scheme ⟶ PSpace(ℂ, N)) [IsClosedImmersion ι]
    (hι : ι ≫ Proj.toSpecZero (Poly(ℂ, N)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly(ℂ, N) 0))) = Y.structureMap)
    {S : Scheme} (sS : S ⟶ Spec (.of ℂ)) {n : ℕ}
    (ξ : Stack.MarkedMapObject Y.structureMap sS n)
    (hStable : PrestableMap.IsStableMap ξ.of.obj) (d : ℤ) (hd : 0 ≤ d)
    (he : 1 ≤ 3 * d + (n : ℤ) - 2) :
    let e := (3 * d + (n : ℤ) - 2).toNat
    let H : InvertibleSheaf Y.scheme :=
      (InvertibleSheaf.pullback ι).obj
        ⟨Proj.twistingSheaf (Poly(ℂ, N)) 1, standardProjectiveO1_isInvertible N⟩
    let π := ξ.of.obj.curve.toBase
    let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap sS
    (∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (pullback.fst π s ≫ f)).obj H) = d) →
    ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
    let C := pullback π s
    letI : C.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    let A := (InvertibleSheaf.pullback (pullback.fst π s)).obj
      (stableMapPolarization ξ.of.obj.curve f H)
    let O₁ := Proj.twistingSheaf (Poly(K, e)) 1
    ∀ b : Module.Basis (Fin (e + 1)) K Γ(A.obj, ⊤),
      ∃ j : C ⟶ PSpace(K, e),
        IsClosedImmersion j ∧
        j ≫ Proj.toSpecZero (Poly(K, e)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (Poly(K, e) 0))) =
            pullback.snd π s ∧
        (∃ α : (Scheme.Modules.pullback j).obj O₁ ≅ A.obj,
          ∀ a : Fin (e + 1), α.hom.app ⊤
            (j.pullbackSectionsLE O₁ ⊤ ⊤ (by simp)
              (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
                ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = b a) ∧
    ∃ I : FinitelyPresentedSheaf (PSpace(K, e)),
      I.obj = j.ker.sheaf ∧ castelnuovoMumfordRegularIdealSheaf K e 2 I := by
  dsimp only
  intro hdegree K hK hKalg s
  let e := (3 * d + (n : ℤ) - 2).toNat
  let H : InvertibleSheaf Y.scheme :=
    (InvertibleSheaf.pullback ι).obj
      ⟨Proj.twistingSheaf (Poly(ℂ, N)) 1, standardProjectiveO1_isInvertible N⟩
  let π := ξ.of.obj.curve.toBase
  let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap sS
  let C := pullback π s
  letI : C.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
  let A := (InvertibleSheaf.pullback (pullback.fst π s)).obj
    (stableMapPolarization ξ.of.obj.curve f H)
  have hRankVery := stableMapPolarization_fiberRankAndVeryAmple
    Y ι hι sS ξ hStable d hd he hdegree K s
  obtain ⟨_, hRank, hVery⟩ := hRankVery
  let P : PointedPrestableFamily (Spec (.of K)) n := ξ.of.obj.curve.pullback s
  have hgenus : Stack.GenusZero P.toBase := by
    dsimp only [P]
    exact ξ.of.property.of_isPullback (IsPullback.of_hasPullback π s)
  intro b
  obtain ⟨j, hj, hBase, hCoordinates⟩ :=
    veryAmple_basisCompleteLinearSeries (K := K) (X := C) (L := A) (e := e)
      hRank hVery b
  obtain ⟨I, hI, hRegular⟩ :=
    genusZeroCompleteSeries_imageIdeal_twoRegular (P := P) hgenus A e
      hRank hVery b j hj hBase hCoordinates
  exact ⟨j, hj, hBase, hCoordinates, ⟨I, hI, hRegular⟩⟩

end HodgeAtoms

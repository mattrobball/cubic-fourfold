module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.infinity_normal_function
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.fibre
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.tangent_kernel

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

local notation "J[" X "," I "]" =>
  ((Over.homMk (I).subschemeι rfl : Z[X,I] ⟶ X) ⊗ₘ 𝟙 Pline)
local notation "slice0[" X "," I "]" =>
  CartesianMonoidalCategory.lift (𝟙 Z[X,I])
    (toUnit Z[X,I] ≫ scalingActionEndpoint (B := S) (0 : Fin 2))

/-- **Tangent space of a closed smooth subvariety.** Let `j : P → Q` be a closed immersion of smooth
complex schemes. A tangent vector of `Q` at `j y` that is killed by the differential of every regular
function near `j y` vanishing on the image of `j` is in the range of the differential of `j`. -/
@[blueprint "closed_immersion_tangent_of_regular_functions"]
theorem closedImmersion_mem_range_mfderiv_of_regular_functions
    {P Q : Over S} (j : P ⟶ Q) [IsClosedImmersion j.left] (n m : ℕ)
    [SmoothOfRelativeDimension n P.hom] [SmoothOfRelativeDimension m Q.hom]
    (y : ComplexPoint P) (v : Fin m → ℂ)
    (hv : ∀ (U : Q.left.Opens) (q : Γ(Q.left, U)), (Point.continuousMap j y).underlying ∈ U →
      (∀ x : ComplexPoint P, (Point.continuousMap j x).underlying ∈ U →
        Point.evaluate U q (Point.continuousMap j x) = 0) →
      let D : (Fin m → ℂ) →L[ℂ] ℂ :=
        mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ) (Point.evaluate U q) (Point.continuousMap j y)
      D v = 0) :
    let B : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) :=
      mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) (Point.continuousMap j) y
    ∃ u : Fin n → ℂ, v = B u := by
  dsimp only
  have hmain : ∃ u : TangentSpace 𝓘(ℂ, Fin n → ℂ) y,
      mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) (Point.map j) y u =
        (show TangentSpace 𝓘(ℂ, Fin m → ℂ) (Point.map j y) from v) := by
    refine exists_tangent_of_ideal_differentials_eq_zero (X := Q) (Z := P) j m n y
      (show TangentSpace 𝓘(ℂ, Fin m → ℂ) (Point.map j y) from v) ?_
    · intro α hα
      obtain ⟨U, hU, q, rfl⟩ := TopCat.Presheaf.exists_germ_eq Q.left.presheaf α
      have hU' : y.underlying ∈ j.left ⁻¹ᵁ U := hU
      have hgerm : P.left.presheaf.germ (j.left ⁻¹ᵁ U) y.underlying hU'
          (j.left.app U q) = 0 := by
        rw [← Scheme.Hom.germ_stalkMap_apply (f := j.left) U y.underlying hU q]
        exact hα
      have hgerm0 : P.left.presheaf.germ (j.left ⁻¹ᵁ U) y.underlying hU'
          (0 : Γ(P.left, j.left ⁻¹ᵁ U)) = 0 := by
        simp
      obtain ⟨W, hyW, iW, i0, hres⟩ :=
        TopCat.Presheaf.germ_eq P.left.presheaf y.underlying hU' hU'
          (j.left.app U q) (0 : Γ(P.left, j.left ⁻¹ᵁ U)) (hgerm.trans hgerm0.symm)
      have hres0 : P.left.presheaf.map iW.op (j.left.app U q) = 0 := by
        simpa using hres
      let C : Q.left.Opens := ⟨(j.left '' ((W : Set P.left)ᶜ))ᶜ,
        ((IsClosedImmersion.isClosedEmbedding j.left).isClosedMap _
          W.isOpen.isClosed_compl).isOpen_compl⟩
      let U' : Q.left.Opens := U ⊓ C
      have hmemC : (Point.map j y).underlying ∈ C := by
        change (Point.map j y).underlying ∉ j.left '' ((W : Set P.left)ᶜ)
        rintro ⟨z, hz, hzy⟩
        have hzy' : j.left z = j.left y.underlying := by
          simpa [Point.underlying_map] using hzy
        have hz_eq : z = y.underlying :=
          (IsClosedImmersion.isClosedEmbedding j.left).isEmbedding.injective hzy'
        rw [hz_eq] at hz
        exact hz hyW
      have hUy'_map : (Point.map j y).underlying ∈ U' := ⟨hU, hmemC⟩
      have hUy' : (Point.continuousMap j y).underlying ∈ U' := hUy'_map
      have hU'U : U' ≤ U := inf_le_left
      let q' : Γ(Q.left, U') := Q.left.presheaf.map (homOfLE hU'U).op q
      have hq'_germ : Q.left.presheaf.germ U' (Point.map j y).underlying hUy'_map q' =
          Q.left.presheaf.germ U (Point.map j y).underlying hU q := by
        change Q.left.presheaf.germ U' (Point.map j y).underlying hUy'_map
            (Q.left.presheaf.map (homOfLE hU'U).op q) =
          Q.left.presheaf.germ U (Point.map j y).underlying hU q
        exact TopCat.Presheaf.germ_res_apply Q.left.presheaf (homOfLE hU'U)
          (Point.map j y).underlying hUy'_map q
      have hzero_eval : ∀ x : ComplexPoint P,
          (Point.continuousMap j x).underlying ∈ U' →
          Point.evaluate U' q' (Point.continuousMap j x) = 0 := by
        intro x hxU'0
        have hxU' : (Point.map j x).underlying ∈ U' := hxU'0
        have hxU : (Point.map j x).underlying ∈ U := hxU'.1
        have hxnotZ : (Point.map j x).underlying ∉ j.left '' ((W : Set P.left)ᶜ) := hxU'.2
        have hxW : x.underlying ∈ W := by
          by_contra hxW
          apply hxnotZ
          exact ⟨x.underlying, hxW, (Point.underlying_map j x).symm⟩
        have h1 : Point.evaluate U q (Point.map j x) = 0 := by
          rw [Point.evaluate_map j U q x]
          rw [Point.evaluate_res iW.le (j.left.app U q) x (show x ∈ Point.overOpen W from hxW)]
          have hrestrict : P.left.presheaf.map (homOfLE iW.le).op (j.left.app U q) = 0 := by
            have hle_eq : (homOfLE iW.le : W ⟶ j.left ⁻¹ᵁ U) = iW := Subsingleton.elim _ _
            rw [hle_eq]
            exact hres0
          rw [hrestrict]
          rw [HodgeAtoms.evaluate_of_mem W 0 x hxW]
          simp
        have h2 : Point.evaluate U q (Point.map j x) =
            Point.evaluate U' q' (Point.map j x) := by
          exact Point.evaluate_res hU'U q (Point.map j x) hxU'
        have h1' : Point.evaluate U' q' (Point.map j x) = 0 := by
          rw [← h2]
          exact h1
        exact h1'
      have hvU' := hv U' q' hUy' hzero_eval
      dsimp only at hvU'
      have hg : germDerivFun m (Point.map j y) v
          (Q.left.presheaf.germ U (Point.map j y).underlying hU q) = 0 := by
        rw [← HodgeAtoms.germDerivFun_eq m (Point.map j y) v
          (Q.left.presheaf.germ U (Point.map j y).underlying hU q) U' hUy'_map q' hq'_germ]
        exact hvU'
      exact hg
  obtain ⟨u, hu⟩ := hmain
  exact ⟨u, hu.symm⟩

end HodgeAtoms

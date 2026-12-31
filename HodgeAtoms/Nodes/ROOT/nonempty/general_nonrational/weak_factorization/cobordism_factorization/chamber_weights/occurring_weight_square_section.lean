module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_character_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.occurring_weight_section_over_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.summand_square_symmetric_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.veronese_square_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_over_base
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- An occurring character weight gives a degree-one section of doubled weight: on the projective
bundle of a linearized quasi-coherent sheaf `E` over a base with trivial rank-one torus action,
if `b` is a character weight of `E` occurring at a point `pt`, then for every affine open `W`
and every point of the chart over `W` of the relative Proj of `Sym (Sym² E)` equal to the image
of `pt` under the quadratic Veronese embedding, some section of `Sym² E` over `W` of rank-one
character weight `2 * b` for the induced linearization lies, in degree one, outside the
homogeneous prime of that chart point. -/
@[blueprint "occurring_weight_square_section"]
theorem occurringWeight_square_section {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    [SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) :
    let D₀ : QuasicoherentSheaf X := ⟨E, inferInstance⟩
    let D₂ : QuasicoherentSheaf X :=
      ⟨(SheafOfModules.symmetricPower X.sheaf 2).obj E, inferInstance⟩
    let A := ((gradedSymmetricAlgebra X).obj D₂).obj
    ∀ (pt : E.projectiveBundle) (b : ℤ), b ∈ occurringCharacterWeights p E L haq Wd pt →
    ∀ (W : X.AffineZariskiSite) (z : Proj (A.gradedSectionsGrading W.toOpens)),
      A.relativeProjCover.f W z =
          (Stack.projectiveBundleIsoRelativeProj D₂).hom (quadraticVeroneseMap D₀ pt) →
      ∃ u ∈ symmetricCoordinateWeight p D₂ (sym2Linearization p E L) W.toOpens 1
          (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ (2 * b)),
        DirectSum.of (fun n ↦ Γ(A.X n, W.toOpens)) 1 u ∉ z.asHomogeneousIdeal.toIdeal := by
  intro D₀ D₂ A pt b hb W z hz
  -- The base point of `pt` lies in `W`: the relative Proj chart over `W` maps to `W`.
  have hπ : E.projectiveBundleπ pt ∈ W.toOpens := by
    have hmem : A.relativeProjToBase (A.relativeProjCover.f W z) ∈ W.toOpens := by
      have hpoint : A.relativeProjToBase (A.relativeProjCover.f W z) =
          W.property.fromSpec
            (Proj.toSpecCoeff (A.gradedSectionsGrading W.toOpens) z) := by
        have h := A.relativeProjCover_f_relativeProjToBase W
        exact congrFun (congrArg (fun f => f.base) h) z
      rw [hpoint]
      exact ((W.property.isoSpec.inv)
        (Proj.toSpecCoeff (A.gradedSectionsGrading W.toOpens) z)).2
    have h2 := congrArg (fun f => f (quadraticVeroneseMap D₀ pt))
      (Stack.projectiveBundleIsoRelativeProj_toBase D₂)
    simp only [Scheme.Hom.comp_apply] at h2
    have h3 := congrArg (fun f => f pt) (quadraticVeroneseMap_overBase D₀)
    simp only [Scheme.Hom.comp_apply] at h3
    rw [hz] at hmem
    rw [h2, h3] at hmem
    exact hmem
  -- Hence `pt` has a chart point over `W`.
  obtain ⟨qW, hqW⟩ : ∃ qW : affineProjectiveBundle Γ(X, W.toOpens) Γ(E, W.toOpens),
      (projectiveBundleGluingData E).cover.f ⟨W.toOpens, W.property⟩ qW = pt := by
    have hmem : pt ∈ Set.range (colimit.ι (projectiveBundleGluingData E).functor
        ⟨W.toOpens, W.property⟩) := by
      rw [← (projectiveBundleGluingData E).preimage_toBase_eq_range_ι
        ⟨W.toOpens, W.property⟩]
      exact ⟨⟨E.projectiveBundleπ pt, hπ⟩, rfl⟩
    obtain ⟨qW, hqW⟩ := hmem
    refine ⟨qW, ?_⟩
    have hcov := (projectiveBundleGluingData E).cover_f ⟨W.toOpens, W.property⟩
    rw [hcov]
    exact hqW
  obtain ⟨t, ht⟩ := occurringWeightSection_overChart p E L haq Wd pt b hb W qW hqW
  obtain ⟨σ, u, hσ, hu, hweight⟩ := summandSquare_symmetricWeight p E L haq Wd b W t
  exact ⟨u, hweight, veroneseSquare_nonvanishing p E pt W z hz qW hqW _ ht σ u hσ hu⟩

end HodgeAtoms

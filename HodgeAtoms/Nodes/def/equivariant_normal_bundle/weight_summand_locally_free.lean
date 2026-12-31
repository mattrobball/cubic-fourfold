module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.Modules.Sections

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- The weight summands of a finite locally free sheaf with a linearization for a trivial action
of the rank-one split torus are finite locally free. -/
@[blueprint "character_weight_summand_locally_free"]
theorem characterWeightSummand_locallyFree {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules)
    (hE : Scheme.Modules.isFiniteLocallyFree X E)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (b : ℤ) :
    Scheme.Modules.isFiniteLocallyFree X (D.summand b).toSheafOfModules := by
  let M : X.Modules := (D.summand b).toSheafOfModules
  let incl : M ⟶ E := (D.summand b).ι
  let proj : E ⟶ M := D.projection b
  have hsplit : incl ≫ proj = 𝟙 M := D.inclusion_projection b
  letI : E.IsQuasicoherent := E.isQuasicoherent_of_isFiniteLocallyFree hE
  letI : Mono incl := mono_of_mono_fac hsplit
  letI : Epi proj := epi_of_epi_fac hsplit
  letI : StrongEpi proj := strongEpi_of_epi proj
  let e : M ≅ Limits.image (proj ≫ incl) := Limits.image.isoStrongEpiMono proj incl rfl
  letI : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm inferInstance
  refine (M.isFiniteLocallyFree_iff_forall_isAffineOpen).2 fun U hU => ?_
  obtain ⟨hf, hp⟩ := (E.isFiniteLocallyFree_iff_forall_isAffineOpen.mp hE) U hU
  letI := hf
  letI := hp
  have hU_split : (proj.appₗ U).comp (incl.appₗ U) = LinearMap.id := by
    rw [← Scheme.Modules.Hom.appₗ_comp, hsplit, Scheme.Modules.Hom.appₗ_id]
  have hsurj : Function.Surjective (proj.appₗ U) := by
    intro x
    exact ⟨incl.appₗ U x, DFunLike.congr_fun hU_split x⟩
  exact ⟨Module.Finite.of_surjective (proj.appₗ U) hsurj,
    Module.Projective.of_split (incl.appₗ U) (proj.appₗ U) hU_split⟩

end HodgeAtoms

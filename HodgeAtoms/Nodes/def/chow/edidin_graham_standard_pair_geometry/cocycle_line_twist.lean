module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_line
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.block_map
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_sections
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.AlgebraicGeometry.Morphisms.Flat

public section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R κ : Type u} [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule κ R
local notation "𝒯" => Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule κ R) 1
local notation "coord" => Proj.polynomialCoordinateSection (R := R) (I := κ)

/-- A morphism to projective space with a trivialisation of the pulled-back twisting sheaf has
the images of the coordinates as homogeneous coordinates. -/
private theorem isBlockMap_of_pullback_unit {X : Scheme.{u}} (c : R →+* Γ(X, ⊤))
    (s : κ → Γ(X, ⊤)) (g : X ⟶ Proj 𝒜)
    (hg : g ≫ Proj.toSpecCoeff 𝒜 = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))
    (L : InvertibleSheaf X) (hL : L.obj = _root_.SheafOfModules.unit X.ringCatSheaf)
    (σ : κ → Γ(L.obj, ⊤)) (hσ : ∀ j, HEq (σ j) (s j))
    (e : (Scheme.Modules.pullback g).obj 𝒯 ≅ L.obj)
    (he : ∀ j, e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ j)) = σ j) :
    IsBlockMap c s g := by
  rw [L.eq_projectiveMap_of_pullback σ c g hg e he]
  exact isBlockMap_projectiveMap_unit c L hL s σ hσ _

/-- Sections of a line bundle that become the functions `h` on a cover vanish, on the cover,
where the functions `h` do. -/
private theorem preimage_nonvanishingLocus_of_lineCoord {X P : Scheme.{u}} (π : P ⟶ X)
    (L : InvertibleSheaf X) (triv : (Scheme.Modules.pullback π).obj L.obj ≅ 𝟙_ P.Modules)
    (s : Γ(L.obj, ⊤)) (h : Γ(P, ⊤)) (hs : lineCoord triv ⊤ ⊤ π.preimage_top.ge s = h) :
    π ⁻¹ᵁ L.obj.nonvanishingLocus s = P.basicOpen h := by
  have : SheafOfModules.isInvertible P (𝟙_ P.Modules) :=
    inferInstanceAs (SheafOfModules.isInvertible P (_root_.SheafOfModules.unit P.ringCatSheaf))
  subst hs
  rw [lineCoord_def]
  refine Eq.trans ?_ (Scheme.Modules.nonvanishingLocus_unit
    (X := P) (U := ⊤) (triv.hom.app ⊤ (π.pullbackSectionsLE L.obj ⊤ ⊤ π.preimage_top.ge s)))
  refine Eq.trans ?_ (Scheme.Modules.nonvanishingLocus_hom_app triv
    (π.pullbackSectionsLE L.obj ⊤ ⊤ π.preimage_top.ge s)).symm
  rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]

/-- The line bundle glued from a cocycle on a faithfully flat affine cover is the pullback of the
twisting sheaf along a morphism to projective space, when the homogeneous coordinates of that
morphism on the cover transform by the cocycle. -/
theorem cocycleLine_iso_twistingSheaf {X P : Scheme.{u}} (π : P ⟶ X) [IsAffineHom π] [Flat π]
    [Surjective π] {c : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P), f₁ ≫ π = f₂ ≫ π → Γ(Y, ⊤)ˣ}
    (D : CocycleLine π c) (r : R →+* Γ(X, ⊤)) (h : κ → Γ(P, ⊤))
    (hh : ∀ (j : κ) {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P) (e : f₁ ≫ π = f₂ ≫ π),
      f₂.appTop.hom (h j) = (c f₁ f₂ e).val * f₁.appTop.hom (h j))
    (hcov : ⨆ j, P.basicOpen (h j) = ⊤) (g : X ⟶ Proj 𝒜)
    (hg : IsBlockMap (π.appTop.hom.comp r) h (π ≫ g)) :
    Nonempty (D.line.obj ≅ (Scheme.Modules.pullback g).obj 𝒯) := by
  have : Epi π := Flat.epi_of_flat_of_surjective π
  let L : InvertibleSheaf X :=
    ⟨D.line.obj, (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one D.line).mpr D.rank⟩
  let s : κ → Γ(L.obj, ⊤) := fun j => (existsUnique_lineCoord D (h j) (hh j)).choose
  have hs : ∀ j, lineCoord D.triv ⊤ ⊤ π.preimage_top.ge (s j) = h j := fun j =>
    (existsUnique_lineCoord D (h j) (hh j)).choose_spec.1
  have hpre : ∀ j, π ⁻¹ᵁ L.obj.nonvanishingLocus (s j) = P.basicOpen (h j) := fun j =>
    preimage_nonvanishingLocus_of_lineCoord π L D.triv (s j) (h j) (hs j)
  have hcover : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨p, rfl⟩ := π.surjective x
    have hp : p ∈ ⨆ j, P.basicOpen (h j) := by
      rw [hcov]; exact TopologicalSpace.Opens.mem_top p
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    rw [← hpre j] at hj
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩
  suffices hgg : g = L.projectiveMap s r hcover by
    rw [hgg]
    exact ⟨(L.projectiveMapPullbackTwistingSheafIso s r hcover).symm⟩
  rw [← cancel_epi π]
  refine hg.unique hcov ?_
  let q := L.projectiveMap s r hcover
  obtain ⟨e, he⟩ := q.exists_pullbackIso_comp_of_pullback 𝒯 ⊤ π ⊤ q.preimage_top.ge
    (L.projectiveMapPullbackTwistingSheafIso s r hcover) (coord ⊤) s
    (fun i => by
      rw [Scheme.Hom.pullbackSectionsLE_top]
      exact L.projectiveMapPullbackTwistingSheafIso_hom_coordinate_top s r hcover i)
    π.preimage_top.ge
  let L₀ : InvertibleSheaf P := ⟨_root_.SheafOfModules.unit P.ringCatSheaf, inferInstance⟩
  refine isBlockMap_of_pullback_unit (π.appTop.hom.comp r) h (π ≫ q) ?_ L₀ rfl
    (fun j => h j) (fun _ => HEq.rfl) (e ≪≫ D.triv) (fun j => ?_)
  · rw [Category.assoc, L.projectiveMap_toSpecCoeff, Scheme.toSpecΓ_naturality_assoc,
      ← Spec.map_comp]
    rfl
  · have h1 := he j
    have h2 := hs j
    rw [lineCoord_def] at h2
    exact (congrArg (D.triv.hom.app ⊤) h1).trans h2

end HodgeAtoms.Stack

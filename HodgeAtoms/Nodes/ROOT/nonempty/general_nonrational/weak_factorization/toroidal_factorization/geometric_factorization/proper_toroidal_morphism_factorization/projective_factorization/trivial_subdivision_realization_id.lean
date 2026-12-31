module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Convex.Cone.Face.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.orthant_subdivision

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The identity morphism of a complete nonsingular variety over `ℂ` realizes the trivial
subdivision of the boundary cone complex of a nonsingular toroidal embedding without
self-intersection, given the component-identifying charts. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.trivial_subdivision_realization_id"]
theorem realizesSubdivision_trivial_id
    {W : Over 𝐒}
    [IsIntegral W.left] [IsProper W.hom] [Smooth W.hom]
    (U : W.left.Opens)
    (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    (hns : IsNonsingularToroidalEmbedding W U)
    (hcomp : ∀ r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
      Smooth (reducedClosedSubschemeι
        ⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W.hom))
    (hchart : ∀ p : W.left, IsClosed ({p} : Set W.left) →
      ∀ c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell,
      p ∈ toroidalBoundaryComplex.carrier c →
      haveI : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
      letI : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
      ∃ (η : ToroidalChartAtPoint W U p) (m : ℕ)
        (_ : topologicalKrullDim W.left = (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ))
        (e : η.chart.X.X ≅
          𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X),
        (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
          ∀ r, (e.hom ≫ fst _ _).left y ∉
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
        (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
          (e.hom ≫ fst _ _).left (η.chart.eta x) ∈
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
          η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1))
    (Γ : (ConeComplex.mk _ hK).Subdivision)
    (hTriv : ∀ c, (Γ.fan c).cones =
      {σ | σ.IsFaceOf (PointedCone.positive ℝ ((ConeComplex.mk _ hK).rays c → ℝ))}) :
    RealizesSubdivision W W U hK Γ (𝟙 W) := by
  haveI : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
  refine ⟨hns, hcomp, ?_, ?_, ?_, ?_⟩
  · exact inferInstanceAs (IsProper (𝟙 W.left))
  · refine ⟨⟨⊤, by simp, ⊤, by simp, Iso.refl _⟩, ?_, ?_⟩
    · show (Iso.refl ((⊤ : W.left.Opens).toScheme)).hom ≫ (⊤ : W.left.Opens).ι ≫ W.hom =
        (⊤ : W.left.Opens).ι ≫ W.hom
      simp
    · rfl
  · have hrestr : ((𝟙 W.left) ∣_ U) = 𝟙 U.toScheme := morphismRestrict_id U
    show IsIso ((𝟙 W.left) ∣_ U)
    rw [hrestr]
    exact ⟨⟨𝟙 _, Category.comp_id _, Category.id_comp _⟩⟩
  · intro p hp c hc
    letI : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
    obtain ⟨η, m, hdim, e, h1, h2⟩ := hchart p hp c hc
    refine ⟨η, m, hdim, e, h1, h2, ⟨?_⟩⟩
    set α := ((𝟙 W : W ⟶ W).left) ∣_ η.chart.V with hαdef
    set β := pullback.fst (η.chart.eta ≫ e.hom.left)
      (Γ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left with hβdef
    have hiso := isIso_toricMap_of_cones_eq Γ c (hTriv c)
    haveI : IsIso (Γ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X) := inferInstance
    haveI : IsIso (Γ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left :=
      Functor.map_isIso (Over.forget 𝐒) (Γ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X)
    haveI : IsIso β := by
      rw [hβdef]
      infer_instance
    haveI : IsIso α := by
      rw [hαdef]
      have hrestr : ((𝟙 W.left) ∣_ η.chart.V) = 𝟙 η.chart.V.toScheme :=
        morphismRestrict_id _
      show IsIso ((𝟙 W.left) ∣_ η.chart.V)
      rw [hrestr]
      exact ⟨⟨𝟙 _, Category.comp_id _, Category.id_comp _⟩⟩
    refine Over.isoMk (asIso α ≪≫ (asIso β).symm) ?_
    calc ((asIso α ≪≫ (asIso β).symm).hom) ≫ β
        = α ≫ ((asIso β).inv ≫ β) := Category.assoc _ _ _
      _ = α ≫ 𝟙 _ := congrArg (fun k => α ≫ k) (Iso.inv_hom_id _)
      _ = α := Category.comp_id _

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Scheme
public import TauCeti.CategoryTheory.Monoidal.Cartesian.ComapRegular
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverFieldProperties.OpenImage
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Topology.LocallyClosed

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A dominant homomorphism of group schemes locally of finite type over a field is
surjective on underlying schemes: its image is a locally closed subgroup, hence open when
dense, and an open subgroup scheme is also closed. -/
theorem groupSchemeHom_surjective_of_isDominant {k : Type u} [Field k]
    {G H : Grp (Over (Spec (.of k)))}
    [LocallyOfFiniteType G.X.hom] [CompactSpace G.X.left]
    [LocallyOfFiniteType H.X.hom] [CompactSpace H.X.left]
    (φ : G ⟶ H) (hφ : IsDominant φ.hom.hom.left) :
    Surjective φ.hom.hom.left := by
  letI : ModObj G.X H.X := (Mod.comapRegular φ.hom.hom).mod
  have hloc : IsLocallyClosed (Set.range φ.hom.hom.left) := by
    have h := TauCeti.SchemeAction.isLocallyClosed_range_orbitMap G.X
      (1 : 𝟙_ (Over (Spec (.of k))) ⟶ H.X)
    rwa [TauCeti.orbitMap_one_comapRegular φ.hom.hom] at h
  have hopen : IsOpen (Set.range φ.hom.hom.left) := by
    obtain ⟨U, Z, hU, hZ, hEq⟩ := hloc
    have hsub : Set.range φ.hom.hom.left ⊆ Z := by
      rw [hEq]
      exact Set.inter_subset_right
    have hZuniv : Z = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      have hx : x ∈ closure (Set.range φ.hom.hom.left) := by
        rw [hφ.denseRange.closure_range]
        exact Set.mem_univ x
      have hx' : x ∈ closure Z := closure_mono hsub hx
      rwa [hZ.closure_eq] at hx'
    rw [hEq, hZuniv, Set.inter_univ]
    exact hU
  have hclosed : IsClosed (Set.range φ.hom.hom.left) :=
    Stacks.AlgebraicGeometry.isClosed_range_of_isOpen φ hopen
  haveI : IsDominant φ.hom.hom.left := hφ
  exact AlgebraicGeometry.surjective_of_isDominant_of_isClosed_range φ.hom.hom.left hclosed

end HodgeAtoms

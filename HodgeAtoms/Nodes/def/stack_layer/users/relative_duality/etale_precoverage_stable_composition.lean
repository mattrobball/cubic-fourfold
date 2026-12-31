module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The étale precoverage on the small étale site of X is stable under composition: the composite
of two étale jointly surjective families is again étale and jointly surjective. -/
@[blueprint "etale_precoverage_stable_composition"]
theorem etalePrecoverage_stableComposition (X : SchPseudofunctor.{u}) :
    (etalePrecoverage X).IsStableUnderComposition := by
  refine ⟨fun {ι} {S} {U} f hf {σ} {V} g hg => ?_⟩
  obtain ⟨hethf, hsurhf⟩ := hf
  constructor
  · -- each composite arrow is étale: composition of étale morphisms of algebraic spaces
    rintro W h ⟨p⟩
    refine isEtaleSpaceHom_comp _ _ ?_ (hethf _ (Presieve.ofArrows.mk p.fst))
    exact (hg p.fst).1 (g p.fst p.snd) (Presieve.ofArrows.mk p.snd)
  · -- joint surjectivity: lift a point of S along f, then along g
    intro x
    obtain ⟨W, h, hh, y, hy⟩ := hsurhf x
    obtain ⟨i⟩ := hh
    obtain ⟨W', h', hh', z, hz⟩ := (hg i).2 y
    obtain ⟨j⟩ := hh'
    refine ⟨V i j, g i j ≫ f i,
      Presieve.ofArrows.mk (i := (⟨i, j⟩ : Σ _i, σ _i)), z, ?_⟩
    have hcomp : Points.map (EtaleSiteHom.φ (g i j ≫ f i)).hom z =
        Points.map (EtaleSiteHom.φ (f i)).hom (Points.map (EtaleSiteHom.φ (g i j)).hom z) :=
      pointsMap_comp (EtaleSiteHom.φ (g i j)).hom (EtaleSiteHom.φ (f i)).hom z
    rw [hcomp, hz, hy]

end HodgeAtoms.Stack

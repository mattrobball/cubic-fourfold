module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance.AffineEtaleDescentStep

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- An étale scheme over the closed subscheme lifts to an étale scheme over the ambient scheme,
with Cartesian comparison square. -/
@[blueprint "etale_nilpotent_thickening_object_lift"]
theorem exists_etale_nilpotent_thickening_object_lift
    {X₀ X : Scheme} (j : X₀ ⟶ X) [IsClosedImmersion j]
    (h_nilpotent : IsNilpotent (Scheme.Hom.ker j)) (V : X₀.Etale) :
    ∃ (W : X.Etale) (c : V.left ⟶ W.left), IsPullback c V.hom W.hom j := by
  haveI : TauCeti.AlgebraicGeometry.IsThickening j :=
    TauCeti.AlgebraicGeometry.isThickening_of_isNilpotent_ker j h_nilpotent
  let F : X.Etale ⥤ X₀.Etale :=
    MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme) ⊤ j
  have hEq : F.IsEquivalence :=
    Stacks.Etale.isEquivalence_etalePullback_of_integral_universallyInjective_surjective j
  haveI := hEq
  obtain ⟨W, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage F V
  -- The underlying scheme isomorphism between `V` and the pullback of `W` along `j`.
  let i : V.left ≅ Limits.pullback W.hom j :=
    { hom := e.symm.hom.left
      inv := e.hom.left
      hom_inv_id := congrArg (fun (f : V ⟶ V) => f.left) (Iso.inv_hom_id e)
      inv_hom_id := congrArg (fun (f : F.obj W ⟶ F.obj W) => f.left) (Iso.hom_inv_id e) }
  have hw2 : i.hom ≫ Limits.pullback.snd W.hom j = V.hom :=
    MorphismProperty.Over.w e.symm.hom
  refine ⟨W, i.hom ≫ Limits.pullback.fst W.hom j, ?_⟩
  refine IsPullback.of_iso_pullback ?_ i rfl hw2
  refine ⟨?_⟩
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hw2]

end HodgeAtoms

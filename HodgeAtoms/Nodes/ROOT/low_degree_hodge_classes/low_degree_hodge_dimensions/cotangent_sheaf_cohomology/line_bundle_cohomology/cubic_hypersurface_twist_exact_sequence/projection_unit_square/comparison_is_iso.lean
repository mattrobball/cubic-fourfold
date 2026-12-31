module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

universe u

/-- The canonical adjunction comparison map in the projection formula for a finite locally free
sheaf is an isomorphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.projection_unit_square.comparison_is_iso"]
theorem tensorPushforwardUnit_comparison_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : Y.Modules) [E.IsLocallyFree] [E.IsFiniteType] :
    let F : X.Modules ⥤ Y.Modules := Scheme.Modules.pushforward f
    let A : X.Modules := (Scheme.Modules.pullback f).obj E
    let η : E ⟶ F.obj A := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E
    IsIso
      (η ▷ F.obj (𝟙_ X.Modules) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward f) A (𝟙_ X.Modules) ≫
        F.map (ρ_ A).hom) := by
  obtain ⟨q, hq, hqfin⟩ :=
    SheafOfModules.IsLocallyFree.exists_isLocallyFreeData_isFiniteType E
  have hE : (Scheme.Modules.isFiniteLocallyFree Y) E :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType E).2
      ⟨q, hq, hqfin⟩
  let E' : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y := ⟨E, hE⟩
  dsimp only
  rw [← Category.assoc, ← Scheme.Hom.tensorPushforwardHom_def]
  have : IsIso (f.tensorPushforwardHom E'.obj (𝟙_ X.Modules)) :=
    f.isIso_tensorPushforwardHom E' (𝟙_ X.Modules)
  infer_instance

end HodgeAtoms

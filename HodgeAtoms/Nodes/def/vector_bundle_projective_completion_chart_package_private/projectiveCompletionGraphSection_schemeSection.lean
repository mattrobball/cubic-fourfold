module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveBundle__trivialDual_isIso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The section of `P(F^∨) ⟶ T` determined by an epimorphism `q : F^∨ ⟶ 𝒪_T^∨` is a section
of the projection: composing it with `π` gives the identity. -/
@[blueprint "projectiveCompletionGraphSection_schemeSection"]
theorem projectiveCompletionGraphSection_schemeSection {T : Scheme.{u}}
    (F : FiniteLocallyFreeSheaf T)
    (q : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent F).obj ⟶
      (dualQuasicoherent
        ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))).obj)
    (hq : Epi q) :
    let ODual := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    let D := dualQuasicoherent F
    let πD := @Scheme.Modules.projectiveBundleπ T D.obj D.property
    let s : T ⟶ Scheme.Modules.projectiveBundle D.obj :=
      @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T ODual.obj ODual.property)
        (projectiveBundleπ_trivialDual_isIso T) ≫
        @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
          D.obj ODual.obj D.property ODual.property q hq
    s ≫ πD = 𝟙 T := by
  dsimp only
  have hψepi : Epi ((Scheme.Modules.pullbackId T).inv.app (dualQuasicoherent F).obj ≫ q) := by
    have h1 : Epi ((Scheme.Modules.pullbackId T).inv.app (dualQuasicoherent F).obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T).app
        (dualQuasicoherent F).obj))
    exact epi_comp' h1 hq
  have htrans := @projectiveBundleMap_relativeProjMap_transport T
    (dualQuasicoherent F)
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
      (InvertibleSheaf.trivial T)))
    q hq
  have htoD := projectiveBundleIsoRelativeProj_toBase (dualQuasicoherent F)
  have htoOD := projectiveBundleIsoRelativeProj_toBase
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
      (InvertibleSheaf.trivial T)))
  have hproj0 := @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi_projection
    T (dualQuasicoherent F)
    (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
      (InvertibleSheaf.trivial T)))
    ((Scheme.Modules.pullbackId T).inv.app (dualQuasicoherent F).obj ≫ q) hψepi
  have hmap : @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
        (dualQuasicoherent F).obj
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
          (InvertibleSheaf.trivial T))).obj
        (dualQuasicoherent F).property
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
          (InvertibleSheaf.trivial T))).property
        q hq ≫
        @Scheme.Modules.projectiveBundleπ T (dualQuasicoherent F).obj
          (dualQuasicoherent F).property =
      @Scheme.Modules.projectiveBundleπ T
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
          (InvertibleSheaf.trivial T))).obj
        (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
          (InvertibleSheaf.trivial T))).property := by
    refine Eq.trans ?_ htoOD
    refine Eq.trans (congrArg (_ ≫ ·) htoD.symm) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ _) htrans.symm) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (_ ≫ ·)
      (congrArg (_ ≫ ·)
        (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection_def
          T (dualQuasicoherent F).obj).symm)) ?_
    refine Eq.trans (congrArg (_ ≫ ·) hproj0) ?_
    exact congrArg (_ ≫ ·)
      (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection_def
        T (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
          (InvertibleSheaf.trivial T))).obj)
  rw [Category.assoc, hmap]
  exact @IsIso.inv_hom_id _ _ _ _
    (@Scheme.Modules.projectiveBundleπ T
      (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
        (InvertibleSheaf.trivial T))).obj
      (dualQuasicoherent ((InvertibleSheaf.toFiniteLocallyFree T).obj
        (InvertibleSheaf.trivial T))).property)
    (projectiveBundleπ_trivialDual_isIso T)

end HodgeAtoms.Stack

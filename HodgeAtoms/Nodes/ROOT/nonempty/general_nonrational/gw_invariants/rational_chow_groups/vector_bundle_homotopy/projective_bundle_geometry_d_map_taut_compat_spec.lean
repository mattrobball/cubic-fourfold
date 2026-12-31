module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat_hq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat_generic

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

section TautologicalCompatibility

/-- Tautological inclusion compatibility over `𝟙 T`, from the module-level compatibility of the
`O(1)` quotients, with all schemes, maps, line bundles and module morphisms free. -/
theorem schemeTautInclCompat_of_spec {T S S' : Scheme.{u}}
    (E E' : FiniteLocallyFreeSheaf T) (θ : E' ⟶ E)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (O1 L : InvertibleSheaf S) (O1' L' : InvertibleSheaf S')
    (h1eq : (InvertibleSheaf.toFiniteLocallyFree _).obj L =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj O1).dual)
    (h2eq : (InvertibleSheaf.toFiniteLocallyFree _).obj L' =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj O1').dual)
    (i : (InvertibleSheaf.pullback f).obj O1 ≅ O1')
    (M M' : T.Modules) (hM : E.dual.obj = M) (hM' : E'.dual.obj = M')
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj M ⟶ M')
    (q : (Scheme.Modules.pullback π).obj M ⟶ O1.obj)
    (q' : (Scheme.Modules.pullback π').obj M' ⟶ O1'.obj)
    (hspec :
      let g := f
      let p := π
      let p' := π'
      let hsq' : g ≫ p = p' ≫ 𝟙 T := hsq
      (Scheme.Modules.pullbackComp p' (𝟙 T)).hom.app M ≫
        (Scheme.Modules.pullbackCongr hsq'.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp g p).inv.app M ≫
        (Scheme.Modules.pullback g).map q ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj g O1).symm ≫ i.hom.hom =
      (Scheme.Modules.pullback p').map φ ≫ q')
    (hψ : ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual ≫
        FiniteLocallyFreeSheaf.dualFunctor.map θ.op :
        (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual ⟶ E'.dual).hom =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).trans
        (congrArg (Scheme.Modules.pullback (𝟙 T)).obj hM)) ≫ φ ≫ eqToHom hM'.symm)
    (s : (Scheme.Modules.pullback π).obj E.dual.obj ⟶ O1.obj)
    (hs : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ s =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual).trans
        (congrArg (Scheme.Modules.pullback π).obj hM)) ≫ q)
    (s' : (Scheme.Modules.pullback π').obj E'.dual.obj ⟶ O1'.obj)
    (hs' : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual) ≫ s' =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual).trans
        (congrArg (Scheme.Modules.pullback π').obj hM')) ≫ q')
    (eLine : (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj L')
    (heLine : ∀ h3 : (FiniteLocallyFreeSheaf.pullback f).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj O1) =
        (InvertibleSheaf.toFiniteLocallyFree _).obj ((InvertibleSheaf.pullback f).obj O1),
      eLine = (FiniteLocallyFreeSheaf.pullback f).mapIso (eqToIso h1eq) ≪≫
        FiniteLocallyFreeSheaf.pullbackDualIso f ((InvertibleSheaf.toFiniteLocallyFree _).obj O1) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso i).op).symm ≪≫
        (eqToIso h2eq).symm)
    (t : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (ht : (show ((InvertibleSheaf.toFiniteLocallyFree _).obj L) ⟶
          (FiniteLocallyFreeSheaf.pullback π).obj E from
        (eqToIso (show (InvertibleSheaf.toFiniteLocallyFree _).obj L =
            FiniteLocallyFreeSheaf.dualFunctor.obj
              (Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1)) from h1eq)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1))
          (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π).obj E.dual))
          (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫
            s)).op ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).op).symm.hom ≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) = t)
    (t' : L'.obj ⟶ (Scheme.Modules.pullback π').obj E'.obj)
    (ht' : (show ((InvertibleSheaf.toFiniteLocallyFree _).obj L') ⟶
          (FiniteLocallyFreeSheaf.pullback π').obj E' from
        (eqToIso (show (InvertibleSheaf.toFiniteLocallyFree _).obj L' =
            FiniteLocallyFreeSheaf.dualFunctor.obj
              (Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1')) from h2eq)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1'))
          (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π').obj E'.dual))
          (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual) ≫
            s')).op ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso π' E').op).symm.hom ≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π').obj E')).inv).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E') = t') :
    eLine.inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L)) ≫
      (Scheme.Modules.pullback f).map t ≫
      (Scheme.Modules.pullbackComp f π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app E.obj ≫
      (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app E.obj ≫
      (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app E.obj) =
    t' ≫ (Scheme.Modules.pullback π').map θ.hom := by
  have h3 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj O1) =
      (InvertibleSheaf.toFiniteLocallyFree _).obj ((InvertibleSheaf.pullback f).obj O1) := by
    apply ObjectProperty.FullSubcategory.ext
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (InvertibleSheaf.pullback_obj_obj f O1).symm
  have hq := schemeTautQuotientCompat_id f π π' hsq E.dual E'.dual O1 O1' i M M' hM hM' φ q q'
    hspec _ hψ s hs s' hs' h3
  exact schemeTautInclCompat_generic E E' θ f π π' hsq O1 L O1' L' h1eq h2eq i h3
    (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ s))
    (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual) ≫ s'))
    eLine (heLine h3) hq t ht t' ht'

end TautologicalCompatibility

end HodgeAtoms.Stack

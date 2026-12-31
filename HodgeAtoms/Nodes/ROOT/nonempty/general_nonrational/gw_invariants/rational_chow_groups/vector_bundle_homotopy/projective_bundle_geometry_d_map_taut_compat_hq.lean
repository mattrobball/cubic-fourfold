module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_trans_coherence

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

section TautologicalCompatibility

/-- The underlying morphism of an `eqToHom` of finite locally free sheaves is the `eqToHom` of
the underlying modules. -/
private theorem eqToHom_hom_congrArg {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z}
    (h : A = B) :
    (eqToHom h).hom = eqToHom (congrArg (fun W : FiniteLocallyFreeSheaf Z => W.obj) h) := by
  subst h
  rfl

/-- The underlying module morphism of the pullback congruence of finite locally free sheaves. -/
private theorem pullbackCongr_hom_hom_cast {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (A : FiniteLocallyFreeSheaf Y) :
    (finiteLocallyFreePullbackCongr h A).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f A) ≫
        (Scheme.Modules.pullbackCongr h).hom.app A.obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g A).symm := by
  rw [finiteLocallyFreePullbackCongr_eq_eqToIso]
  subst h
  simp [Scheme.Modules.pullbackCongr]

/-- The underlying module morphism of an isomorphism of pulled-back line bundles regarded as
finite locally free sheaves. -/
private theorem quotientCompat_id_line {X Y : Scheme.{u}} (f : X ⟶ Y) (L : InvertibleSheaf Y)
    (M : InvertibleSheaf X) (i : (InvertibleSheaf.pullback f).obj L ≅ M)
    (h3 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L) =
      (InvertibleSheaf.toFiniteLocallyFree _).obj ((InvertibleSheaf.pullback f).obj L)) :
    (eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso i).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree _).obj L)) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f L).symm ≫ i.hom.hom := by
  change (eqToHom h3).hom ≫ i.hom.hom = _
  rw [eqToHom_hom_congrArg]
  exact (eqToHom_trans_assoc _ _ _).symm

/-- Quotient compatibility over `𝟙 T`, with all schemes, maps, line bundles and module
morphisms free: the compatibility `hspec` of module morphisms gives the compatibility of
morphisms of finite locally free sheaves. -/
theorem schemeTautQuotientCompat_id {T P P' : Scheme.{u}} (f : P' ⟶ P) (p : P ⟶ T)
    (p' : P' ⟶ T) (hsq : f ≫ p = p' ≫ 𝟙 T) (A A' : FiniteLocallyFreeSheaf T)
    (L : InvertibleSheaf P) (L' : InvertibleSheaf P')
    (i : (InvertibleSheaf.pullback f).obj L ≅ L')
    (M M' : T.Modules) (hM : A.obj = M) (hM' : A'.obj = M')
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj M ⟶ M')
    (q : (Scheme.Modules.pullback p).obj M ⟶ L.obj)
    (q' : (Scheme.Modules.pullback p').obj M' ⟶ L'.obj)
    (hspec :
      let g := f
      let π := p
      let π' := p'
      let hsq' : g ≫ π = π' ≫ 𝟙 T := hsq
      (Scheme.Modules.pullbackComp π' (𝟙 T)).hom.app M ≫
        (Scheme.Modules.pullbackCongr hsq'.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp g π).inv.app M ≫
        (Scheme.Modules.pullback g).map q ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj g L).symm ≫ i.hom.hom =
      (Scheme.Modules.pullback π').map φ ≫ q')
    (ψ : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj A ⟶ A')
    (hψ : ψ.hom = eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) A).trans
        (congrArg (Scheme.Modules.pullback (𝟙 T)).obj hM)) ≫ φ ≫ eqToHom hM'.symm)
    (s : (Scheme.Modules.pullback p).obj A.obj ⟶ L.obj)
    (hs : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p A) ≫ s =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj p A).trans
        (congrArg (Scheme.Modules.pullback p).obj hM)) ≫ q)
    (s' : (Scheme.Modules.pullback p').obj A'.obj ⟶ L'.obj)
    (hs' : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p' A') ≫ s' =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj p' A').trans
        (congrArg (Scheme.Modules.pullback p').obj hM')) ≫ q')
    (h3 : (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L) =
      (InvertibleSheaf.toFiniteLocallyFree _).obj ((InvertibleSheaf.pullback f).obj L)) :
    ((FiniteLocallyFreeSheaf.pullbackComp p' (𝟙 T)).app A ≪≫
        finiteLocallyFreePullbackCongr hsq.symm A ≪≫
        (FiniteLocallyFreeSheaf.pullbackComp f p).symm.app A).hom ≫
        (FiniteLocallyFreeSheaf.pullback f).map
          (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p A) ≫ s) :
            (FiniteLocallyFreeSheaf.pullback p).obj A ⟶
              (InvertibleSheaf.toFiniteLocallyFree _).obj L) ≫
        (eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso i).hom =
      (FiniteLocallyFreeSheaf.pullback p').map ψ ≫
        (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p' A') ≫ s') :
          (FiniteLocallyFreeSheaf.pullback p').obj A' ⟶
            (InvertibleSheaf.toFiniteLocallyFree _).obj L') := by
  subst hM hM'
  rw [eqToHom_refl, Category.comp_id] at hψ
  apply ObjectProperty.hom_ext
  simp only [Iso.app_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, pullbackCongr_hom_hom_cast,
    ObjectProperty.homMk_hom, hs, hs', hψ, quotientCompat_id_line f L L' i h3,
    Iso.trans_hom (FiniteLocallyFreeSheaf.pullbackComp p' (𝟙 T) |>.app A),
    Iso.trans_hom (finiteLocallyFreePullbackCongr hsq.symm A),
    Functor.map_comp, eqToHom_map, Functor.comp_obj, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom _ ≫ ·) hspec

end TautologicalCompatibility

end HodgeAtoms.Stack

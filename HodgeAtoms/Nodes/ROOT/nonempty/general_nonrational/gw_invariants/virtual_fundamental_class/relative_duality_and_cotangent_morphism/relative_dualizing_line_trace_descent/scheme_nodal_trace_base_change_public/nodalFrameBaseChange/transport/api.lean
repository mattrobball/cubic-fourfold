module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.pullbackSquareTransport.api

public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr)

namespace HodgeAtoms

universe u

/-- The inverse morphism of `pullbackSquareTransport`. -/
theorem pullbackSquareTransport_symm_hom {V' V C' C : Scheme.{u}} {k' : V' ⟶ C'} {g' : C' ⟶ C}
    {q : V' ⟶ V} {k : V ⟶ C} (e : k' ≫ g' = q ≫ k) {M : C.Modules} {M' : C'.Modules}
    (ν : (pullback g').obj M ≅ M') :
    (pullbackSquareTransport e ν).symm.hom =
      (pullbackCongr e).inv.app M ≫ (pullbackComp k' g').inv.app M ≫ (pullback k').map ν.hom := by
  rw [pullbackSquareTransport_eq]
  simp only [Iso.trans_symm, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_inv,
    Iso.symm_inv, Category.assoc]

/-- Naturality of the composite comparison `(pullbackComp q k).app _ ≪≫ (pullbackSquareTransport e _).symm`
with respect to a commutative square of module isomorphisms. -/
theorem pullbackSquareTransport_naturality {V' V C' C : Scheme.{u}} {k' : V' ⟶ C'} {g' : C' ⟶ C}
    {q : V' ⟶ V} {k : V ⟶ C} (e : k' ≫ g' = q ≫ k)
    {M N : C.Modules} {M' N' : C'.Modules}
    (α : M ≅ N) (α' : M' ≅ N')
    (ν : (pullback g').obj M ≅ M') (ν' : (pullback g').obj N ≅ N')
    (h : (pullback g').mapIso α ≪≫ ν' = ν ≪≫ α') :
    (pullback k').mapIso α' =
      ((pullbackComp q k).app M ≪≫ (pullbackSquareTransport e ν).symm).symm ≪≫
        (pullback q).mapIso ((pullback k).mapIso α) ≪≫
        ((pullbackComp q k).app N ≪≫ (pullbackSquareTransport e ν').symm) := by
  apply Iso.ext
  have hhom : (pullback g').map α.hom ≫ ν'.hom = ν.hom ≫ α'.hom := congrArg Iso.hom h
  have hmap : (pullback k').map ((pullback g').map α.hom) ≫ (pullback k').map ν'.hom =
      (pullback k').map ν.hom ≫ (pullback k').map α'.hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, hhom]
  have n1 := (pullbackComp q k).hom.naturality α.hom
  have n2 := (pullbackCongr e).inv.naturality α.hom
  have n3 := (pullbackComp k' g').inv.naturality α.hom
  simp only [Functor.comp_map] at n1 n2 n3
  simp only [Iso.trans_hom, Iso.trans_symm, Iso.symm_symm_eq, Functor.mapIso_hom,
    Iso.app_hom, Category.assoc]
  rw [pullbackSquareTransport_eq, pullbackSquareTransport_symm_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc]
  rw [reassoc_of% n1]
  rw [Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% n2]
  rw [Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% n3]
  rw [Iso.hom_inv_id_app_assoc]
  rw [hmap]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, (pullback k').map_id,
    Category.id_comp]

end HodgeAtoms

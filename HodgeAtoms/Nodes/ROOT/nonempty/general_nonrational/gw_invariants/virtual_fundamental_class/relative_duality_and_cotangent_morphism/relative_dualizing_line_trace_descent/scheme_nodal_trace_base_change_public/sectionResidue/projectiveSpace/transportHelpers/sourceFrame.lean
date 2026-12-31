module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.pullbackSquareTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.restrict.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.restrict.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Transporting the canonical structure-sheaf frame across a commutative square via the canonical
unit pullback isomorphism gives the canonical structure-sheaf frame of the new morphism. -/
theorem pullbackSquareTransport_structureSheafFrame
    {C C' : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (g' : C' ⟶ C)
    (q : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (k : Spec (CommRingCat.of B) ⟶ C)
    (k' : Spec (CommRingCat.of B') ⟶ C')
    (ek : k' ≫ g' = q ≫ k) :
    pullbackSquareTransport ek (pullbackObjUnitIso g') ≪≫
        lineFrameRestrict q k (structureSheafFrame k) =
      structureSheafFrame k' := by
  rw [lineFrameRestrict_structureSheafFrame, structureSheafFrame_eq, structureSheafFrame_eq,
    pullbackSquareTransport_eq]
  ext1
  have hunit : ∀ {f : Spec (CommRingCat.of B') ⟶ C} (ef : k' ≫ g' = f)
      {Z : (Spec (CommRingCat.of B')).Modules}
      (z : 𝟙_ (Spec (CommRingCat.of B')).Modules ⟶ Z),
      (pullback k').map (pullbackObjUnitIso g').inv ≫ (pullbackComp k' g').hom.app _ ≫
          (Scheme.Modules.pullbackCongr ef).hom.app _ ≫ (pullbackObjUnitIso f).hom ≫ z =
        (pullbackObjUnitIso k').hom ≫ z := by
    rintro _ rfl Z z
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
      Category.id_comp]
    rw [← Scheme.Modules.pullbackObjUnitIso_comp k' g', Category.assoc, Category.assoc,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, (pullback k').map_id,
      Category.id_comp]
  let tail : 𝟙_ (Spec (CommRingCat.of B')).Modules ⟶
      tilde (R := CommRingCat.of B') (ModuleCat.of B' (ULift.{u} B')) :=
    (tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B')).mapIso
      (ULift.moduleEquiv.toModuleIso : ModuleCat.of B' (ULift.{u} B') ≅ ModuleCat.of B' B').symm).hom
  change (((pullback k').map (pullbackObjUnitIso g').inv ≫ (pullbackComp k' g').hom.app _ ≫
      (Scheme.Modules.pullbackCongr ek).hom.app _) ≫ (pullbackObjUnitIso (q ≫ k)).hom ≫ tail) =
    (pullbackObjUnitIso k').hom ≫ tail
  rw [Category.assoc, Category.assoc]
  exact hunit ek tail

end HodgeAtoms

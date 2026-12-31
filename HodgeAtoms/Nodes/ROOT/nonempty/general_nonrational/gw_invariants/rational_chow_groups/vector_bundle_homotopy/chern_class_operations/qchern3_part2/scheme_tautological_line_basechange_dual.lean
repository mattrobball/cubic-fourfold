module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.flf_dual_pullback_helpers
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualizedSquare
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
/-- In a full subcategory, the isomorphism induced by an equality of underlying objects is the
isomorphism induced by the equality of objects. -/
private theorem isoMk_eqToIso_eq_eqToIso {C : Type*} [Category C] {P : ObjectProperty C}
    {X Y : P.FullSubcategory} (h' : X.obj = Y.obj) (h : X = Y) :
    (P.isoMk (eqToIso h') : X ≅ Y) = eqToIso h := by
  subst h
  apply Iso.ext
  rfl

/-- Dual of a base-change isomorphism between sheaves identified with duals: if `L ≅ O^∨`,
`L' ≅ O'^∨`, `φ : f^* O ≅ O'` and `T : f^* L ≅ L'` is the isomorphism they induce, then
dualizing `T` recovers the inverse of `φ`. All objects are free variables, so that applying it
to concrete sheaves needs no unfolding. -/
private theorem dual_pullback_of_dual_identifications {X Y : Scheme.{u}} (f : X ⟶ Y)
    (L O : FiniteLocallyFreeSheaf Y) (L' O' : FiniteLocallyFreeSheaf X)
    (src : L ≅ FiniteLocallyFreeSheaf.dual O) (src' : L' ≅ FiniteLocallyFreeSheaf.dual O')
    (φ : (FiniteLocallyFreeSheaf.pullback f).obj O ≅ O')
    (T : (FiniteLocallyFreeSheaf.pullback f).obj L ≅ L')
    (hT : (FiniteLocallyFreeSheaf.pullback f).map src.hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f O).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map φ.inv.op ≫ src'.inv = T.hom) :
    FiniteLocallyFreeSheaf.dualFunctor.map T.hom.op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f L).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map
          ((FiniteLocallyFreeSheaf.dualIsoOfIso src).symm ≪≫
            (FiniteLocallyFreeSheaf.evalIso O).symm).hom =
      ((FiniteLocallyFreeSheaf.dualIsoOfIso src').symm ≪≫
        (FiniteLocallyFreeSheaf.evalIso O').symm).hom ≫ φ.inv :=
  dual_baseChange_transport_flf (FiniteLocallyFreeSheaf.pullback f)
    (fun X => FiniteLocallyFreeSheaf.pullbackDualIso f X)
    (fun m => FiniteLocallyFreeSheaf.pullbackDualIso_naturality f m)
    (fun X => pullback_evalIso_pullbackDualIso f X)
    src src' φ T hT

/-- Dualizing the scheme tautological line base-change isomorphism recovers the inverse of
the finite locally free `O(1)` base-change isomorphism, modulo the canonical identifications
of the tautological lines with duals of `O(1)`. -/
@[blueprint "scheme_tautological_line_basechange_dual"]
theorem schemeTautologicalLineBaseChange_dual
    {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let O1 : FiniteLocallyFreeSheaf (Scheme.Modules.projectiveBundle (D.obj : T.Modules)) :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)
    let O1' : FiniteLocallyFreeSheaf (Scheme.Modules.projectiveBundle (D'.obj : T'.Modules)) :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D')
    let φ : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
        schemeTautologicalO1 D' :=
      schemeTautologicalO1BaseChange g D D' e
    let src : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D) ≅
        FiniteLocallyFreeSheaf.dual O1 :=
      ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.dual_obj (schemeTautologicalO1 D)))
    let src' : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D') ≅
        FiniteLocallyFreeSheaf.dual O1' :=
      ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.dual_obj (schemeTautologicalO1 D')))
    let cod : FiniteLocallyFreeSheaf.dual
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)) ≅ O1 :=
      (FiniteLocallyFreeSheaf.dualIsoOfIso src).symm ≪≫ (FiniteLocallyFreeSheaf.evalIso O1).symm
    let cod' : FiniteLocallyFreeSheaf.dual
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D')) ≅ O1' :=
      (FiniteLocallyFreeSheaf.dualIsoOfIso src').symm ≪≫
        (FiniteLocallyFreeSheaf.evalIso O1').symm
    let h3 : (FiniteLocallyFreeSheaf.pullback f).obj O1 =
        (InvertibleSheaf.toFiniteLocallyFree _).obj
          ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)) := by
      apply ObjectProperty.FullSubcategory.ext
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
      exact (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm
    let φFLF : (FiniteLocallyFreeSheaf.pullback f).obj O1 ≅ O1' :=
      eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso φ
    FiniteLocallyFreeSheaf.dualFunctor.map
          (schemeTautologicalLineBaseChange g D D' e).hom.op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D))).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map cod.hom = cod'.hom ≫ φFLF.inv := by
  intro f O1 O1' φ src src' cod cod' h3 φFLF
  have hs : src = eqToIso (ObjectProperty.FullSubcategory.ext
      (InvertibleSheaf.dual_obj (schemeTautologicalO1 D))) :=
    isoMk_eqToIso_eq_eqToIso _ _
  have hs' : src' = eqToIso (ObjectProperty.FullSubcategory.ext
      (InvertibleSheaf.dual_obj (schemeTautologicalO1 D'))) :=
    isoMk_eqToIso_eq_eqToIso _ _
  -- At default transparency these matches unfold the sheaf constructions and do not finish.
  with_reducible
    refine dual_pullback_of_dual_identifications f
      ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)) O1
      ((InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D')) O1'
      src src' φFLF (schemeTautologicalLineBaseChange g D D' e) ?_
  rw [hs, hs']
  exact (congrArg Iso.hom (schemeTautologicalLineBaseChange_def g D D' e)).symm

end HodgeAtoms.Stack

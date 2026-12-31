module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.flf_dual_pullback_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.flf_inclusion_basechange_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_o1_basechange_flf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_alpha_dual

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The canonical base-change isomorphism for the scheme tautological line intertwines
the tautological inclusions: pulling back the inclusion of `E` along the projective-bundle
base-change map and identifying the pulled-back ambient module with the pullback of `E'`
by the canonical chain equals the base-change isomorphism followed by the inclusion of `E'`.
Here `e` is the module isomorphism induced by `ε` on duals, `f` is the induced
projective-bundle map, and `α` is the canonical identification
`f^* π^* E ≅ π'^* E'`. -/
@[blueprint "scheme_tautological_line_basechange_incl"]
theorem schemeTautologicalLineBaseChange_incl
    {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (ε : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    let D := dualQuasicoherent E
    let D' := dualQuasicoherent E'
    let e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm)
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property D'.property
        e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
    let hsq : f ≫ π = π' ≫ g := (projectiveBundleMap_ofIso_isPullback g D.obj D'.obj e).w
    let α : (FiniteLocallyFreeSheaf.pullback f).obj
          ((FiniteLocallyFreeSheaf.pullback π).obj E) ≅
        (FiniteLocallyFreeSheaf.pullback π').obj E' :=
      (FiniteLocallyFreeSheaf.pullbackComp f π).app E ≪≫
        finiteLocallyFreePullbackCongr hsq E ≪≫
        ((FiniteLocallyFreeSheaf.pullbackComp π' g).app E).symm ≪≫
        (FiniteLocallyFreeSheaf.pullback π').mapIso ε
    let inclf : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D) ⟶
        (FiniteLocallyFreeSheaf.pullback π).obj E :=
      ObjectProperty.homMk (schemeTautologicalIncl E ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm)
    let inclf' : (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D') ⟶
        (FiniteLocallyFreeSheaf.pullback π').obj E' :=
      ObjectProperty.homMk (schemeTautologicalIncl E' ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E').symm)
    (FiniteLocallyFreeSheaf.pullback f).map inclf ≫ α.hom =
      (schemeTautologicalLineBaseChange g D D' e).hom ≫ inclf' := by
  intro D D' e f π π' hsq α inclf inclf'
  let O1 : FiniteLocallyFreeSheaf (Scheme.Modules.projectiveBundle (D.obj : T.Modules)) :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D)
  let O1' : FiniteLocallyFreeSheaf (Scheme.Modules.projectiveBundle (D'.obj : T'.Modules)) :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalO1 D')
  let φ : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
      schemeTautologicalO1 D' :=
    schemeTautologicalO1BaseChange g D D' e
  let quot : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1 :=
    ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫
      schemeDegreeOneQuotient E)
  let quot' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶ O1' :=
    ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual) ≫
      schemeDegreeOneQuotient E')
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
  have hincl_dual : (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map inclf.op ≫ cod.hom = quot := by
    with_reducible exact schemeTautologicalIncl_dual E
  have hincl_dual' : (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map inclf'.op ≫ cod'.hom = quot' := by
    with_reducible exact schemeTautologicalIncl_dual E'
  let eFLF : (FiniteLocallyFreeSheaf.pullback g).obj E.dual ≅ E'.dual :=
    FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm
  have h3 : (FiniteLocallyFreeSheaf.pullback f).obj O1 =
      (InvertibleSheaf.toFiniteLocallyFree _).obj
        ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)) := by
    apply ObjectProperty.FullSubcategory.ext
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm
  let φFLF : (FiniteLocallyFreeSheaf.pullback f).obj O1 ≅ O1' :=
    eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso φ
  let β : (FiniteLocallyFreeSheaf.pullback π').obj ((FiniteLocallyFreeSheaf.pullback g).obj E.dual) ≅
      (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) :=
    (FiniteLocallyFreeSheaf.pullbackComp π' g).app E.dual ≪≫
      finiteLocallyFreePullbackCongr hsq.symm E.dual ≪≫
      ((FiniteLocallyFreeSheaf.pullbackComp f π).app E.dual).symm
  have hφFLF : β.hom ≫ (FiniteLocallyFreeSheaf.pullback f).map quot ≫ φFLF.hom =
      (FiniteLocallyFreeSheaf.pullback π').map eFLF.hom ≫ quot' := by
    with_reducible exact schemeTautologicalO1BaseChange_flf g E E' ε
  have hC : FiniteLocallyFreeSheaf.dualFunctor.map α.hom.op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f
          ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map (FiniteLocallyFreeSheaf.pullbackDualIso π E).inv =
      (FiniteLocallyFreeSheaf.pullbackDualIso π' E').inv ≫
        (FiniteLocallyFreeSheaf.pullback π').map eFLF.inv ≫ β.hom := by
    with_reducible exact schemeTautologicalLineBaseChange_alphaDual g E E' ε
  let Lc : FiniteLocallyFreeSheaf (Scheme.Modules.projectiveBundle (D.obj : T.Modules)) :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)
  let L' : FiniteLocallyFreeSheaf (Scheme.Modules.projectiveBundle (D'.obj : T'.Modules)) :=
    (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D')
  let t : (FiniteLocallyFreeSheaf.pullback f).obj Lc ≅ L' := by
    with_reducible exact schemeTautologicalLineBaseChange g D D' e
  have hdualψ : FiniteLocallyFreeSheaf.dualFunctor.map t.hom.op ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f Lc).inv ≫
        (FiniteLocallyFreeSheaf.pullback f).map cod.hom =
      cod'.hom ≫ φFLF.inv := by
    with_reducible exact schemeTautologicalLineBaseChange_dual g D D' e
  -- Apply the general square at reducible transparency: nothing about `pullback` is unfolded.
  with_reducible
    exact flf_inclusion_baseChange_of_dual_facts
      (FiniteLocallyFreeSheaf.pullback f) (FiniteLocallyFreeSheaf.pullback π')
      (fun A => FiniteLocallyFreeSheaf.pullbackDualIso f A)
      (fun m => FiniteLocallyFreeSheaf.pullbackDualIso_naturality f m)
      inclf inclf' t α quot quot' cod cod'
      (FiniteLocallyFreeSheaf.pullbackDualIso π E) (FiniteLocallyFreeSheaf.pullbackDualIso π' E')
      φFLF β eFLF hincl_dual hincl_dual' hC hφFLF hdualψ

end HodgeAtoms.Stack

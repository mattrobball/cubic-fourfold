module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_incl_section

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The compatibility hypothesis for the comparison `E' ≅ N ≅ E` of two identifications with a
common module `N`. -/
private theorem phi_of_isos {T : Scheme.{u}} (E E' N : FiniteLocallyFreeSheaf T)
    (c' : E' ≅ N) (c : E ≅ N) :
    ((FiniteLocallyFreeSheaf.pullbackId T).inv.app E).hom ≫
        ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ (c' ≪≫ c.symm).symm).hom.hom ≫
        c'.hom.hom = c.hom.hom := by
  have h : (FiniteLocallyFreeSheaf.pullbackId T).inv.app E ≫
      ((FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ (c' ≪≫ c.symm).symm).hom ≫
      c'.hom = c.hom := by
    simp
  exact congrArg InducedCategory.Hom.hom h

/-- Composing with the map induced by an equality of finite locally free sheaves does not change a
morphism, up to heterogeneous equality. -/
private theorem eqToHom_hom_comp_heq {T : Scheme.{u}} {A B : FiniteLocallyFreeSheaf T}
    (h : A = B) {W : T.Modules} (f : B.obj ⟶ W) : HEq ((eqToHom h).hom ≫ f) f := by
  subst h
  rw [eqToHom_refl]
  exact heq_of_eq (Category.id_comp f)

/-- For two identifications `c' : E' ≅ N` and `c : E ≅ N`, the line isomorphism built from the
base-change isomorphism over the identity at a section of the projective bundle of `E'`
intertwines the two tautological inclusions followed by these identifications. -/
@[blueprint "scheme_tautological_line_basechange_incl_point"]
theorem schemeTautologicalLineBaseChange_incl_point
    {T : Scheme.{u}} (E E' N : FiniteLocallyFreeSheaf T) (c' : E' ≅ N) (c : E ≅ N) :
    let D := dualQuasicoherent E
    let D' := dualQuasicoherent E'
    let ε : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E ≅ E' :=
      (FiniteLocallyFreeSheaf.pullbackId T).app E ≪≫ (c' ≪≫ c.symm).symm
    let e : (Scheme.Modules.pullback (𝟙 T)).obj D.obj ≅ D'.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 T) E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm)
    let pbMap' := @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) D.obj D'.obj
      D.property D'.property e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T.Modules)
    let LE := (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D)
    let LE' := (InvertibleSheaf.toFiniteLocallyFree _).obj (schemeTautologicalLine D')
    ∀ (pbMap : Scheme.Modules.projectiveBundle (D'.obj : T.Modules) ⟶
          Scheme.Modules.projectiveBundle (D.obj : T.Modules))
      (hpbMap : pbMap = pbMap')
      (s : T ⟶ Scheme.Modules.projectiveBundle (D'.obj : T.Modules))
      (hs : s ≫ π' = 𝟙 T) (hs₂ : (s ≫ pbMap) ≫ π = 𝟙 T) (A : FiniteLocallyFreeSheaf T)
      (hline : A = (FiniteLocallyFreeSheaf.pullback (s ≫ pbMap)).obj LE)
      (k : A ≅ (FiniteLocallyFreeSheaf.pullback s).obj LE')
      (_hk : k = eqToIso hline ≪≫ (FiniteLocallyFreeSheaf.pullbackComp s pbMap).symm.app LE ≪≫
            (FiniteLocallyFreeSheaf.pullback s).mapIso
              (finiteLocallyFreePullbackCongr hpbMap LE ≪≫
                schemeTautologicalLineBaseChange (𝟙 T) D D' e))
      {N₁ : T.Modules} (iA : A.obj ⟶ N₁)
      (_hiA : HEq iA
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s ≫ pbMap) LE) ≫
          (Scheme.Modules.pullback (s ≫ pbMap)).map (schemeTautologicalIncl E) ≫
          (Scheme.Modules.pullbackComp (s ≫ pbMap) π).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hs₂).hom.app E.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E.obj ≫ c.hom.hom))
      (i' : ((FiniteLocallyFreeSheaf.pullback s).obj LE').obj ⟶ N.obj)
      (_hi' : i' = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s LE') ≫
          (Scheme.Modules.pullback s).map (schemeTautologicalIncl E') ≫
          (Scheme.Modules.pullbackComp s π').hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr hs).hom.app E'.obj ≫
          (Scheme.Modules.pullbackId T).hom.app E'.obj ≫ c'.hom.hom),
      HEq (k.hom.hom ≫ i') iA := by
  intro D D' ε e pbMap' π π' LE LE' pbMap hpbMap s hs hs₂ A hline k hk N₁ iA hiA i' hi'
  subst hi' hk
  exact (heq_of_eq (schemeTautologicalLineBaseChange_incl_section_iso E E' ε pbMap hpbMap s hs hs₂
      A hline _ _ (phi_of_isos E E' N c' c))).trans
    ((eqToHom_hom_comp_heq hline _).trans hiA.symm)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.double_to_map_complex_is_iso
public import HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.cochain_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift.double_nat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.two_term_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.lv_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import all HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Module pullback along a morphism of Deligne–Mumford stacks preserves zero morphisms. -/
instance dmModulePullback_preservesZeroMorphisms {Y X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    (dmModulePullback g hX hY).PreservesZeroMorphisms := by
  unfold dmModulePullback
  let := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hY)).choose
  infer_instance

unseal dmModulePullback in
/-- The comparison from the derived pullback of a complex of modules along a morphism of
Deligne–Mumford stacks to its termwise pullback. -/
def dmPullbackCochainComparison {Y X : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (K : CochainComplex (DifferentialStackModules X) ℤ) :
    (dmStackDerivedPullback g hX hY).obj (DerivedCategory.Q.obj K) ⟶
      DerivedCategory.Q.obj
        (((dmModulePullback g hX hY).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  (Sheaf.ringedToposPullbackCochainComparison _ _
    (inducedEtaleRingedToposMorphism g hX hY)).app K

unseal dmModulePullback in
/-- The comparison is natural in the complex. -/
theorem dmPullbackCochainComparison_naturality {Y X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {K L : CochainComplex (DifferentialStackModules X) ℤ} (φ : K ⟶ L) :
    (dmStackDerivedPullback g hX hY).map (DerivedCategory.Q.map φ) ≫
        dmPullbackCochainComparison g hX hY L =
      dmPullbackCochainComparison g hX hY K ≫ DerivedCategory.Q.map
        (((dmModulePullback g hX hY).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  let := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hY)).choose
  exact HodgeAtoms.Stack.ringedToposPullbackCochainComparison_natural _ _ _ φ

unseal dmModulePullback in
/-- The comparison is compatible with a square of stacks commuting up to a 2-cell. -/
theorem dmPullbackCochainComparison_square {W U V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (a.vcomp q) (b.vcomp p))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (K : CochainComplex (DifferentialStackModules X) ℤ) :
    (dmDerivedPullbackSquareOfTwoCell q a p b cell hX hU hV hW).hom.app
        (DerivedCategory.Q.obj K) ≫
        (dmStackDerivedPullback b hV hW).map (dmPullbackCochainComparison p hX hV K) ≫
        dmPullbackCochainComparison b hV hW
          (((dmModulePullback p hX hV).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      (dmStackDerivedPullback a hU hW).map (dmPullbackCochainComparison q hX hU K) ≫
        dmPullbackCochainComparison a hU hW
          (((dmModulePullback q hX hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (dmModuleSquareOfCell q a p b cell hX hU hV hW) (ComplexShape.up ℤ)).hom.app K) := by
  let m : dmModulePullback q hX hU ⋙ dmModulePullback a hU hW ≅
      dmModulePullback p hX hV ⋙ dmModulePullback b hV hW :=
    (Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposCompositionIso q a hX hU hW) ≪≫
        Sheaf.modulePullbackCompIso (inducedEtaleRingedToposMorphism q hX hU)
          (inducedEtaleRingedToposMorphism a hU hW)).symm ≪≫
      Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposTwoCellIso hX hW cell) ≪≫
      Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposCompositionIso p b hX hV hW) ≪≫
      Sheaf.modulePullbackCompIso (inducedEtaleRingedToposMorphism p hX hV)
        (inducedEtaleRingedToposMorphism b hV hW)
  have hm₀ : (Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposCompositionIso q a hX hU hW) ≪≫
        Sheaf.modulePullbackCompIso (inducedEtaleRingedToposMorphism q hX hU)
          (inducedEtaleRingedToposMorphism a hU hW)).symm ≪≫
      Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposTwoCellIso hX hW cell) ≪≫
      Sheaf.modulePullbackTwoIso.{u+1} (etaleRingedToposCompositionIso p b hX hV hW) ≪≫
      Sheaf.modulePullbackCompIso (inducedEtaleRingedToposMorphism p hX hV)
        (inducedEtaleRingedToposMorphism b hV hW) =
      dmModuleSquareOfCell q a p b cell hX hU hV hW := by
    simp [dmModuleSquareOfCell, dmModulePullbackComp_eq_etaleModuleCompIso,
      etaleModuleCompIso_eq, Iso.trans_assoc]
  have hm : m = dmModuleSquareOfCell q a p b cell hX hU hV hW := hm₀
  rw [← hm]
  refine Eq.trans ?_ (Stack.dmPullbackCochain_square p b q a hX hV hU hW cell K)
  dsimp only [dmDerivedPullbackSquareOfTwoCell, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  simp only [Category.assoc]
  rfl

unseal dmModulePullback in
/-- The comparison is invertible on a two-term complex of vector bundles. -/
theorem dmPullbackCochainComparison_isIso_double {Y X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (n : ℤ)
    (d : Arrow (DifferentialStackModules X))
    (hl : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) d.left)
    (hr : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) d.right) :
    IsIso (dmPullbackCochainComparison g hX hY ((cochainDoubleFunctor _ n).obj d)) :=
  isIso_pullbackCochainComparison_twoTerm_of_finiteLocallyFree _ n d hl hr

unseal dmModulePullback in
/-- An isomorphism of derived pullbacks induced through the comparisons by an isomorphism of
termwise pullbacks is presented. -/
theorem isPresentedPullbackIso_of_dmPullbackCochainComparison {Z P X : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X)
    (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    (A : CochainComplex (DifferentialStackModules Z) ℤ)
    (B : CochainComplex (DifferentialStackModules X) ℤ)
    (j : (dmStackDerivedPullback c hZ hP).obj (DerivedCategory.Q.obj A) ≅
      (dmStackDerivedPullback p hX hP).obj (DerivedCategory.Q.obj B))
    [ha : IsIso (dmPullbackCochainComparison c hZ hP A)]
    [hb : IsIso (dmPullbackCochainComparison p hX hP B)]
    (e : ((dmModulePullback c hZ hP).mapHomologicalComplex (ComplexShape.up ℤ)).obj A ≅
      ((dmModulePullback p hX hP).mapHomologicalComplex (ComplexShape.up ℤ)).obj B)
    (h : dmPullbackCochainComparison c hZ hP A ≫ DerivedCategory.Q.map e.hom =
      j.hom ≫ dmPullbackCochainComparison p hX hP B) :
    Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism c hZ hP)
      (inducedEtaleRingedToposMorphism p hX hP) A B j :=
  ⟨ha, hb, e, h⟩

/-- The comparison of doubles of a differential with termwise pullbacks, in terms of the natural
comparison of two-term complexes. -/
theorem doubleChainIso_hom_eq {C D : Type*} [Category* C] [Category* D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] [Limits.HasZeroObject C]
    [Limits.HasZeroObject D] (F A : C ⥤ D) [F.PreservesZeroMorphisms] [A.PreservesZeroMorphisms]
    (d d' : Arrow C) (e : F.mapArrow.obj d ≅ A.mapArrow.obj d')
    (step : (ComplexShape.up ℤ).Rel (-1) 0) (distinct : (-1 : ℤ) ≠ 0)
    [IsIso (HomologicalComplex.doubleToMapHomologicalComplex F d.hom step distinct)]
    [IsIso (HomologicalComplex.doubleToMapHomologicalComplex A d'.hom step distinct)] :
    ((asIso (HomologicalComplex.doubleToMapHomologicalComplex F d.hom step distinct)).symm ≪≫
      (cochainDoubleFunctor D (-1)).mapIso e ≪≫
      asIso (HomologicalComplex.doubleToMapHomologicalComplex A d'.hom step distinct)).hom =
    (cochainDoubleFunctorMapComplexIso F (-1)).inv.app d ≫ (cochainDoubleFunctor D (-1)).map e.hom ≫
      (cochainDoubleFunctorMapComplexIso A (-1)).hom.app d' := by
  have hF := doubleToMapHomologicalComplex_eq_cochainDoubleFunctorMapComplexIso_hom F (-1) d
  have hA := doubleToMapHomologicalComplex_eq_cochainDoubleFunctorMapComplexIso_hom A (-1) d'
  refine (Iso.inv_comp_eq _).mpr ?_
  refine Eq.trans ?_ (congrArg (· ≫ _ ≫ _) hF.symm)
  refine Eq.trans ?_ (Iso.hom_inv_id_app_assoc
    (cochainDoubleFunctorMapComplexIso F (-1)) d _).symm
  exact congrArg (_ ≫ ·) hA

unseal dmModulePullback in
/-- An isomorphism of derived pullbacks along two maps that corresponds, through the comparisons with
termwise pullback, to the isomorphism of two-term complexes built from an isomorphism `l` of the
pulled back differentials, in terms of the natural comparison of two-term complexes. -/
theorem dmPresentationComparison_of_double {V X : StackInGroupoids.{u}}
    (s m : StackInGroupoids.Hom V X) (hX : IsDeligneMumford X) (hV : IsDeligneMumford V)
    {E : DerivedCategory (DifferentialStackModules X)} (D : Arrow (DifferentialStackModules X))
    (i : DerivedCategory.Q.obj ((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj D) ≅ E)
    (δ : (dmStackDerivedPullback s hX hV).obj E ⟶ (dmStackDerivedPullback m hX hV).obj E)
    (l : (dmModulePullback s hX hV).mapArrow.obj D ≅ (dmModulePullback m hX hV).mapArrow.obj D)
    (h :
      let RX := structureSheafCommRing X.toSchPseudofunctor
      let RP := structureSheafCommRing V.toSchPseudofunctor
      let pTopos := inducedEtaleRingedToposMorphism s hX hV
      let aTopos := inducedEtaleRingedToposMorphism m hX hV
      let F := Sheaf.modulePullback RX RP pTopos
      let A := Sheaf.modulePullback RX RP aTopos
      letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP pTopos).choose
      letI : A.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP aTopos).choose
      let K := (cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj D
      let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
      let distinct : (-1 : ℤ) ≠ 0 := by decide
      letI := doubleToMapComplexIsIso F D.hom step distinct
      letI := doubleToMapComplexIsIso A D.hom step distinct
      let eP := asIso (HomologicalComplex.doubleToMapHomologicalComplex F D.hom step distinct)
      let eA := asIso (HomologicalComplex.doubleToMapHomologicalComplex A D.hom step distinct)
      let arrowIso : F.mapArrow.obj D ≅ A.mapArrow.obj D := l
      let chainIso := eP.symm ≪≫
        (cochainDoubleFunctor (DifferentialStackModules V) (-1)).mapIso arrowIso ≪≫ eA
      let LP := Sheaf.ringedToposTotalLeftPullback RX RP pTopos
      let LA := Sheaf.ringedToposTotalLeftPullback RX RP aTopos
      let desc : LP.obj E ⟶ LA.obj E := δ
      LP.map i.hom ≫ desc ≫ LA.map i.inv ≫
          (Sheaf.ringedToposPullbackCochainComparison RX RP aTopos).app K =
        (Sheaf.ringedToposPullbackCochainComparison RX RP pTopos).app K ≫
          (DerivedCategory.Q (C := DifferentialStackModules V)).map chainIso.hom) :
    (dmStackDerivedPullback s hX hV).map i.hom ≫ δ ≫ (dmStackDerivedPullback m hX hV).map i.inv ≫
        dmPullbackCochainComparison m hX hV ((cochainDoubleFunctor _ (-1)).obj D) =
      dmPullbackCochainComparison s hX hV ((cochainDoubleFunctor _ (-1)).obj D) ≫
        DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso (dmModulePullback s hX hV) (-1)).inv.app D ≫
            (cochainDoubleFunctor _ (-1)).map l.hom ≫
            (cochainDoubleFunctorMapComplexIso (dmModulePullback m hX hV) (-1)).hom.app D) := by
  let F := dmModulePullback s hX hV
  let A := dmModulePullback m hX hV
  have hF := doubleToMapComplexIsIso F D.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
    (show (-1 : ℤ) ≠ 0 by decide)
  have hA := doubleToMapComplexIsIso A D.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
    (show (-1 : ℤ) ≠ 0 by decide)
  have hk := doubleChainIso_hom_eq F A D D l _ _
  refine Eq.trans ?_ (congrArg (fun x => dmPullbackCochainComparison s hX hV
    ((cochainDoubleFunctor _ (-1)).obj D) ≫ DerivedCategory.Q.map x) hk)
  exact h

/-- The equation expressed by a torsor marking of a module. -/
theorem DmTorsorModuleMarking.comm {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{u}} {q : StackInGroupoids.Hom P Z}
    {p : StackInGroupoids.Hom P X.X} {action : DmStackGroupAction (G := G) X.X X.toBase}
    {O : DmTorsorActionOverlap q p action}
    {hX : IsDeligneMumford X.X} {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
    {E : DifferentialStackModules Z} {A : DifferentialStackModules X.X}
    {j : (dmModulePullback q hZ hP).obj E ⟶ (dmModulePullback p hX hP).obj A}
    {l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj A ≅
      (dmModulePullback action.smul hX hGX).obj A}
    (h : DmTorsorModuleMarking q p action O hX hP hZ hGX j l)
    (hR : IsDeligneMumford (twoFibreProductStack q q)) :
    let R := twoFibreProductStack q q
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
    let product := (groupSchemeActionProduct G X).X
    let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
    let θ := dmModuleSquareOfCell (W := R) (U := P) (V := P) (X := Z)
      q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
    let ca := dmModuleSquareOfCell (W := R) (U := P) (V := product) (X := X.X)
      p a s O.transition O.before hX hP hGX hR
    let cb := dmModuleSquareOfCell (W := R) (U := P) (V := product) (X := X.X)
      p b action.smul O.transition O.afterAction hX hP hGX hR
    (dmModulePullback a hP hR).map j ≫ ca.hom.app A ≫ (dmModulePullback O.transition hGX hR).map l.hom =
      θ.hom.app E ≫ (dmModulePullback b hP hR).map j ≫ cb.hom.app A :=
  (Category.assoc _ _ _).symm.trans (CommSq.w h)

end HodgeAtoms

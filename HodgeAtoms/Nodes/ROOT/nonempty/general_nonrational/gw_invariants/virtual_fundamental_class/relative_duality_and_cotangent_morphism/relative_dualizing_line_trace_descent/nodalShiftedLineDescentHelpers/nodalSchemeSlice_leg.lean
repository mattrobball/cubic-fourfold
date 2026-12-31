module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_mark
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)
private theorem nodalSchemeSlice_compIso {X : StackInGroupoids.{u}}
    {W Z B : Site(X)} (g : W ⟶ Z) (u : Z ⟶ B)
    (G : StackInGroupoids.Hom (ofAlgSpace W.V) (ofAlgSpace Z.V))
    (F : StackInGroupoids.Hom (ofAlgSpace Z.V) (ofAlgSpace B.V))
    (K : StackInGroupoids.Hom (ofAlgSpace W.V) (ofAlgSpace B.V))
    (eG : G = Pseudofunctor.ofPresheafMap g.φ.hom)
    (eF : F = Pseudofunctor.ofPresheafMap u.φ.hom)
    (eK0 : K = Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (g ≫ u)).hom)
    (eK : K = G.vcomp F)
    (m : Cell(ofAlgSpace W.V, X; W.v, G.vcomp Z.v))
    (l : Cell(ofAlgSpace Z.V, X; Z.v, F.vcomp B.v))
    (gm : HEq g.iso m) (ul : HEq u.iso l) :
    let μ : Cell(ofAlgSpace W.V, ofAlgSpace B.V; K, G.vcomp F) := eqToIso eK
    HEq (EtaleSiteHom.iso (g ≫ u))
      (m ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) G l ≪≫
      (Pseudofunctor.StrongTrans.associator G F B.v).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ.symm B.v) := by
  subst K G F
  cases eq_of_heq gm
  cases eq_of_heq ul
  apply heq_of_eq
  apply Iso.ext
  ext T x
  let e := (eqToIso eK : Cell(ofAlgSpace W.V, ofAlgSpace B.V;
    Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (g ≫ u)).hom,
    (Pseudofunctor.ofPresheafMap g.φ.hom).vcomp (Pseudofunctor.ofPresheafMap u.φ.hom)))
  let y := (Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (g ≫ u)).hom).app T |>.toFunctor.obj x
  have he : (e.inv.as.app T).toNatTrans.app x = 𝟙 y := by
    exact Subsingleton.elim (α := (show ULift (Discrete _) from y).down ⟶
      (show ULift (Discrete _) from y).down) _ _
  change _ = (g.iso.hom.as.app T).toNatTrans.app x ≫
    (u.iso.hom.as.app T).toNatTrans.app
      (((Pseudofunctor.ofPresheafMap g.φ.hom).app T).toFunctor.obj x) ≫
    𝟙 _ ≫ (B.v.app T).toFunctor.map ((e.inv.as.app T).toNatTrans.app x)
  erw [he, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have ha {P Q : Site(X)} (a : P ⟶ Q) (b : P.V.obj.obj T.as) :
      (EtaleSiteHom.α a T.as b).hom =
        (a.iso.hom.as.app T).toNatTrans.app (ULift.up (Discrete.mk b)) := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp a.iso T)).hom.app
      (ULift.up (Discrete.mk b)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hc := EtaleSiteHom.comp_α_hom g u T.as (show ULift (Discrete _) from x).down.as
  rw [ha, ha, ha] at hc
  exact hc

set_option backward.isDefEq.respectTransparency false in
private theorem nodalSchemeSlice_eval {B A D : Scheme.{u}} (i : A ⟶ B) (h : D ⟶ A)
    (N : Mod[schemeStack B]) (V V' : Site(schemeStack B)) (f' : V' ⟶ V)
    (Y : Site(schemeStack A)) (Z : Site(schemeStack D))
    (p : (sectionPairPresheaf (schemeStackMap i) V DM[B] DM[A]).obj (op Y))
    (s : (sectionPairPresheaf (schemeStackMap h) Y DM[A] DM[D]).obj (op Z))
    (q : (sectionPairPresheaf (schemeStackMap (h ≫ i)) V' DM[B] DM[D]).obj (op Z))
    (hs : s.1 ≫ p.1 = q.1 ≫ f'.φ) (x : N.val.obj (op V)) :
    let μ : Cell(schemeStack D, schemeStack B; schemeStackMap (h ≫ i),
        (schemeStackMap h).vcomp (schemeStackMap i)) := eqToIso (schemeStackMap_comp_eq h i)
    let C := etaleModuleTwoIso μ DM[B] DM[D] ≪≫
      etaleModuleCompIso (schemeStackMap i) (schemeStackMap h) DM[B] DM[A] DM[D]
    ((C.hom.app N).val.app (op Z)).hom
      (etaleSectionPullbackPub (schemeStackMap (h ≫ i)) DM[B] DM[D] N V' Z q
        ((N.val.map f'.op).hom x)) =
    etaleSectionPullbackPub (schemeStackMap h) DM[A] DM[D]
      ((P(E[schemeStackMap i,DM[B],DM[A]])).obj N) Y Z s
      (etaleSectionPullbackPub (schemeStackMap i) DM[B] DM[A] N V Y p x) := by
  intro μ C
  let S := etaleCompositeSectionPair (schemeStackMap i) (schemeStackMap h)
    DM[B] DM[A] DM[D] V Y Z p s
  let Q : (sectionPairPresheaf (schemeStackMap (h ≫ i)) V DM[B] DM[D]).obj (op Z) :=
    ⟨S.1, S.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) Z.v μ.symm⟩
  have hQ : (((sectionPairFunctor (schemeStackMap (h ≫ i)) DM[B] DM[D]).map f').hom.app
      (op Z) q) = Q := by
    apply spSectionPair_ext (A := AlgSpace.ofScheme.obj D) (B := AlgSpace.ofScheme.obj B)
    refine (sectionPairFunctor_map_fst (schemeStackMap (h ≫ i)) DM[B] DM[D] f' Z q).trans ?_
    change q.1 ≫ f'.φ = (etaleCompositeSectionPair (schemeStackMap i) (schemeStackMap h)
      DM[B] DM[A] DM[D] V Y Z p s).1
    refine Eq.trans ?_ (etaleCompositeSectionPair_fst (schemeStackMap i) (schemeStackMap h)
      DM[B] DM[A] DM[D] V Y Z p s).symm
    exact hs.symm
  have hx := etaleSectionPullbackPub_map_chart (schemeStackMap (h ≫ i)) DM[B]
    DM[D] N f' Z q x
  rw [hQ] at hx
  have H := etalePullbackCell_eval (X := schemeStack B) (Y := schemeStack A) (Z := schemeStack D) DM[B] DM[A] DM[D] (schemeStackMap i)
    (schemeStackMap h) μ N V Y Z p s x
  erw [etalePullbackCell_hom_app] at H
  dsimp only [etalePullback] at H
  unfold dmModulePullback at H
  erw [etalePullbackTwoIso_eq] at H
  refine (congrArg (fun y => ((C.hom.app N).val.app (op Z)).hom y) hx).trans ?_
  dsimp only [C, Iso.trans_hom, NatTrans.comp_app]
  erw [etaleModuleTwoIso_eq]
  exact H


/-- For one marked nodal leg and a marked change of scheme test, evaluation after restriction agrees with pullback of the evaluation via the canonical composite comparison, and remains injective. -/
theorem nodalSchemeSlice_leg
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) {I : Type v}
    (U : I → NodalSchemeChart f)
    (hu : ∀ a, IsRepresentableWith (HoldsViaSome @Etale) (U a).toCurve) :
    let A := fun a => (⟨AlgSpace.ofScheme.obj (U a).curve, (U a).toCurve, hu a⟩ : Site(X))
    ∀ d : ∀ a, NodalSchemeSliceData hX (A a),
    let D := fun z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g}) => (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))
    let M := fun a : I => (letI := sliceForget_isContinuous hX (A a)
      SheafOfModules.pushforward.{u+1} (F := sliceForgetFunctor hX (A a)) (d a).φ).obj (U a).etaleLine
    ∀ (a : I) (z w : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g})) (g : D w ⟶ D z)
      (h : w.1 ⟶ z.1)
      (m : Cell(schemeStack w.1, X; w.2.val, (schemeStackMap h).vcomp z.2.val))
      (s : (sectionPairPresheaf (schemeStackMap h) (identityChart (AlgSpace.ofScheme.obj z.1))
        DM[z.1] DM[w.1]).obj (op (identityChart (AlgSpace.ofScheme.obj w.1))))
      (u : D z ⟶ A a) (u' : D w ⟶ A a) (hi : g ≫ u = u')
      (i : z.1 ⟶ (U a).curve)
      (l : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap i).vcomp (U a).toCurve))
      (p : (sectionPairPresheaf (schemeStackMap i) ((sliceForgetFunctor hX (A a)).obj (Over.mk u))
        DM[(U a).curve] DM[z.1]).obj (op (identityChart (AlgSpace.ofScheme.obj z.1)))),
      Etale h → g.φ.hom = yoneda.map h → HEq g.iso m →
      s.1 ≫ sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) =
        sliceMap (identityChart (AlgSpace.ofScheme.obj w.1)) ≫ AlgSpace.ofScheme.map h →
      Etale i → u.φ.hom = yoneda.map i → HEq u.iso l →
      p.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) →
    let μ : Cell(schemeStack w.1, schemeStack (U a).curve; schemeStackMap (h ≫ i),
        (schemeStackMap h).vcomp (schemeStackMap i)) := eqToIso (schemeStackMap_comp_eq h i)
    let L := m ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) l ≪≫
      (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap i) (U a).toCurve).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ.symm (U a).toCurve
    let C := etaleModuleTwoIso μ DM[(U a).curve] DM[w.1] ≪≫
      etaleModuleCompIso (schemeStackMap i) (schemeStackMap h) DM[(U a).curve] DM[z.1] DM[w.1]
    ∃ q : (sectionPairPresheaf (schemeStackMap (h ≫ i)) ((sliceForgetFunctor hX (A a)).obj (Over.mk u'))
        DM[(U a).curve] DM[w.1]).obj (op (identityChart (AlgSpace.ofScheme.obj w.1))),
    let E := fun x : (M a).val.obj (op (Over.mk u')) =>
      etaleSectionPullbackPub (schemeStackMap (h ≫ i)) DM[(U a).curve] DM[w.1] (U a).etaleLine
        ((sliceForgetFunctor hX (A a)).obj (Over.mk u')) _ q x
    Etale (h ≫ i) ∧ u'.φ.hom = yoneda.map (h ≫ i) ∧ HEq u'.iso L ∧
      q.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj w.1)) ∧
      Function.Injective E ∧
      ∀ x : (M a).val.obj (op (Over.mk u)),
        ((C.hom.app (U a).etaleLine).val.app (op (identityChart (AlgSpace.ofScheme.obj w.1)))).hom
          (E (((M a).val.map (Over.homMk g hi : Over.mk u' ⟶ Over.mk u).op).hom x)) =
        etaleSectionPullbackPub (schemeStackMap h) DM[z.1] DM[w.1]
          ((P(E[schemeStackMap i,DM[(U a).curve],DM[z.1]])).obj (U a).etaleLine)
          (identityChart (AlgSpace.ofScheme.obj z.1)) _ s
          (etaleSectionPullbackPub (schemeStackMap i) DM[(U a).curve] DM[z.1] (U a).etaleLine
            ((sliceForgetFunctor hX (A a)).obj (Over.mk u)) _ p x) := by
  intro A d D M a z w g h m s u u' hi i l p eh gh gm hs ei ui ul hp μ L C
  have hg : g.φ = AlgSpace.ofScheme.map h := by apply ObjectProperty.hom_ext; exact gh
  have hf : u.φ = AlgSpace.ofScheme.map i := by apply ObjectProperty.hom_ext; exact ui
  have hk : u'.φ = AlgSpace.ofScheme.map (h ≫ i) := by
    rw [← hi, EtaleSiteHom.comp_φ, hg, hf, Functor.map_comp]
  have hL : HEq u'.iso L := by
    rw [← hi]
    exact nodalSchemeSlice_compIso (X := X) g u (schemeStackMap h) (schemeStackMap i)
      (schemeStackMap (h ≫ i)) (by rw [schemeStackMap_def, gh]; rfl)
      (by rw [schemeStackMap_def, ui]; rfl)
      (by rw [schemeStackMap_def, EtaleSiteHom.comp_φ, hg, hf, ← Functor.map_comp]; rfl)
      (schemeStackMap_comp_eq h i) m l gm ul
  obtain ⟨k, r, q, ek, uk, ur, hq, eq⟩ := nodalSchemeSlice_mark hX U hu d a w u'
  have hk' : k = h ≫ i := AlgSpace.ofScheme.map_injective
    ((show u'.φ = AlgSpace.ofScheme.map k from by apply ObjectProperty.hom_ext; exact uk).symm.trans hk)
  subst k
  refine ⟨q, ek, uk, hL, hq, eq.injective, ?_⟩
  intro x
  let V := (sliceForgetFunctor hX (A a)).obj (Over.mk u)
  let Y := identityChart (AlgSpace.ofScheme.obj z.1)
  let Z := identityChart (AlgSpace.ofScheme.obj w.1)
  let f' := (sliceForgetFunctor hX (A a)).map (Over.homMk g hi : Over.mk u' ⟶ Over.mk u)
  refine nodalSchemeSlice_eval i h (U a).etaleLine V _ f' Y Z p s q ?_ x
  change s.1 ≫ p.1 = q.1 ≫ g.φ
  erw [hp, hq, hg]
  exact hs

end HodgeAtoms

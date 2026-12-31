module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.AffineSectionsInjectivesSmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.sliceHomCompat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothRestrictionAutomorphismAux
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_chart_identity_pair
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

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

set_option backward.isDefEq.respectTransparency false

/-- On the étale slice of a scheme chart, the given comparison followed by the postcomposition ring map equals restriction along the canonical comparison of chart functors. -/
private theorem nodalSliceRing {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {V : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack V) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (d : NodalSchemeSliceData hX ⟨AlgSpace.ofScheme.obj V, v, hv⟩) :
    let A : Site(X) := ⟨AlgSpace.ofScheme.obj V, v, hv⟩
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology (schemeStack V).toSchPseudofunctor
    let G := sliceForgetFunctor hX A
    let F := etalePostcompFunctor v hv
    letI : G.IsContinuous (J.over A) K := sliceForget_isContinuous hX A
    letI : F.IsContinuous K J := etalePostcomp_isContinuous hX DM[V] v hv
    letI := Functor.isContinuous_comp G F (J.over A) K J
    let e := (sliceForgetPostcompIso hX v hv).choose
    (𝟙 ((ringCatSheaf (Oet[X])).over A)) ≫
      (Functor.sheafPushforwardContinuousNatTrans e.hom RingCat.{u+1} (J.over A) J).app
        (ringCatSheaf (Oet[X])) =
      d.φ ≫ (G.sheafPushforwardContinuous RingCat.{u+1} (J.over A) K).map
        (etalePostcompRingCatIso hX DM[V] v hv).hom := by
  intro A J K G F e
  let : HasWeakSheafify J CommRingCat.{u+1} :=
    @Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u+1,u+1,0} _ _ J
  have hY : Presheaf.IsSheaf J (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf X)
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext D
  rcases D with ⟨D⟩
  apply ConcreteCategory.hom_ext
  intro x
  let s : globalFunctions D.left.V.obj := (isoSheafify J hY).inv.app (op D.left) x
  let unit := toSheafify J (structurePresheaf X.toSchPseudofunctor)
  have hx : x = (unit.app (op D.left)).hom s := by
    have h := IsIso.inv_hom_id_apply ((isoSheafify J hY).hom.app (op D.left)) x
    rw [NatIso.inv_hom_app] at h
    simpa only [isoSheafify_hom] using h.symm
  rw [hx]
  let k := e.hom.app D
  have hk : HEq k.φ (𝟙 D.left.V) := by
    unfold k e
    rw [(sliceForgetPostcompIso hX v hv).choose_spec D]
    exact etalePostcompSectionPairToHom_φ_heq _ _ _ _ _
  have h := congrArg (fun m => m.hom
      (show (structurePresheaf X.toSchPseudofunctor).obj (op D.left) from s))
      (unit.naturality k.op)
  change (unit.app _).hom (((structurePresheaf X.toSchPseudofunctor).map k.op).hom s) =
    ((Oet[X]).obj.map k.op).hom ((unit.app (op D.left)).hom s) at h
  have haux (B : AlgSpace.{u}) (j : B ⟶ D.left.V) (hB : B = D.left.V)
      (hj : HEq j (𝟙 D.left.V))
      (hcast : CommRingCat.of (globalFunctions D.left.V.obj) = CommRingCat.of (globalFunctions B.obj)) :
      globalFunctionsMap j.hom s = (eqToHom hcast).hom s := by
    subst B
    rw [eq_of_heq hj]
    exact globalFunctionsMap_id_apply s
  have hB : (F.obj (G.obj D)).V = D.left.V := by
    unfold F
    rw [etalePostcompFunctor_obj]
    rfl
  have hmap : ((structurePresheaf X.toSchPseudofunctor).map k.op).hom s =
      (eqToHom (etalePostcomp_structurePresheaf_obj v hv (G.obj D))).hom s := by
    rw [structurePresheaf_map_hom]
    exact haux _ k.φ hB hk _
  rw [hmap] at h
  refine h.symm.trans ?_
  have hφ := d.functions D s
  dsimp only at hφ
  have hr := etalePostcompRingCatIso_hom_app_toSheafify hX DM[V] v hv (G.obj D) s
  exact hr.symm.trans (congrArg ((etalePostcompRingCatIso hX DM[V] v hv).hom.hom.app
    (op (G.obj D))).hom hφ.symm)

/-- An isomorphism into the image of an equivalence lifts through a specified isomorphism from its source to an object in that image. -/
private theorem nodalSliceLift {C D : Type*} [Category* C] [Category* D]
    (H : C ⥤ D) [H.IsEquivalence] {A : D} {B M : C} (e : A ≅ H.obj B) (f : A ≅ H.obj M) :
    ∃ t : B ≅ M, e.hom ≫ H.map t.hom = f.hom := by
  refine ⟨H.preimageIso (e.symm ≪≫ f), ?_⟩
  change e.hom ≫ H.map (H.preimage (e.inv ≫ f.hom)) = f.hom
  rw [Functor.map_preimage, Iso.hom_inv_id_assoc]

/-- The pushforward defined by the ring comparison on the chart slice is an equivalence of module categories. -/
private theorem nodalSliceDense {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (A : Site(X)) (d : NodalSchemeSliceData hX A) :
    letI := sliceForget_isContinuous hX A
    (SheafOfModules.pushforward.{u+1} (F := sliceForgetFunctor hX A) d.φ).IsEquivalence := by
  let G := sliceForgetFunctor hX A
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology (ofAlgSpace A.V).toSchPseudofunctor
  have hc : G.IsContinuous (J.over A) K := sliceForget_isContinuous hX A
  obtain ⟨η, eps, -, -⟩ := sliceSiteInverse hX A
  let e := CategoryTheory.Equivalence.mk G (sliceChartFunctor hX A) eps.symm η
  have hd : e.inverse.IsDenseSubsite K (J.over A) := sliceChartDense hX A
  have hd' : e.functor.IsDenseSubsite (J.over A) K := inferInstance
  have heq : (e.functor.sheafPushforwardContinuous AddCommGrpCat.{u+1} (J.over A) K).IsEquivalence :=
    inferInstanceAs (e.sheafCongr (J.over A) K AddCommGrpCat.{u+1}).inverse.IsEquivalence
  have hi := d.iso
  exact Stacks.DenseSubsiteModules.isEquivalence_pushforward (J.over A) K e.functor d.φ

/-- A slice isomorphism lifts to a chart pullback isomorphism with the prescribed section values at every slice object. -/
private theorem nodalSliceComparison {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {V : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack V) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (d : NodalSchemeSliceData hX ⟨AlgSpace.ofScheme.obj V, v, hv⟩)
    (L : Mod[X]) (M : Mod[schemeStack V]) :
    let A : Site(X) := ⟨AlgSpace.ofScheme.obj V, v, hv⟩
    let G := sliceForgetFunctor hX A
    ∀ Φ : L.over A ≅ ((letI := sliceForget_isContinuous hX A; SheafOfModules.pushforward.{u+1} (F := sliceForgetFunctor hX A) d.φ).obj M),
    ∃ b : (P(E[v,hX,DM[V]])).obj L ≅ M, ∀ (Q : Over A) (x : L.val.obj (op Q.left)),
      let idQ : EtaleSiteHom Q.left Q.left := 𝟙 Q.left
      let s : (sectionPairPresheaf v Q.left hX DM[V]).obj (op (G.obj Q)) :=
        ⟨𝟙 Q.left.V, idQ.iso.symm ≪≫ Q.hom.iso⟩
      (Φ.hom.val.app (op Q)).hom x =
        (b.hom.val.app (op (G.obj Q))).hom
          (etaleSectionPullbackPub v hX DM[V] L Q.left (G.obj Q) s x) := by
  intro A G Φ
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology (ofAlgSpace A.V).toSchPseudofunctor
  let F := etalePostcompFunctor v hv
  have hc : G.IsContinuous (J.over A) K := sliceForget_isContinuous hX A
  have hf : F.IsContinuous K J := etalePostcomp_isContinuous hX DM[V] v hv
  have hgf : (G ⋙ F).IsContinuous (J.over A) J := Functor.isContinuous_comp G F _ K _
  let H := SheafOfModules.pushforward.{u+1} (F := G) d.φ
  have he : H.IsEquivalence := nodalSliceDense hX A d
  let e := (sliceForgetPostcompIso hX v hv).choose
  let R := ringCatSheaf (Oet[X])
  let r := (etalePostcompRingCatIso hX DM[V] v hv).hom
  let D := SheafOfModules.pushforward.{u+1} (F := F) r
  let B : L.over A ≅ H.obj (D.obj L) :=
    (SheafOfModules.pushforwardCongr₂.{u+1} (F := G ⋙ F) (G := Over.forget A)
      (S := R) (𝟙 (R.over A)) e (nodalSliceRing hX v hv d)).app L
  obtain ⟨C, hC⟩ := etalePostcompPullbackIso_exists_evalForm hX DM[V] v hv hf
  obtain ⟨t, ht⟩ := nodalSliceLift H B Φ
  refine ⟨C.app L ≪≫ t, ?_⟩
  intro Q x idQ s
  have h := hC L Q.left (G.obj Q) s x
  have heq : etaleSectionPullbackPub v hX DM[V] L Q.left (G.obj Q) s x =
      etaleSectionPullback v hX DM[V] L Q.left (G.obj Q) s x := by
    rw [etaleSectionPullback_apply, etaleSectionPullback_eq_eval,
      etaleEvalPub_apply, etaleEval_apply]
  have hc' : (C.hom.app L).val.app (op (G.obj Q))
      (etaleSectionPullbackPub v hX DM[V] L Q.left (G.obj Q) s x) =
      (B.hom.val.app (op Q)).hom x := by
    rw [heq, h]
    change _ = L.val.map (e.hom.app Q).op x
    rw [show e.hom.app Q = etalePostcompSectionPairToHom hX DM[V] v hv s from
      (sliceForgetPostcompIso hX v hv).choose_spec Q]
    rfl
  have heval := congrArg (fun k : L.over A ⟶ H.obj M => (k.val.app (op Q)).hom x) ht
  exact heval.symm.trans (congrArg (t.hom.val.app (op (G.obj Q))).hom hc'.symm)

/-- At a test point the two components of a stack comparison cancel around the image of an arrow when the intermediate arrows are unique. -/
private theorem nodalSlicePoint {X Y Z : StackInGroupoids.{u}}
    (m : StackInGroupoids.Hom Z Y) (v : StackInGroupoids.Hom Y X)
    (g : StackInGroupoids.Hom Z X) (l : Cell(Z, X; g, m.vcomp v))
    (Q : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {z z' w : Z.toSchPseudofunctor.obj Q} (hz : z = z') (t : z' ⟶ w)
    (r : (m.app Q).toFunctor.obj z ⟶ (m.app Q).toFunctor.obj w)
    (hr : ∀ (a b : (m.app Q).toFunctor.obj z ⟶ (m.app Q).toFunctor.obj w), a = b) :
    HEq ((l.hom.as.app Q).toNatTrans.app z ≫ (v.app Q).toFunctor.map r ≫
      (l.inv.as.app Q).toNatTrans.app w) ((g.app Q).toFunctor.map t) := by
  subst z'
  rw [hr r ((m.app Q).toFunctor.map t)]
  apply heq_of_eq
  have hn := (l.inv.as.app Q).toNatTrans.naturality t
  have hi := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l Q)).hom_inv_id_app z
  rw [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
    Pseudofunctor.StrongTrans.isoApp_inv] at hi
  refine (congrArg ((l.hom.as.app Q).toNatTrans.app z ≫ ·) hn).trans ?_
  rw [← Category.assoc, hi, Category.id_comp]

/-- The inverse comparison for an identity étale site arrow is the identity at each point. -/
private theorem nodalSliceUnit {X : StackInGroupoids.{u}} (Z : Site(X))
    (Q : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.V.obj.obj Q.as) :
    ((EtaleSiteHom.iso (𝟙 Z)).inv.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
  rcases Q with ⟨Q⟩
  have h := (EtaleSiteHom.α (𝟙 Z) Q x).hom_inv_id
  rw [etaleSiteHom_id_α_gen, Category.id_comp] at h
  change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.iso (𝟙 Z)) ⟨Q⟩)).inv).app
    (ULift.up (Discrete.mk x)) = _ at h
  rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv] at h
  exact h

/-- Pasting the section pair of a slice arrow with the identity pair of its forgotten chart and the inverse comparison recovers the identity pair on the source. -/
private theorem nodalSlicePasting {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (Z A : Site(X)) (a : Z ⟶ A) :
    let W := identityChart Z.V
    let Y := (sliceForgetFunctor hX A).obj (Over.mk a)
    let hA := algebraicSpace_isDeligneMumford A.V
    let hZ := algebraicSpace_isDeligneMumford Z.V
    let p := chartIdentityPair hA Y
    let idZ : EtaleSiteHom Z Z := 𝟙 Z
    let s : (sectionPairPresheaf A.v Z hX hA).obj (op Y) :=
      ⟨𝟙 Z.V, idZ.iso.symm ≪≫ a.iso⟩
    let q := etaleCompositeSectionPair A.v Y.v hX hA hZ Z Y W s p
    (⟨q.1, q.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v a.iso.symm⟩ :
      (sectionPairPresheaf Z.v Z hX hZ).obj (op W)) = chartIdentityPair hX Z := by
  intro W Y hA hZ p idZ s q
  let v := A.v
  let g := Z.v
  let m := Y.v
  let l := a.iso
  have hp : p.1 = (chartIdentityPair hX Z).1 :=
    (chartIdentityPair_fst (algebraicSpace_isDeligneMumford A.V) Y).trans (chartIdentityPair_fst hX Z).symm
  have hq : q.1 = (chartIdentityPair hX Z).1 := by
    unfold q
    rw [etaleCompositeSectionPair_fst]
    exact (Category.comp_id p.1).trans hp
  refine sectionPair_ext_app g hX (algebraicSpace_isDeligneMumford Z.V) Z W hq ?_
  intro Q x
  let y := ULift.up (Discrete.mk x)
  let z : (ofAlgSpace Z.V).toSchPseudofunctor.obj Q := ULift.up (Discrete.mk (p.1.hom.app Q.as x))
  let w := (W.v.app Q).toFunctor.obj y
  have hid := nodalSliceUnit (X := X) Z Q (p.1.hom.app Q.as x)
  have hs : (s.2.hom.as.app Q).toNatTrans.app z = (l.hom.as.app Q).toNatTrans.app z := by
    change (idZ.iso.inv.as.app Q).toNatTrans.app z ≫ (l.hom.as.app Q).toNatTrans.app z = _
    exact (congrArg (· ≫ (l.hom.as.app Q).toNatTrans.app z) hid).trans (Category.id_comp _)
  have hq2 :
      ((q.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v l.symm).hom.as.app Q).toNatTrans.app y =
      (l.hom.as.app Q).toNatTrans.app z ≫
      (v.app Q).toFunctor.map ((p.2.hom.as.app Q).toNatTrans.app y) ≫
      (l.inv.as.app Q).toNatTrans.app w := by
    have hcomp := etaleCompositeSectionPair_snd_app v m hX (algebraicSpace_isDeligneMumford A.V) (algebraicSpace_isDeligneMumford Z.V) Z Y W s p Q y
    refine (congrArg (· ≫ (l.inv.as.app Q).toNatTrans.app w) hcomp).trans ?_
    rw [Category.assoc]
    exact congrArg (· ≫ _) hs
  obtain ⟨δ, hδ⟩ := chartIdentityPair_snd_app hX Z Q x
  refine (heq_of_eq hq2).trans (HEq.trans ?_ (heq_of_eq hδ.symm))
  have hz : z = ULift.up (Discrete.mk ((chartIdentityPair hX Z).1.hom.app Q.as x)) :=
    congrArg (fun j : W.V ⟶ Z.V => ULift.up (Discrete.mk (j.hom.app Q.as x))) hp
  refine nodalSlicePoint m v g l Q hz δ _ ?_
  rintro ⟨r⟩ ⟨r'⟩
  rfl

/-- A scheme map with a compatible stack cell defines a slice arrow and a marked section pair whose pasted pair is the identity pair. -/
private theorem nodalSlicePair {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {V : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack V) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    {T : Scheme.{u}} (g : StackInGroupoids.Hom (schemeStack T) X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g) (i : T ⟶ V) :
    let A : Site(X) := ⟨AlgSpace.ofScheme.obj V, v, hv⟩
    let Z : Site(X) := ⟨AlgSpace.ofScheme.obj T, g, hg⟩
    let W := identityChart (AlgSpace.ofScheme.obj T)
    let G := sliceForgetFunctor hX A
    ∀ l : Cell(schemeStack T, X; g, (schemeStackMap i).vcomp v),
    ∃ (a : Z ⟶ A)
      (p : (sectionPairPresheaf (schemeStackMap i) (G.obj (Over.mk a)) DM[V] DM[T]).obj (op W)),
      a.φ.hom = yoneda.map i ∧ HEq a.iso l ∧ p.1 = sliceMap W ∧
      let Y := G.obj (Over.mk a)
      let idZ : EtaleSiteHom Z Z := 𝟙 Z
      let s : (sectionPairPresheaf v Z hX DM[V]).obj (op Y) :=
        ⟨𝟙 Z.V, idZ.iso.symm ≪≫ a.iso⟩
      let q := etaleCompositeSectionPair v (schemeStackMap i) hX DM[V] DM[T] Z Y W s p
      (⟨q.1, q.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v l.symm⟩ :
        (sectionPairPresheaf g Z hX DM[T]).obj (op W)) = chartIdentityPair hX Z := by
  intro A Z W G
  rw [schemeStackMap_def]
  intro l
  let a : Z ⟶ A := ⟨AlgSpace.ofScheme.map i, l⟩
  let Y := G.obj (Over.mk a)
  let p := chartIdentityPair DM[V] Y
  refine ⟨a, p, rfl, HEq.rfl, chartIdentityPair_fst _ _, ?_⟩
  exact nodalSlicePasting hX Z A a

/-- On pasted pairs, the two-cell comparison followed by the composition comparison
evaluates to successive section pullbacks. -/
private theorem nodalSliceEval {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (v : StackInGroupoids.Hom Y X) (m : StackInGroupoids.Hom Z Y)
    {g : StackInGroupoids.Hom Z X} (l : Cell(Z, X; g, m.vcomp v))
    (L : Mod[X]) (D : Site(X)) (B : Site(Y)) (W : Site(Z))
    (s : (sectionPairPresheaf v D hX hY).obj (op B))
    (p : (sectionPairPresheaf m B hY hZ).obj (op W))
    (r : (sectionPairPresheaf g D hX hZ).obj (op W))
    (hr : let q := etaleCompositeSectionPair v m hX hY hZ D B W s p;
          (⟨q.1, q.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v l.symm⟩ :
            (sectionPairPresheaf g D hX hZ).obj (op W)) = r)
    (x : L.val.obj (op D)) :
    (((etaleModuleTwoIso l hX hZ).hom.app L ≫
      (etaleModuleCompIso v m hX hY hZ).hom.app L).val.app (op W))
        (etaleSectionPullbackPub g hX hZ L D W r x) =
      etaleSectionPullbackPub m hY hZ ((P(E[v,hX,hY])).obj L) B W p
        (etaleSectionPullbackPub v hX hY L D B s x) := by
  have h₁ := etaleSectionPullbackPub_twoIso_pub hX hZ l L D W
    (etaleCompositeSectionPair v m hX hY hZ D B W s p) x
  dsimp only at hr
  rw [hr] at h₁
  rw [Stacks.Root.SheafOfModules.comp_val_app_apply, etaleModuleTwoIso_eq, h₁,
    etaleModuleCompIso_hom_app, Stacks.Root.SheafOfModules.comp_val_app_apply]
  exact etaleSectionPullbackPub_comp_pub v m hX hY hZ L D B W s p x

/-- Evaluating the nodal test after the comparison cell agrees with pulling back
the image section under the chart isomorphism for any compatible pair of markings. -/
private theorem nodalSliceTest {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (U : NodalSchemeChart f)
    (L : Mod[X]) (b : (P(E[U.toCurve,hX,DM[U.curve]])).obj L ≅ U.etaleLine)
    {T : Scheme.{u}} (i : T ⟶ U.curve)
    {g : StackInGroupoids.Hom (schemeStack T) X}
    (l : Cell(schemeStack T, X; g, (schemeStackMap i).vcomp U.toCurve))
    (D : Site(X)) (Y : Site(schemeStack U.curve)) (W : Site(schemeStack T))
    (s : (sectionPairPresheaf U.toCurve D hX DM[U.curve]).obj (op Y))
    (p : (sectionPairPresheaf (schemeStackMap i) Y DM[U.curve] DM[T]).obj (op W))
    (r : (sectionPairPresheaf g D hX DM[T]).obj (op W))
    (hr : let q := etaleCompositeSectionPair U.toCurve (schemeStackMap i) hX DM[U.curve] DM[T] D Y W s p;
          (⟨q.1, q.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v l.symm⟩ :
            (sectionPairPresheaf g D hX DM[T]).obj (op W)) = r)
    (x : L.val.obj (op D)) (y : U.etaleLine.val.obj (op Y))
    (hy : y = (b.hom.val.app (op Y)).hom (etaleSectionPullbackPub U.toCurve hX DM[U.curve] L D Y s x)) :
    etaleSectionPullbackPub (schemeStackMap i) DM[U.curve] DM[T] U.etaleLine Y W p y =
      (((etaleModuleTwoIso l hX DM[T]).hom.app L ≫ nodalLineAtTest hX L U b i).val.app (op W)).hom
        (etaleSectionPullbackPub g hX DM[T] L D W r x) := by
  have h := nodalSliceEval hX DM[U.curve] DM[T] U.toCurve (schemeStackMap i) l L D Y W s p r hr x
  rw [hy, nodalLineAtTest_def, ← Category.assoc]
  refine (etaleSectionPullbackPub_naturality_pub (schemeStackMap i) DM[U.curve] DM[T]
    b.hom Y W p (etaleSectionPullbackPub U.toCurve hX DM[U.curve] L D Y s x)).trans ?_
  exact congrArg (((P(E[schemeStackMap i,DM[U.curve],DM[T]])).map b.hom).val.app
    (op W)).hom h.symm

/-- For a nodal chart étale over the stack, an isomorphism from the restriction of a global module to the slice model of the chart line induces an isomorphism on the curve. On a marked étale test, pulling the slice comparison to the identity chart gives the chart comparison applied to the corresponding pulled global section. -/
theorem nodalSchemeSlice_read
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (U : NodalSchemeChart f)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) U.toCurve)
    (d : NodalSchemeSliceData hX ⟨AlgSpace.ofScheme.obj U.curve, U.toCurve, hu⟩)
    (L : Mod[X]) :
    let A : Site(X) := ⟨AlgSpace.ofScheme.obj U.curve, U.toCurve, hu⟩
    ∀ Φ : L.over A ≅ ((letI := sliceForget_isContinuous hX A; SheafOfModules.pushforward.{u+1} (F := sliceForgetFunctor hX A) d.φ).obj U.etaleLine),
    ∃ b : (P(E[U.toCurve,hX,DM[U.curve]])).obj L ≅ U.etaleLine,
    ∀ (z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X // IsRepresentableWith (HoldsViaSome @Etale) g})) (i : z.1 ⟶ U.curve) (_ : Etale i)
      (l : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap i).vcomp U.toCurve)),
    ∃ (a : (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X)) ⟶ A)
      (p : (sectionPairPresheaf (schemeStackMap i) ((sliceForgetFunctor hX A).obj (Over.mk a))
        DM[U.curve] DM[z.1]).obj (op (identityChart (AlgSpace.ofScheme.obj z.1)))),
      a.φ.hom = yoneda.map i ∧ HEq a.iso l ∧
      p.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) ∧
      ∀ x : L.val.obj (op (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))),
      etaleSectionPullbackPub (schemeStackMap i) DM[U.curve] DM[z.1] U.etaleLine
        ((sliceForgetFunctor hX A).obj (Over.mk a)) _ p
        (((Φ.hom.val.app (op (Over.mk a))).hom x)) =
      (((etaleModuleTwoIso l hX DM[z.1]).hom.app L ≫ nodalLineAtTest hX L U b i).val.app
        (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
          (etaleSectionPullbackPub z.2.val hX DM[z.1] L (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X)) _
            (chartIdentityPair hX (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))) x) := by
  intro A Φ
  obtain ⟨b, hb⟩ := nodalSliceComparison hX U.toCurve hu d L U.etaleLine Φ
  refine ⟨b, ?_⟩
  intro z i _ l
  obtain ⟨a, p, ha, hl, hp, hq⟩ := nodalSlicePair hX U.toCurve hu z.2.val z.2.property i l
  refine ⟨a, p, ha, hl, hp, ?_⟩
  intro x
  let Z : Site(X) := ⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩
  let W := identityChart (AlgSpace.ofScheme.obj z.1)
  let Y := (sliceForgetFunctor hX A).obj (Over.mk a)
  let idZ : EtaleSiteHom Z Z := 𝟙 Z
  let s : (sectionPairPresheaf U.toCurve Z hX DM[U.curve]).obj (op Y) :=
    ⟨𝟙 Z.V, idZ.iso.symm ≪≫ a.iso⟩
  exact nodalSliceTest hX U L b i l Z Y W s p (chartIdentityPair hX Z) hq x _
    (hb (Over.mk a) x)

end HodgeAtoms

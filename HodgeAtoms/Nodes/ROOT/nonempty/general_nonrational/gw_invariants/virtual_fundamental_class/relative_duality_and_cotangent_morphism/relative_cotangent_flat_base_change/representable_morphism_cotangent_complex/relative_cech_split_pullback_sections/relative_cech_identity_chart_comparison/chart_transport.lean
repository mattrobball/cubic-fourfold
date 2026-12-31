module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.etale_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe w v u

variable {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)

attribute [local instance] CategoryTheory.uliftCategory

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

/-- Two section pairs agree when their space maps agree and their 2-cells agree at every point. -/
private theorem sectionPair_ext_of_app
    (g : StackInGroupoids.Hom Y X) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {s₁ s₂ : (sectionPairPresheaf g V hX hY).obj (op T)} (h1 : s₁.1 = s₂.1)
    (h2 : ∀ (Q : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : T.V.obj.obj Q.as),
      HEq ((s₁.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))
        ((s₂.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))) : s₁ = s₂ := by
  obtain ⟨a, α⟩ := s₁
  obtain ⟨b, β⟩ := s₂
  change a = b at h1
  subst h1
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Iso.ext; apply Pseudofunctor.StrongTrans.homCategory.ext; intro Q
  apply Cat.Hom₂.ext; ext x; rcases x with ⟨⟨x⟩⟩
  exact eq_of_heq (h2 Q x)

/-- Composing with the image of an arrow of a discrete category changes nothing. -/
private theorem discrete_map_comp_heq {A : Type u} {C : Type w} [Category.{v} C]
    (F : ULift.{u + 1} (Discrete A) ⥤ C) {a b : ULift.{u + 1} (Discrete A)} (δ : a ⟶ b) {z : C}
    (k : F.obj b ⟶ z) : HEq (F.map δ ≫ k) k := by
  rcases a with ⟨⟨a⟩⟩
  rcases b with ⟨⟨b⟩⟩
  have h : a = b := Discrete.eq_of_hom δ
  subst h
  have h1 : δ = 𝟙 _ := Subsingleton.elim _ _
  rw [h1, F.map_id, Category.id_comp]

/-- The pointwise inverse 2-cell of a map of charts. -/
private theorem etaleSiteHom_α_inv {c c' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (d : c' ⟶ c) (Q : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : c'.V.obj.obj Q) :
    (d.α Q x).inv = (d.iso.inv.as.app ⟨Q⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
  congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
    (Pseudofunctor.StrongTrans.isoApp_inv d.iso ⟨Q⟩)

/-- The restriction of a section pair along a map of charts, as a pasting of 2-cells. -/
private noncomputable def sectionPairRestrict (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c c' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : c' ⟶ c)
    (s : (sectionPairPresheaf aug W hX hY).obj (op c)) :
    (sectionPairPresheaf aug W hX hY).obj (op c') :=
  ⟨d.φ ≫ s.1,
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (Pseudofunctor.ofPresheafMapComp d.φ.hom s.1.hom) W.v ≪≫
      Pseudofunctor.StrongTrans.associator (Pseudofunctor.ofPresheafMap d.φ.hom) (Pseudofunctor.ofPresheafMap s.1.hom) W.v ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (Pseudofunctor.ofPresheafMap d.φ.hom) s.2 ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d.iso aug ≪≫
        Pseudofunctor.StrongTrans.associator (Pseudofunctor.ofPresheafMap d.φ.hom) c.v aug).symm⟩

/-- The postcomposition of a section pair with a map of charts, as a pasting of 2-cells. -/
private noncomputable def sectionPairPost (aug : StackInGroupoids.Hom Y X)
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : V ⟶ W)
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug V hX hY).obj (op c)) :
    (sectionPairPresheaf aug W hX hY).obj (op c) :=
  ⟨s.1 ≫ k.φ,
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (Pseudofunctor.ofPresheafMapComp s.1.hom k.φ.hom) W.v ≪≫
      Pseudofunctor.StrongTrans.associator (Pseudofunctor.ofPresheafMap s.1.hom) (Pseudofunctor.ofPresheafMap k.φ.hom) W.v ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (Pseudofunctor.ofPresheafMap s.1.hom) k.iso.symm ≪≫ s.2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sectionPairRestrict_eq (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c c' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : c' ⟶ c)
    (s : (sectionPairPresheaf aug W hX hY).obj (op c)) :
    (sectionPairPresheaf aug W hX hY).map d.op s = sectionPairRestrict hX hY aug d s := by
  refine sectionPair_ext_of_app hX hY aug W c'
    (sectionPairPresheaf_map_fst aug hX hY W d s) ?_
  intro Q x
  refine (sectionPairPresheaf_map_snd_hom_app aug hX hY W d s Q (ULift.up (Discrete.mk x))).trans ?_
  let μ := ((Pseudofunctor.ofPresheafMapComp d.φ.hom s.1.hom).hom.as.app Q).toNatTrans.app
    (ULift.up (Discrete.mk x))
  let r := (d.iso.inv.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x))
  let k := (s.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk (d.φ.hom.app Q.as x))) ≫
        (aug.app Q).toFunctor.map r
  have key : ((sectionPairRestrict hX hY aug d s).2.hom.as.app Q).toNatTrans.app
      (ULift.up (Discrete.mk x)) = (W.v.app Q).toFunctor.map μ ≫ 𝟙 _ ≫
        (s.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk (d.φ.hom.app Q.as x))) ≫
        𝟙 _ ≫ (aug.app Q).toFunctor.map r := rfl
  rw [key, Category.id_comp, Category.id_comp]
  refine (heq_of_eq ?_).trans (discrete_map_comp_heq (W.v.app Q).toFunctor μ k).symm
  exact congrArg (fun m => (s.2.hom.as.app Q).toNatTrans.app
    (ULift.up (Discrete.mk (d.φ.hom.app Q.as x))) ≫ (aug.app Q).toFunctor.map m)
    (etaleSiteHom_α_inv d Q.as x)

set_option backward.isDefEq.respectTransparency false in
private theorem sectionPairPost_eq (aug : StackInGroupoids.Hom Y X)
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : V ⟶ W)
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug V hX hY).obj (op c)) :
    ((sectionPairFunctor aug hX hY).map k).hom.app (op c) s = sectionPairPost hX hY aug k s := by
  refine sectionPair_ext_of_app hX hY aug W c
    (sectionPairFunctor_map_fst aug hX hY k c s) ?_
  intro Q x
  refine (heq_of_eq (sectionPairFunctor_map_snd_hom_app aug hX hY k c s Q
    (ULift.up (Discrete.mk x)))).trans ?_
  let μ := ((Pseudofunctor.ofPresheafMapComp s.1.hom k.φ.hom).hom.as.app Q).toNatTrans.app
    (ULift.up (Discrete.mk x))
  let r := (k.iso.inv.as.app Q).toNatTrans.app (ULift.up (Discrete.mk (s.1.hom.app Q.as x))) ≫
    (s.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x))
  have key : ((sectionPairPost hX hY aug k s).2.hom.as.app Q).toNatTrans.app
      (ULift.up (Discrete.mk x)) = (W.v.app Q).toFunctor.map μ ≫ 𝟙 _ ≫ r := rfl
  rw [key, Category.id_comp]
  refine (heq_of_eq ?_).trans (discrete_map_comp_heq (W.v.app Q).toFunctor μ r).symm
  exact congrArg (· ≫ (s.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)))
    (etaleSiteHom_α_inv k Q.as (s.1.hom.app Q.as x))

set_option backward.isDefEq.respectTransparency false in
/-- At the identity chart of `c`, a section pair is the pasting of its space map with
the identity pair of the target chart. -/
private theorem identityPair_paste (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug W hX hY).obj (op c)) :
    let hc := algebraicSpace_isDeligneMumford c.V
    let hW := algebraicSpace_isDeligneMumford W.V
    let T := identityChart c.V
    let a := etaleCompositeSectionPair aug c.v hX hY hc W c T s (chartIdentityPair hY c)
    let b := etaleCompositeSectionPair (X := X) (Y := ofAlgSpace W.V) (Z := ofAlgSpace c.V)
      W.v (Pseudofunctor.ofPresheafMap s.1.hom) hX hW hc W (identityChart W.V) T (chartIdentityPair hX W) (spSectionPair s.1)
    (⟨a.1, a.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v (Iso.refl _).symm⟩ :
      (sectionPairPresheaf (X := X) (X' := ofAlgSpace c.V) (c.v.vcomp aug) W hX hc).obj (op T)) =
    ⟨b.1, b.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v s.2.symm.symm⟩ := by
  intro hc hW T a b
  refine sectionPair_ext_of_app hX hc (c.v.vcomp aug) W T ?_ ?_
  · change (chartIdentityPair hY c).1 ≫ s.1 = (spSectionPair s.1).1 ≫ (chartIdentityPair hX W).1
    rw [chartIdentityPair_fst, chartIdentityPair_fst]
    exact (slicePair_square s.1 (identityChart W.V) T (spSectionPair s.1)).symm
  intro Q x
  obtain ⟨δ, hδ⟩ := chartIdentityPair_snd_app hY c Q x
  obtain ⟨η, hη⟩ := chartIdentityPair_snd_app hX W Q ((spSectionPair s.1).1.hom.app Q.as x)
  let y := (T.v.app Q).toFunctor.obj (ULift.up (Discrete.mk x))
  let k := (s.2.hom.as.app Q).toNatTrans.app y
  let ν := ((spSectionPair s.1).2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x))
  have ha : (a.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)) ≫ 𝟙 _ =
      (W.v.app Q).toFunctor.map (((Pseudofunctor.ofPresheafMap s.1.hom).app Q).toFunctor.map δ) ≫ k := by
    rw [etaleCompositeSectionPair_snd_app, hδ, Category.comp_id]
    exact ((s.2.hom.as.app Q).toNatTrans.naturality δ).symm
  have hb : (b.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)) ≫ k =
      (W.v.app Q).toFunctor.map η ≫ (W.v.app Q).toFunctor.map ν ≫ k := by
    rw [etaleCompositeSectionPair_snd_app, hη, Category.assoc]
  exact ((heq_of_eq ha).trans (discrete_map_comp_heq (W.v.app Q).toFunctor _ k)).trans
    ((heq_of_eq hb).trans ((discrete_map_comp_heq (W.v.app Q).toFunctor η
      ((W.v.app Q).toFunctor.map ν ≫ k)).trans
      (discrete_map_comp_heq (W.v.app Q).toFunctor ν k))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The identity pair of a chart, postcomposed with a map of charts, is a pasting. -/
private theorem identityPair_map {c c' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (d : c' ⟶ c) :
    let hc := algebraicSpace_isDeligneMumford c.V
    let hc' := algebraicSpace_isDeligneMumford c'.V
    let T := identityChart c'.V
    let b := etaleCompositeSectionPair (X := Y) (Y := ofAlgSpace c.V) (Z := ofAlgSpace c'.V)
      c.v (Pseudofunctor.ofPresheafMap d.φ.hom) hY hc hc' c (identityChart c.V) T (chartIdentityPair hY c)
      (spSectionPair d.φ)
    ((sectionPairFunctor (X := Y) (X' := ofAlgSpace c'.V) c'.v hY hc').map d).hom.app (op T)
        (chartIdentityPair hY c') =
      ⟨b.1, b.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T.v d.iso.symm⟩ := by
  intro hc hc' T b
  refine sectionPair_ext_of_app hY hc' c'.v c T ?_ ?_
  · refine (sectionPairFunctor_map_fst _ hY hc' d _ _).trans ?_
    change (chartIdentityPair hY c').1 ≫ d.φ = (spSectionPair d.φ).1 ≫ (chartIdentityPair hY c).1
    rw [chartIdentityPair_fst, chartIdentityPair_fst]
    exact (slicePair_square d.φ (identityChart c.V) T (spSectionPair d.φ)).symm
  intro Q x
  obtain ⟨δ, hδ⟩ := chartIdentityPair_snd_app hY c' Q x
  obtain ⟨η, hη⟩ := chartIdentityPair_snd_app hY c Q ((spSectionPair d.φ).1.hom.app Q.as x)
  let y := (T.v.app Q).toFunctor.obj (ULift.up (Discrete.mk x))
  let k := (d.iso.inv.as.app Q).toNatTrans.app y
  let ν := ((spSectionPair d.φ).2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x))
  have hb : (b.2.hom.as.app Q).toNatTrans.app (ULift.up (Discrete.mk x)) ≫ k =
      (c.v.app Q).toFunctor.map η ≫ (c.v.app Q).toFunctor.map ν ≫ k := by
    rw [etaleCompositeSectionPair_snd_app, hη, Category.assoc]
  have ha := (sectionPairFunctor_map_snd_hom_app (X := Y) (X' := ofAlgSpace c'.V) c'.v hY hc' d T
    (chartIdentityPair hY c') Q (ULift.up (Discrete.mk x))).trans
      ((congrArg₂ (· ≫ ·) (etaleSiteHom_α_inv d Q.as _) hδ).trans ((d.iso.inv.as.app Q).toNatTrans.naturality δ).symm)
  exact ((heq_of_eq ha).trans (discrete_map_comp_heq (c.v.app Q).toFunctor
      (((Pseudofunctor.ofPresheafMap d.φ.hom).app Q).toFunctor.map δ) k)).trans
    ((heq_of_eq hb).trans ((discrete_map_comp_heq (c.v.app Q).toFunctor η
      ((c.v.app Q).toFunctor.map ν ≫ k)).trans
      (discrete_map_comp_heq (c.v.app Q).toFunctor ν k))).symm

/-- A section of the étale pullback along a map of algebraic spaces, viewed as a chart section
of the module pullback along that map. -/
noncomputable def ofEtaleSection {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    (w : ↥(((etalePullback (X := ofAlgSpace B) (Y := ofAlgSpace A) (algebraicSpace_isDeligneMumford B)
      (algebraicSpace_isDeligneMumford A) (Pseudofunctor.ofPresheafMap q.hom)).obj N).val.obj
        (op (identityChart A)))) :
    chartSections ((spModPb q).obj N) := w

theorem ofEtaleSection_bijective {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) :
    Function.Bijective (ofEtaleSection q N) := Function.bijective_id

theorem ofEtaleSection_pullback {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) (z : chartSections N) :
    ofEtaleSection q N (etaleSectionPullbackPub (X := ofAlgSpace B) (X' := ofAlgSpace A)
      (Pseudofunctor.ofPresheafMap q.hom) (algebraicSpace_isDeligneMumford B)
      (algebraicSpace_isDeligneMumford A) N (identityChart B) (identityChart A)
      (spSectionPair q) z) = spSectionPullback q z :=
  (spSectionPullback_eq_etaleSectionPullback q z).symm

/-- Transport along a reflexive equality of space maps changes nothing. -/
theorem spCongr_refl_app {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B) (h : q = q)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    (w : chartSections ((spModPb q).obj N)) :
    ((spCongr h).hom.app N).val.app (op (identityChart A)) w = w := by
  rw [spCongr_eq, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Stacks.AlgebraicGeometry.Space.sheafOfModules_id_val_app_apply]

private theorem spPull_eq_of_comp {A B C : Spaces.AlgSpace.{u}} (q : A ⟶ B) (r : B ⟶ C)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing C)))
    (w : chartSections ((spModPb (q ≫ r)).obj N)) (z : chartSections ((spModPb r).obj N))
    (h : ((spCompIso q r).hom.app N).val.app (op (identityChart A)) w =
      spSectionPullback q z) :
    w = spPull N q rfl z := by
  rw [spPull_eq, inv_app_of_hom_app (spCompIso q r) N _ w _ h, spCongr_refl_app]

/-- The composition comparison of space maps is the comparison attached to the 2-cell. -/
private theorem spCompIso_app_eq {A B C : Spaces.AlgSpace.{u}} (q : A ⟶ B) (r : B ⟶ C)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing C)))
    (w : ↥(((etalePullback (X := ofAlgSpace C) (Y := ofAlgSpace A) (algebraicSpace_isDeligneMumford C)
      (algebraicSpace_isDeligneMumford A) (Pseudofunctor.ofPresheafMap (q ≫ r).hom)).obj N).val.obj
        (op (identityChart A)))) :
    ((spCompIso q r).hom.app N).val.app (op (identityChart A)) (ofEtaleSection (q ≫ r) N w) =
      (etaleCellIso (X := ofAlgSpace C) (Y := ofAlgSpace B) (P := ofAlgSpace A)
        (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
        (algebraicSpace_isDeligneMumford A) (Pseudofunctor.ofPresheafMap r.hom)
        (Pseudofunctor.ofPresheafMap q.hom)
        (Pseudofunctor.ofPresheafMapComp q.hom r.hom) N).hom.val.app
          (op (identityChart A)) w := by
  rw [etaleCellIso_eq (X := ofAlgSpace C) (Y := ofAlgSpace B) (P := ofAlgSpace A)
    (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) (Pseudofunctor.ofPresheafMap r.hom)
    (Pseudofunctor.ofPresheafMap q.hom) (Pseudofunctor.ofPresheafMapComp q.hom r.hom) N,
    spCompIso_eq]
  rfl

/-- A section whose image under the composition comparison is a chart pullback is the
corresponding chart pullback along the composite. -/
private theorem spPull_eq_of_cell {A B C : Spaces.AlgSpace.{u}} (q : A ⟶ B) (r : B ⟶ C)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing C)))
    (w : ↥(((etalePullback (X := ofAlgSpace C) (Y := ofAlgSpace A) (algebraicSpace_isDeligneMumford C)
      (algebraicSpace_isDeligneMumford A) (Pseudofunctor.ofPresheafMap (q ≫ r).hom)).obj N).val.obj
        (op (identityChart A))))
    (z : ↥(((etalePullback (X := ofAlgSpace C) (Y := ofAlgSpace B) (algebraicSpace_isDeligneMumford C)
      (algebraicSpace_isDeligneMumford B) (Pseudofunctor.ofPresheafMap r.hom)).obj N).val.obj
        (op (identityChart B))))
    (h : (etaleCellIso (X := ofAlgSpace C) (Y := ofAlgSpace B) (P := ofAlgSpace A)
        (algebraicSpace_isDeligneMumford C) (algebraicSpace_isDeligneMumford B)
        (algebraicSpace_isDeligneMumford A) (Pseudofunctor.ofPresheafMap r.hom)
        (Pseudofunctor.ofPresheafMap q.hom)
        (Pseudofunctor.ofPresheafMapComp q.hom r.hom) N).hom.val.app
          (op (identityChart A)) w =
      etaleSectionPullbackPub (X := ofAlgSpace B) (X' := ofAlgSpace A)
        (Pseudofunctor.ofPresheafMap q.hom) (algebraicSpace_isDeligneMumford B)
        (algebraicSpace_isDeligneMumford A)
        ((etalePullback (X := ofAlgSpace C) (Y := ofAlgSpace B) (algebraicSpace_isDeligneMumford C)
      (algebraicSpace_isDeligneMumford B) (Pseudofunctor.ofPresheafMap r.hom)).obj N)
        (identityChart B) (identityChart A) (spSectionPair q) z) :
    ofEtaleSection (q ≫ r) N w = spPull N q rfl (ofEtaleSection r N z) := by
  refine spPull_eq_of_comp q r N _ _ ?_
  exact (spCompIso_app_eq q r N w).trans (h.trans
    (spSectionPullback_eq_etaleSectionPullback q (ofEtaleSection r N z)).symm)

/-- Sections over a chart `c` of a pullback along `aug`, viewed as sections of the pullback
of the chart restriction at `W` along the space map of a section pair. -/
noncomputable def chartTransport (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug W hX hY).obj (op c))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (y : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartSections ((spModPb (A := c.V) (B := W.V) s.1).obj ((etalePullback (Y := ofAlgSpace W.V) hX
        (algebraicSpace_isDeligneMumford W.V) W.v).obj M)) :=
  ofEtaleSection (A := c.V) (B := W.V) s.1 ((etalePullback (Y := ofAlgSpace W.V) hX
      (algebraicSpace_isDeligneMumford W.V) W.v).obj M)
    ((etaleSquareIso (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
      (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
      (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M).hom.val.app (op (identityChart c.V))
      (etaleSectionPullbackPub (X' := ofAlgSpace c.V) c.v hY
        (algebraicSpace_isDeligneMumford c.V) ((etalePullback hX hY aug).obj M) c
        (identityChart c.V) (chartIdentityPair hY c) y))

theorem chartTransport_bijective (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug W hX hY).obj (op c))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    Function.Bijective (chartTransport hX hY aug s M) := by
  have h := (ofEtaleSection_bijective (A := c.V) (B := W.V) s.1
    ((etalePullback (Y := ofAlgSpace W.V) hX
      (algebraicSpace_isDeligneMumford W.V) W.v).obj M)).comp
    ((sectionEquivOfIso (op (identityChart c.V)) (etaleSquareIso (P := ofAlgSpace c.V)
      (Q := ofAlgSpace W.V) hX hY (algebraicSpace_isDeligneMumford c.V)
      (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
      (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M)).bijective.comp
    (chartIdentityPair_pullback_bijective hY c ((etalePullback hX hY aug).obj M)))
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp h
  rw [chartTransport]
  exact congrArg _ (sectionEquivOfIso_apply _ _ _)

/-- The transport of a pulled-back section is the pullback of its restriction to the chart. -/
theorem chartTransport_pullback (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug W hX hY).obj (op c))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (x : ↥(M.val.obj (op W))) :
    chartTransport hX hY aug s M (etaleSectionPullbackPub aug hX hY M W c s x) =
      spSectionPullback (A := c.V) (B := W.V) s.1
        (etaleSectionPullbackPub (X' := ofAlgSpace W.V) W.v hX
        (algebraicSpace_isDeligneMumford W.V) M W (identityChart W.V)
        (chartIdentityPair hX W) x) := by
  rw [chartTransport]
  refine (congrArg (ofEtaleSection (A := c.V) (B := W.V) s.1
    ((etalePullback (Y := ofAlgSpace W.V) hX (algebraicSpace_isDeligneMumford W.V) W.v).obj M))
    (etaleSquareIso_eval (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
    (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
    (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M W c (identityChart W.V) (identityChart c.V)
    s (chartIdentityPair hY c) (chartIdentityPair hX W) (spSectionPair (A := c.V) (B := W.V) s.1)
    (identityPair_paste hX hY aug s) x)).trans ?_
  exact ofEtaleSection_pullback (A := c.V) (B := W.V) s.1 _ _

/-- Transport commutes with restriction along a map of charts. -/
private theorem chartTransport_restrict_aux (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c c' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : c' ⟶ c)
    (s : (sectionPairPresheaf aug W hX hY).obj (op c))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (y : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartTransport hX hY aug (sectionPairRestrict hX hY aug d s) M
        (((etalePullback hX hY aug).obj M).val.map d.op y) =
      spPull ((etalePullback (Y := ofAlgSpace W.V) hX (algebraicSpace_isDeligneMumford W.V)
        W.v).obj M) d.φ rfl (chartTransport hX hY aug s M y) := by
  unfold chartTransport
  refine spPull_eq_of_cell (A := c'.V) (B := c.V) (C := W.V) d.φ s.1 _ _ _ ?_
  exact etaleSquareIso_restrict_eval (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V)
    (P' := ofAlgSpace c'.V) hX hY (algebraicSpace_isDeligneMumford c.V)
    (algebraicSpace_isDeligneMumford W.V) (algebraicSpace_isDeligneMumford c'.V) aug c.v W.v
    (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm (Pseudofunctor.ofPresheafMap d.φ.hom) d.iso
    (r' := Pseudofunctor.ofPresheafMap (sectionPairRestrict hX hY aug d s).1.hom)
    (Pseudofunctor.ofPresheafMapComp d.φ.hom s.1.hom)
    (sectionPairRestrict hX hY aug d s).2.symm
    (cell_condition_symm _ _ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
      (Pseudofunctor.ofPresheafMap d.φ.hom) s.2)
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d.iso aug ≪≫
        Pseudofunctor.StrongTrans.associator (Pseudofunctor.ofPresheafMap d.φ.hom) c.v aug)) M d
    (identityChart c.V) (identityChart c'.V) (chartIdentityPair hY c) (chartIdentityPair hY c')
    (spSectionPair d.φ) (identityPair_map hY d) y

/-- Transport for a postcomposed section pair, on a pulled-back section, only depends on the
section over the smaller chart. -/
private theorem chartTransport_post_aux (aug : StackInGroupoids.Hom Y X)
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : V ⟶ W)
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug V hX hY).obj (op c))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (x : ↥(M.val.obj (op V))) :
    chartTransport hX hY aug (sectionPairPost hX hY aug k s) M
        (etaleSectionPullbackPub aug hX hY M V c s x) =
      spPull ((etalePullback (Y := ofAlgSpace W.V) hX (algebraicSpace_isDeligneMumford W.V)
        W.v).obj M) (A := c.V) (B := V.V) s.1 rfl
        (ofEtaleSection k.φ ((etalePullback (Y := ofAlgSpace W.V) hX
            (algebraicSpace_isDeligneMumford W.V) W.v).obj M)
          ((etaleCellIso (Y := ofAlgSpace W.V) (P := ofAlgSpace V.V) hX
            (algebraicSpace_isDeligneMumford W.V) (algebraicSpace_isDeligneMumford V.V) W.v
            (Pseudofunctor.ofPresheafMap k.φ.hom) k.iso M).hom.val.app (op (identityChart V.V))
            (etaleSectionPullbackPub (X' := ofAlgSpace V.V) V.v hX
              (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V)
              (chartIdentityPair hX V) x))) := by
  rw [chartTransport]
  refine spPull_eq_of_cell (A := c.V) (B := V.V) (C := W.V) s.1 k.φ _ _ _ ?_
  exact etaleSquareIso_post_eval (P := ofAlgSpace c.V) (Q := ofAlgSpace V.V)
    (Q' := ofAlgSpace W.V) hX hY (algebraicSpace_isDeligneMumford c.V)
    (algebraicSpace_isDeligneMumford V.V) (algebraicSpace_isDeligneMumford W.V) aug c.v V.v
    (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm W.v (Pseudofunctor.ofPresheafMap k.φ.hom)
    k.iso (r' := Pseudofunctor.ofPresheafMap (sectionPairPost hX hY aug k s).1.hom)
    (Pseudofunctor.ofPresheafMapComp s.1.hom k.φ.hom)
    (sectionPairPost hX hY aug k s).2.symm
    (cell_condition_symm _ _ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
      (Pseudofunctor.ofPresheafMap s.1.hom) k.iso.symm) s.2.symm) M V c (identityChart V.V)
    (identityChart c.V) s (chartIdentityPair hY c) (chartIdentityPair hX V)
    (spSectionPair (A := c.V) (B := V.V) s.1) (identityPair_paste hX hY aug s) x

/-- Transport commutes with restriction along a map of charts. -/
theorem chartTransport_restrict (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c c' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : c' ⟶ c)
    (s : (sectionPairPresheaf aug W hX hY).obj (op c))
    (s' : (sectionPairPresheaf aug W hX hY).obj (op c'))
    (hs : s' = (sectionPairPresheaf aug W hX hY).map d.op s) (h : d.φ ≫ s.1 = s'.1)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (y : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartTransport hX hY aug s' M (((etalePullback hX hY aug).obj M).val.map d.op y) =
      spPull ((etalePullback (Y := ofAlgSpace W.V) hX (algebraicSpace_isDeligneMumford W.V)
        W.v).obj M) d.φ h (chartTransport hX hY aug s M y) := by
  rw [sectionPairRestrict_eq] at hs
  subst hs
  exact chartTransport_restrict_aux hX hY aug d s M y

/-- Transport for a postcomposed section pair, on a pulled-back section, only depends on the
section over the smaller chart. -/
theorem chartTransport_post (aug : StackInGroupoids.Hom Y X)
    {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : V ⟶ W)
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug V hX hY).obj (op c))
    (s' : (sectionPairPresheaf aug W hX hY).obj (op c))
    (hs : s' = ((sectionPairFunctor aug hX hY).map k).hom.app (op c) s) (h : s.1 ≫ k.φ = s'.1)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (x : ↥(M.val.obj (op V))) :
    chartTransport hX hY aug s' M (etaleSectionPullbackPub aug hX hY M V c s x) =
      spPull ((etalePullback (Y := ofAlgSpace W.V) hX (algebraicSpace_isDeligneMumford W.V)
        W.v).obj M) s.1 h
        (ofEtaleSection k.φ ((etalePullback (Y := ofAlgSpace W.V) hX
            (algebraicSpace_isDeligneMumford W.V) W.v).obj M)
          ((etaleCellIso (Y := ofAlgSpace W.V) (P := ofAlgSpace V.V) hX
            (algebraicSpace_isDeligneMumford W.V) (algebraicSpace_isDeligneMumford V.V) W.v
            (Pseudofunctor.ofPresheafMap k.φ.hom) k.iso M).hom.val.app (op (identityChart V.V))
            (etaleSectionPullbackPub (X' := ofAlgSpace V.V) V.v hX
              (algebraicSpace_isDeligneMumford V.V) M V (identityChart V.V)
              (chartIdentityPair hX V) x))) := by
  rw [sectionPairPost_eq] at hs
  subst hs
  exact chartTransport_post_aux hX hY aug k s M x

theorem ofEtaleSection_add {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) (y w) :
    ofEtaleSection q N (y + w) = ofEtaleSection q N y + ofEtaleSection q N w := by rfl

theorem ofEtaleSection_smul {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    (b : (ringCatSheaf (spRing A)).obj.obj (op (identityChart A))) (y) :
    ofEtaleSection q N (b • y) = b • ofEtaleSection q N y := by rfl

theorem chartTransport_eq (aug : StackInGroupoids.Hom Y X)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {c : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf aug W hX hY).obj (op c))
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (y : ↥(((etalePullback hX hY aug).obj M).val.obj (op c))) :
    chartTransport hX hY aug s M y =
      ofEtaleSection (A := c.V) (B := W.V) s.1 ((etalePullback (Y := ofAlgSpace W.V) hX
          (algebraicSpace_isDeligneMumford W.V) W.v).obj M)
        ((etaleSquareIso (P := ofAlgSpace c.V) (Q := ofAlgSpace W.V) hX hY
          (algebraicSpace_isDeligneMumford c.V) (algebraicSpace_isDeligneMumford W.V) aug c.v W.v
          (Pseudofunctor.ofPresheafMap s.1.hom) s.2.symm M).hom.val.app (op (identityChart c.V))
          (etaleSectionPullbackPub (X' := ofAlgSpace c.V) c.v hY
            (algebraicSpace_isDeligneMumford c.V) ((etalePullback hX hY aug).obj M) c
            (identityChart c.V) (chartIdentityPair hY c) y)) := by
  rw [chartTransport]

end HodgeAtoms.Stack

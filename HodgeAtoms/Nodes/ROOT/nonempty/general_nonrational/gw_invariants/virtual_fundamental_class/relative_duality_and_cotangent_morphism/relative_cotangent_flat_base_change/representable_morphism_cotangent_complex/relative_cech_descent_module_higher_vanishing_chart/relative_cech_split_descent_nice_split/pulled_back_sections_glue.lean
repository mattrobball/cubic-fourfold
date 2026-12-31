module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.etale_covering_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.pair_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.pair_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

/-- The associativity of pullback of modules along three maps of spaces, with the transports along
equalities of composites, on the inverse comparisons. -/
private theorem pullbackComparison_assoc {A B C E : AlgSpace.{u}} (b : A ⟶ B) (t : B ⟶ C)
    (q : C ⟶ E) (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing E))) {t' : A ⟶ C}
    {s : B ⟶ E} {s' : A ⟶ E} (hb : b ≫ t = t') (h : t ≫ q = s) (h' : t' ≫ q = s')
    (hs : b ≫ s = s') :
    (spModPb b).map ((spCompIso t q).inv.app N ≫ (spCongr h).hom.app N) ≫
        (spCompIso b s).inv.app N ≫ (spCongr hs).hom.app N =
      (spCompIso b t).inv.app ((spModPb q).obj N) ≫ (spCongr hb).hom.app ((spModPb q).obj N) ≫
        (spCompIso t' q).inv.app N ≫ (spCongr h').hom.app N := by
  subst hb h hs
  rw [← cancel_epi ((spModPb b).map ((spCompIso t q).hom.app N)),
    ← cancel_epi ((spCompIso b (t ≫ q)).hom.app N)]
  apply pairPull_hom_ext (b ≫ t ≫ q) N
  intro W U p y
  obtain ⟨V₁, p₁, p₂, hp⟩ := exists_spacePair_factor_of_eq rfl p
  obtain ⟨V₂, c₁, c₂, hc⟩ := exists_spacePair_factor_of_eq rfl p₂
  obtain ⟨d, hd⟩ := exists_spacePair_comp (rfl : b ≫ t = b ≫ t) p₁ c₁
  have e₁ := pairPull_comp b (t ≫ q) N p₁ p₂ p hp y
  have e₂ := (pairPull_naturality b ((spCompIso t q).hom.app N) p₁
    (pairPull (t ≫ q) N p₂ y)).trans (congrArg (pairPull b _ p₁) (pairPull_comp t q N c₁ c₂ p₂ hc y))
  have e₃ := (congrArg (((spModPb b).map ((spCompIso t q).hom.app N)).val.app (op U)) e₁).trans e₂
  have l₁ := (pairPull_naturality b ((spCompIso t q).inv.app N ≫ (spCongr rfl).hom.app N) p₁
    (pairPull t ((spModPb q).obj N) c₁ (pairPull q N c₂ y))).trans
      (congrArg (pairPull b _ p₁) (pairPull_comp_inv t rfl N c₁ c₂ p₂ hc y))
  have l₂ := pairPull_comp_inv b rfl N p₁ p₂ p hp y
  have r₁ := pairPull_comp_inv b rfl ((spModPb q).obj N) p₁ c₁ d hd.symm (pairPull q N c₂ y)
  have r₂ := pairPull_comp_inv (b ≫ t) h' N d c₂ p
    ((congrArg (· ≫ c₂.1) hd).trans ((Category.assoc _ _ _).trans
      ((congrArg (p₁.1 ≫ ·) hc).trans hp))) y
  refine Eq.trans (b := pairPull (b ≫ t ≫ q) N p y) ?_ (Eq.symm ?_)
  · exact (congrArg (fun z => ((spCongr rfl).hom.app N).val.app (op U)
      (((spCompIso b (t ≫ q)).inv.app N).val.app (op U) (((spModPb b).map
        ((spCompIso t q).inv.app N ≫ (spCongr rfl).hom.app N)).val.app (op U) z))) e₃).trans
      ((congrArg (fun z => ((spCongr rfl).hom.app N).val.app (op U)
        (((spCompIso b (t ≫ q)).inv.app N).val.app (op U) z)) l₁).trans l₂)
  · exact (congrArg (fun z => ((spCongr h').hom.app N).val.app (op U)
      (((spCompIso (b ≫ t) q).inv.app N).val.app (op U)
        (((spCongr rfl).hom.app ((spModPb q).obj N)).val.app (op U)
          (((spCompIso b t).inv.app ((spModPb q).obj N)).val.app (op U) z)))) e₃).trans
      ((congrArg (fun z => ((spCongr h').hom.app N).val.app (op U)
        (((spCompIso (b ≫ t) q).inv.app N).val.app (op U) z)) r₁).trans r₂)

/-- Sections of an iterated pullback as sections of the pullback along the composite. -/
private noncomputable def compSections {B C E : AlgSpace.{u}} (t : B ⟶ C) (q : C ⟶ E)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing E))) {s : B ⟶ E} (h : t ≫ q = s) :
    chartSections ((spModPb t).obj ((spModPb q).obj N)) ≃ chartSections ((spModPb s).obj N) :=
  sectionEquivOfIso (op (identityChart B)) ((spCompIso t q).symm.app N ≪≫ (spCongr h).app N)

private theorem compSections_apply {B C E : AlgSpace.{u}} (t : B ⟶ C) (q : C ⟶ E)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing E))) {s : B ⟶ E} (h : t ≫ q = s)
    (z : chartSections ((spModPb t).obj ((spModPb q).obj N))) :
    compSections t q N h z = ((spCompIso t q).inv.app N ≫ (spCongr h).hom.app N).val.app
      (op (identityChart B)) z := by
  rw [compSections, sectionEquivOfIso_apply]
  rfl

private theorem spPull_compSections {A B C E : AlgSpace.{u}} (b : A ⟶ B) (t : B ⟶ C)
    (q : C ⟶ E) (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing E))) {t' : A ⟶ C}
    {s : B ⟶ E} {s' : A ⟶ E} (hb : b ≫ t = t') (h : t ≫ q = s) (h' : t' ≫ q = s')
    (hs : b ≫ s = s') (z : chartSections ((spModPb t).obj ((spModPb q).obj N))) :
    spPull N b hs (compSections t q N h z) =
      compSections t' q N h' (spPull ((spModPb q).obj N) b hb z) := by
  rw [compSections_apply, compSections_apply, spPull_eq, spPull_eq, spSectionPullback_naturality]
  exact ConcreteCategory.congr_hom (congrArg (fun a => a.val.app (op (identityChart A)))
    (pullbackComparison_assoc b t q N hb h h' hs)) (spSectionPullback b z)

/-- The étale chart of a space given by an étale map of spaces. -/
private abbrev etaleChart {A B : AlgSpace.{u}} (f : A ⟶ B) (hf : IsEtaleSpaceHom f) :
    AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor :=
  ⟨A, ofPresheafHom f.hom, (isEtaleSpaceHom_iff f).1 hf⟩

/-- A map of spaces over the base gives an arrow of charts. -/
private theorem exists_chartHom {B : AlgSpace.{u}}
    (U W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor) (l : U.V ⟶ W.V)
    (h : l.hom ≫ homOfStrongTrans W.v = homOfStrongTrans U.v) :
    ∃ k : U ⟶ W, EtaleSiteHom.φ k = l := by
  refine ⟨(⟨l, eqToIso ?_⟩ : EtaleSiteHom U W), rfl⟩
  apply strongTrans_ofPresheaf_ext
  rintro ⟨T⟩ ⟨⟨x⟩⟩
  exact (congrArg (fun k => k.app T x) h).symm

/-- The map of spaces of an arrow of charts lies over the base. -/
private theorem chartHom_comm {B : AlgSpace.{u}}
    {U W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor} (k : U ⟶ W) :
    (EtaleSiteHom.φ k).hom ≫ homOfStrongTrans W.v = homOfStrongTrans U.v := by
  ext T x
  exact (Discrete.eq_of_hom ((k.iso.hom.as.app (.mk T)).toNatTrans.app ⟨⟨x⟩⟩)).symm

/-- Arrows of charts of a space are determined by their maps of spaces. -/
private theorem chartHom_ext {B : AlgSpace.{u}}
    {U W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor} {k k' : U ⟶ W}
    (h : EtaleSiteHom.φ k = EtaleSiteHom.φ k') : k = k' := by
  refine EtaleSiteHom.ext_α h fun T x => ?_
  have : EtaleSiteHom.φ k = EtaleSiteHom.φ k' := h
  exact Subsingleton.helim (by rw [this]) _ _

/-- The section pair of an étale map of spaces at the identity chart of its source. -/
private noncomputable abbrev identityPair {A B : AlgSpace.{u}} (f : A ⟶ B)
    (hf : IsEtaleSpaceHom f) : SpacePair f (etaleChart f hf) (identityChart A) :=
  chartIdentityPair (Y := ofAlgSpace B) (algebraicSpace_isDeligneMumford B) (etaleChart f hf)

private theorem sliceMap_eq_homMk {A : AlgSpace.{u}}
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor) :
    sliceMap Q = (ObjectProperty.homMk (homOfStrongTrans Q.v) : Q.V ⟶ A) := by
  apply ObjectProperty.hom_ext
  ext T x
  rfl

/-- The space map of the identity section pair is the structure map of the identity chart. -/
private theorem identityPair_fst {A B : AlgSpace.{u}} (f : A ⟶ B) (hf : IsEtaleSpaceHom f) :
    (identityPair f hf).1 =
      (ObjectProperty.homMk (homOfStrongTrans (identityChart A).v) : (identityChart A).V ⟶ A) :=
  (chartIdentityPair_fst (Y := ofAlgSpace B) (algebraicSpace_isDeligneMumford B)
    (etaleChart f hf)).trans (sliceMap_eq_homMk (identityChart A))

private theorem spSectionPair_homMk {A' A : AlgSpace.{u}} (b : A' ⟶ A) :
    (spSectionPair b).1 ≫
        (ObjectProperty.homMk (homOfStrongTrans (identityChart A).v) : (identityChart A).V ⟶ A) =
      (ObjectProperty.homMk (homOfStrongTrans (identityChart A').v) :
        (identityChart A').V ⟶ A') ≫ b := by
  apply ObjectProperty.hom_ext
  exact spacePair_comm b (spSectionPair b)

private theorem identityPair_square {A' A B : AlgSpace.{u}} (b : A' ⟶ A) (f : A ⟶ B)
    (hf : IsEtaleSpaceHom f) (f' : A' ⟶ B) (hf' : IsEtaleSpaceHom f') :
    (spSectionPair b).1 ≫ (identityPair f hf).1 = (identityPair f' hf').1 ≫ b :=
  (congrArg ((spSectionPair b).1 ≫ ·) (identityPair_fst f hf)).trans
    ((spSectionPair_homMk b).trans (congrArg (· ≫ b) (identityPair_fst f' hf').symm))

private theorem identityPair_bijective {A B : AlgSpace.{u}} (f : A ⟶ B)
    (hf : IsEtaleSpaceHom f) (Q : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) :
    Function.Bijective (pairPull f Q (identityPair f hf)) := by
  have h := chartIdentityPair_pullback_bijective (Y := ofAlgSpace B)
    (algebraicSpace_isDeligneMumford B) (etaleChart f hf) Q
  have e : pairPull f Q (identityPair f hf) = _ := funext fun z => pairPull_eq f Q _ z
  rw [e]
  exact h

private theorem pairPull_map_chart {A B : AlgSpace.{u}} (f : A ⟶ B)
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor} (k : W' ⟶ W)
    (p : SpacePair f W' U) (y : ↥(Q.val.obj (op W))) :
    ∃ p' : SpacePair f W U, p'.1 = p.1 ≫ EtaleSiteHom.φ k ∧
      pairPull f Q p (Q.val.map k.op y) = pairPull f Q p' y := by
  have h₁ := sectionPairFunctor_map_fst (X := ofAlgSpace B) (X' := ofAlgSpace A)
    (Pseudofunctor.ofPresheafMap f.hom) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) k U p
  have h₂ := etaleSectionPullbackPub_map_chart (X := ofAlgSpace B) (X' := ofAlgSpace A)
    (Pseudofunctor.ofPresheafMap f.hom) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) Q k U p y
  refine ⟨_, h₁, ?_⟩
  exact (pairPull_eq f Q p _).trans (h₂.trans (pairPull_eq f Q _ y).symm)

section Values

variable {T E : AlgSpace.{u}} (q : T ⟶ E)
  (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing E)))

/-- Sections of a pulled-back module over an étale chart, as sections of the pullback to the space
of the chart. -/
private noncomputable def chartValue {T' : AlgSpace.{u}} (t : T' ⟶ T) (ht : IsEtaleSpaceHom t)
    {s : T' ⟶ E} (h : t ≫ q = s) :
    ↥(((spModPb q).obj N).val.obj (op (etaleChart t ht))) ≃ chartSections ((spModPb s).obj N) :=
  (Equiv.ofBijective _ (identityPair_bijective t ht ((spModPb q).obj N))).trans
    (compSections t q N h)

private theorem chartValue_apply {T' : AlgSpace.{u}} (t : T' ⟶ T) (ht : IsEtaleSpaceHom t)
    {s : T' ⟶ E} (h : t ≫ q = s) (y : ↥(((spModPb q).obj N).val.obj (op (etaleChart t ht)))) :
    chartValue q N t ht h y = compSections t q N h
      (pairPull t ((spModPb q).obj N) (identityPair t ht) y) := by
  rw [chartValue]
  rfl

private theorem chartValue_map {T'' T' : AlgSpace.{u}} (b : T'' ⟶ T') (t : T' ⟶ T)
    (ht : IsEtaleSpaceHom t) {s : T' ⟶ E} (h : t ≫ q = s) (t' : T'' ⟶ T)
    (ht' : IsEtaleSpaceHom t') {s' : T'' ⟶ E} (h' : t' ≫ q = s') (hb : b ≫ t = t')
    (hs : b ≫ s = s') (k : etaleChart t' ht' ⟶ etaleChart t ht) (hk : EtaleSiteHom.φ k = b)
    (y : ↥(((spModPb q).obj N).val.obj (op (etaleChart t ht)))) :
    spPull N b hs (chartValue q N t ht h y) =
      chartValue q N t' ht' h' (((spModPb q).obj N).val.map k.op y) := by
  obtain ⟨p', hp', e⟩ := pairPull_map_chart t' ((spModPb q).obj N) k (identityPair t' ht') y
  have hsq : (spSectionPair b).1 ≫ (identityPair t ht).1 = p'.1 :=
    (identityPair_square b t ht t' ht').trans
      ((congrArg ((identityPair t' ht').1 ≫ ·) hk.symm).trans hp'.symm)
  have e₁ := spPull_pairPull b hb ((spModPb q).obj N) (identityPair t ht) p' hsq y
  exact (congrArg (spPull N b hs) (chartValue_apply q N t ht h y)).trans
    ((spPull_compSections b t q N hb h h' hs _).trans
      ((congrArg (compSections t' q N h') (e₁.trans e.symm)).trans
        (chartValue_apply q N t' ht' h' _).symm))

end Values

private theorem module_isSheafFor {T : AlgSpace.{u}}
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (spRing T)))
    {c : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor} (R : Presieve c)
    (hR : Sieve.generate R ∈ etaleTopology (ofAlgSpace T).toSchPseudofunctor c) :
    Presieve.IsSheafFor (Q.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1}) R := by
  have h := (Presheaf.isSheaf_iff_isSheaf_forget _ Q.val.presheaf
    (CategoryTheory.forget AddCommGrpCat.{u + 1})).1 Q.isSheaf
  exact (Presieve.isSheafFor_iff_generate R).2 ((isSheaf_iff_isSheaf_of_type _ _).1 h _ hR)

private theorem module_map_comp {T : AlgSpace.{u}}
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (spRing T)))
    {a b c : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor} (k : a ⟶ b) (l : b ⟶ c)
    (y : ↥(Q.val.obj (op c))) : Q.val.map k.op (Q.val.map l.op y) = Q.val.map (k ≫ l).op y := by
  rw [op_comp, PresheafOfModules.map_comp_apply]

private theorem module_map_id {T : AlgSpace.{u}}
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (spRing T)))
    {a : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor} (k : a ⟶ a) (hk : k = 𝟙 a)
    (y : ↥(Q.val.obj (op a))) : Q.val.map k.op y = y := by
  subst hk
  rw [op_id, PresheafOfModules.map_id]
  rfl

private theorem homOfStrongTrans_etaleChart {A B : AlgSpace.{u}} (f : A ⟶ B)
    (hf : IsEtaleSpaceHom f) : homOfStrongTrans (etaleChart f hf).v = f.hom := by
  ext T x
  rfl

/-- The map of an étale chart of a space is étale. -/
private theorem chart_isEtale {B : AlgSpace.{u}}
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor) (m : W.V ⟶ B)
    (hm : m.hom = homOfStrongTrans W.v) : IsEtaleSpaceHom m := by
  have h : W.v = ofPresheafHom m.hom := by
    rw [hm]
    apply strongTrans_ofPresheaf_ext
    rintro ⟨T⟩ ⟨⟨x⟩⟩
    exact (homOfStrongTrans_app W.v T x).symm
  rw [isEtaleSpaceHom_iff]
  have h' := W.isEtale
  rw [h] at h'
  exact h'

/-- Sections of the pullbacks of a module along maps to a space glue along étale covering
families: a family of sections over the members of a covering which agree after pullback to
every common refinement comes from exactly one section. -/
theorem existsUnique_spPull_eq_of_mem_etaleSpaceCoverings {T E : AlgSpace.{u}} (q : T ⟶ E)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing E))) (R : Presieve T)
    (hR : R ∈ etaleSpaceCoverings T)
    (x : ∀ ⦃T' : AlgSpace.{u}⦄ (t : T' ⟶ T), R t → chartSections ((spModPb (t ≫ q)).obj N))
    (hx : ∀ ⦃T₁ T₂ Z : AlgSpace.{u}⦄ (t₁ : T₁ ⟶ T) (t₂ : T₂ ⟶ T) (h₁ : R t₁) (h₂ : R t₂)
      (g₁ : Z ⟶ T₁) (g₂ : Z ⟶ T₂), g₁ ≫ t₁ = g₂ ≫ t₂ → ∀ (s : Z ⟶ E)
        (e₁ : g₁ ≫ t₁ ≫ q = s) (e₂ : g₂ ≫ t₂ ≫ q = s),
          spPull N g₁ e₁ (x t₁ h₁) = spPull N g₂ e₂ (x t₂ h₂)) :
    ∃! z : chartSections ((spModPb q).obj N), ∀ ⦃T' : AlgSpace.{u}⦄ (t : T' ⟶ T) (ht : R t),
      spPull N t rfl z = x t ht := by
  obtain ⟨hR₁, hR₂⟩ := (mem_etaleSpaceCoverings_iff R).1 hR
  have h1 : IsEtaleSpaceHom (𝟙 T) := iso_isEtaleSpaceHom (Iso.refl T)
  let Q := (spModPb q).obj N
  let c₀ := etaleChart (𝟙 T) h1
  -- the covering of the terminal chart
  let R' : Presieve c₀ := fun Z k => R (EtaleSiteHom.φ k)
  have mk₀ : ∀ ⦃T' : AlgSpace.{u}⦄ (t : T' ⟶ T) (ht : IsEtaleSpaceHom t),
      ∃ k : etaleChart t ht ⟶ c₀, EtaleSiteHom.φ k = t := fun T' t ht =>
    exists_chartHom (etaleChart t ht) c₀ t ((congrArg (t.hom ≫ ·) (homOfStrongTrans_etaleChart (𝟙 T) h1)).trans
      ((Category.comp_id t.hom).trans (homOfStrongTrans_etaleChart t ht).symm))
  have hR' : Sieve.generate R' ∈ etaleTopology (ofAlgSpace T).toSchPseudofunctor c₀ := by
    refine Precoverage.generate_mem_toGrothendieck ?_
    refine ⟨fun Z k hk => hR₁ _ hk, fun y => ?_⟩
    obtain ⟨T', t, ht, y', hy'⟩ := hR₂ y
    obtain ⟨k, hk⟩ := mk₀ t (hR₁ t ht)
    refine ⟨_, k, ?_, y', ?_⟩
    · exact (congrArg (fun a => R a) hk).mpr ht
    · exact (congrArg (fun a : T' ⟶ T => Points.map a.hom y') hk).trans hy'
  -- a chart over the base is the chart of its map
  have hφ : ∀ ⦃Z : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor⦄ (k : Z ⟶ c₀),
      (EtaleSiteHom.φ k).hom = homOfStrongTrans Z.v := fun Z k => by
    exact (Category.comp_id _).symm.trans ((congrArg ((EtaleSiteHom.φ k).hom ≫ ·)
      (homOfStrongTrans_etaleChart (𝟙 T) h1).symm).trans (chartHom_comm k))
  have mk₁ : ∀ ⦃Z : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor⦄ (k : Z ⟶ c₀)
      (m : Z.V ⟶ T) (hm : IsEtaleSpaceHom m), EtaleSiteHom.φ k = m →
      ∃ e : Z ⟶ etaleChart m hm, EtaleSiteHom.φ e = 𝟙 Z.V := fun Z k m hm h =>
    exists_chartHom Z (etaleChart m hm) (𝟙 Z.V) ((Category.id_comp _).trans
      ((homOfStrongTrans_etaleChart m hm).trans
        ((congrArg (fun a : Z.V ⟶ T => a.hom) h).symm.trans (hφ k))))
  have mk₂ : ∀ ⦃Z : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor⦄ (k : Z ⟶ c₀)
      (m : Z.V ⟶ T) (hm : IsEtaleSpaceHom m), EtaleSiteHom.φ k = m →
      ∃ e : etaleChart m hm ⟶ Z, EtaleSiteHom.φ e = 𝟙 Z.V := fun Z k m hm h =>
    exists_chartHom (etaleChart m hm) Z (𝟙 Z.V) ((Category.id_comp _).trans
      ((hφ k).symm.trans ((congrArg (fun a : Z.V ⟶ T => a.hom) h).trans
        (homOfStrongTrans_etaleChart m hm).symm)))
  choose k₀ hk₀ using mk₀
  let β := fun ⦃T' : AlgSpace.{u}⦄ (t : T' ⟶ T) (ht : IsEtaleSpaceHom t) =>
    chartValue q N t ht (rfl : t ≫ q = t ≫ q)
  -- the family of sections of the pulled-back module
  let y : ∀ ⦃Z : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor⦄ (k : Z ⟶ c₀),
      R' k → ↥(Q.val.obj (op Z)) := fun Z k hk =>
    Q.val.map (mk₁ k _ (hR₁ _ hk) rfl).choose.op ((β _ (hR₁ _ hk)).symm (x _ hk))
  have hy : ∀ ⦃Y Z₁ Z₂ : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor⦄
      (g₁ : Y ⟶ Z₁) (g₂ : Y ⟶ Z₂) ⦃k₁ : Z₁ ⟶ c₀⦄ ⦃k₂ : Z₂ ⟶ c₀⦄ (h₁ : R' k₁) (h₂ : R' k₂),
      g₁ ≫ k₁ = g₂ ≫ k₂ → Q.val.map g₁.op (y k₁ h₁) = Q.val.map g₂.op (y k₂ h₂) := by
    intro Y Z₁ Z₂ g₁ g₂ k₁ k₂ h₁ h₂ hg
    have hg' : EtaleSiteHom.φ g₁ ≫ EtaleSiteHom.φ k₁ = EtaleSiteHom.φ g₂ ≫ EtaleSiteHom.φ k₂ :=
      congrArg EtaleSiteHom.φ hg
    have hm : IsEtaleSpaceHom (EtaleSiteHom.φ (g₁ ≫ k₁)) := by
      exact chart_isEtale Y _ (hφ (g₁ ≫ k₁))
    obtain ⟨e, he⟩ := mk₂ (g₁ ≫ k₁) _ hm rfl
    obtain ⟨e', he'⟩ := mk₁ (g₁ ≫ k₁) _ hm rfl
    have hinj : Function.Injective fun z : ↥(Q.val.obj (op Y)) => Q.val.map e.op z := by
      intro z z' hz
      have := congrArg (fun w => Q.val.map e'.op w) hz
      dsimp only at this
      rw [module_map_comp, module_map_comp] at this
      have hid : e' ≫ e = 𝟙 Y := chartHom_ext ((congrArg₂ (· ≫ ·) he' he).trans
        (Category.comp_id _))
      rwa [module_map_id Q _ hid, module_map_id Q _ hid] at this
    refine hinj ((β _ hm).injective ?_)
    have step : ∀ ⦃Z : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor⦄ (g : Y ⟶ Z)
        (k : Z ⟶ c₀) (hk : R' k) (hgk : EtaleSiteHom.φ g ≫ EtaleSiteHom.φ k =
          EtaleSiteHom.φ (g₁ ≫ k₁)),
        β _ hm (Q.val.map e.op (Q.val.map g.op (y k hk))) =
          spPull N (EtaleSiteHom.φ g) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hgk))
            (x _ hk) := by
      intro Z g k hk hgk
      have hc := (mk₁ k _ (hR₁ _ hk) rfl).choose_spec
      have := chartValue_map q N (EtaleSiteHom.φ g) (EtaleSiteHom.φ k) (hR₁ _ hk) rfl
        (EtaleSiteHom.φ (g₁ ≫ k₁)) hm rfl hgk
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hgk))
        ((e ≫ g) ≫ (mk₁ k _ (hR₁ _ hk) rfl).choose)
        ((congrArg₂ (fun a b => (a ≫ EtaleSiteHom.φ g) ≫ b) he hc).trans
          ((Category.comp_id _).trans (Category.id_comp _)))
        ((β _ (hR₁ _ hk)).symm (x _ hk))
      rw [module_map_comp, module_map_comp]
      exact this.symm.trans (congrArg _ ((β _ (hR₁ _ hk)).apply_symm_apply (x _ hk)))
    exact (step g₁ k₁ h₁ rfl).trans ((hx _ _ h₁ h₂ _ _ hg' _ _ _).trans
      (step g₂ k₂ h₂ hg'.symm).symm)
  have hs := module_isSheafFor Q R' hR'
  have hyk : ∀ ⦃T' : AlgSpace.{u}⦄ (t : T' ⟶ T) (ht : R t) (hk : R' (k₀ t (hR₁ t ht))),
      β t (hR₁ t ht) (y (k₀ t (hR₁ t ht)) hk) = x t ht := by
    intro T' t ht hk
    have aux : ∀ (t' : T' ⟶ T) (ht' : R t') (_ : t' = t)
        (e : etaleChart t (hR₁ t ht) ⟶ etaleChart t' (hR₁ t' ht')) (_ : EtaleSiteHom.φ e = 𝟙 T'),
        β t (hR₁ t ht) (Q.val.map e.op ((β t' (hR₁ t' ht')).symm (x t' ht'))) = x t ht := by
      intro t' ht' h e he
      subst h
      rw [module_map_id Q e (chartHom_ext he), Equiv.apply_symm_apply]
    exact aux _ hk (hk₀ t (hR₁ t ht)) _ (mk₁ (k₀ t (hR₁ t ht)) _ (hR₁ _ hk) rfl).choose_spec
  have hk' : ∀ ⦃T' : AlgSpace.{u}⦄ (t : T' ⟶ T) (ht : R t), R' (k₀ t (hR₁ t ht)) :=
    fun T' t ht => (congrArg (fun a => R a) (hk₀ t (hR₁ t ht))).mpr ht
  let β₀ := chartValue q N (𝟙 T) h1 (Category.id_comp q)
  have hβ : ∀ ⦃T' : AlgSpace.{u}⦄ (t : T' ⟶ T) (ht : R t) (z : ↥(Q.val.obj (op c₀))),
      spPull N t rfl (β₀ z) = β t (hR₁ t ht) (Q.val.map (k₀ t (hR₁ t ht)).op z) := fun T' t ht z =>
    chartValue_map q N t (𝟙 T) h1 (Category.id_comp q) t (hR₁ t ht) rfl (Category.comp_id t) rfl
      (k₀ t (hR₁ t ht)) (hk₀ t (hR₁ t ht)) z
  have hcompat : Presieve.FamilyOfElements.Compatible
      (P := Q.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u + 1}) (R := R')
      (fun Z k hk => y k hk) := fun Y₁ Y₂ Z g₁ g₂ k₁ k₂ h₁ h₂ hg => hy g₁ g₂ h₁ h₂ hg
  obtain ⟨z, hz, huniq⟩ := hs _ hcompat
  refine ⟨β₀ z, fun T' t ht => ?_, fun z' hz' => ?_⟩
  · exact (hβ t ht z).trans ((congrArg (β t (hR₁ t ht)) (hz _ (hk' t ht))).trans (hyk t ht _))
  · refine β₀.symm_apply_eq.1 (huniq _ fun Z k hk => ?_)
    have hc := (mk₁ k _ (hR₁ _ hk) rfl).choose_spec
    have e₁ : (mk₁ k _ (hR₁ _ hk) rfl).choose ≫ k₀ _ (hR₁ _ hk) = k :=
      chartHom_ext ((congrArg₂ (· ≫ ·) hc (hk₀ _ (hR₁ _ hk))).trans (Category.id_comp _))
    have e₂ : Q.val.map (k₀ _ (hR₁ _ hk)).op (β₀.symm z') = (β _ (hR₁ _ hk)).symm (x _ hk) := by
      refine ((β _ (hR₁ _ hk)).symm_apply_eq.2 ?_).symm
      rw [← hβ _ hk, Equiv.apply_symm_apply, hz' _ hk]
    have e₃ := module_map_comp Q (mk₁ k _ (hR₁ _ hk) rfl).choose (k₀ _ (hR₁ _ hk)) (β₀.symm z')
    rw [e₁, e₂] at e₃
    exact e₃.symm

end HodgeAtoms.Stack

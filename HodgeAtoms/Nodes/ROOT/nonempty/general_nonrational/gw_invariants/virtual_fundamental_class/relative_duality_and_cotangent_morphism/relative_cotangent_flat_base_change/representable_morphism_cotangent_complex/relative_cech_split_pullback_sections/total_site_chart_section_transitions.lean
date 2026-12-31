module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.pair_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.pair_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.transition_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.face_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_underlying_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

variable {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}

set_option quotPrecheck false in
local notation "Sec" M:arg T:arg q:arg => chartSections ((spModPb (A := T) q).obj M)

/-- A total chart as a chart of the space in its degree. -/
private def chartOf (C : SimplicialSpaceEtaleSite D) :
    AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj C.obj.right)).toSchPseudofunctor :=
  ⟨C.obj.left, ofPresheafHom C.obj.hom.hom, (isEtaleSpaceHom_iff _).1 C.property⟩

private theorem incl_chartOf (C : SimplicialSpaceEtaleSite D) :
    (SimplicialSpaceEtaleSite.degreeInclusion D C.obj.right).obj (chartOf C) = C :=
  SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total C

/-- The structure map of a chart as a map of spaces. -/
private def structHom {A : AlgSpace.{u}}
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor) : Q.V ⟶ A :=
  ObjectProperty.homMk (homOfStrongTrans Q.v)

private theorem sliceMap_eq {A : AlgSpace.{u}}
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor) :
    sliceMap Q = structHom Q := by
  apply ObjectProperty.hom_ext
  ext T x
  rfl

/-- The section pair of an étale map of spaces at the identity chart of its source. -/
private theorem exists_idPair {A B : AlgSpace.{u}} (f : A ⟶ B) (hf : IsEtaleSpaceHom f) :
    ∃ p : SpacePair f ⟨A, ofPresheafHom f.hom, (isEtaleSpaceHom_iff f).1 hf⟩ (identityChart A),
      p.1 = structHom (identityChart A) ∧
      ∀ N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)),
        Function.Bijective (pairPull f N p) := by
  let W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor :=
    ⟨A, ofPresheafHom f.hom, (isEtaleSpaceHom_iff f).1 hf⟩
  refine ⟨chartIdentityPair (Y := ofAlgSpace B) (algebraicSpace_isDeligneMumford B) W, ?_,
    fun N => ?_⟩
  · exact (chartIdentityPair_fst (Y := ofAlgSpace B) (algebraicSpace_isDeligneMumford B) W).trans
      (sliceMap_eq _)
  · have h := chartIdentityPair_pullback_bijective (Y := ofAlgSpace B)
      (algebraicSpace_isDeligneMumford B) W N
    have e : pairPull f N
        (chartIdentityPair (Y := ofAlgSpace B) (algebraicSpace_isDeligneMumford B) W) = _ :=
      funext fun z => pairPull_eq f N _ z
    rw [e]
    exact h

/-- Sections of a module at a total chart and at the inclusion of its own chart. -/
private theorem cast_bijective
    (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    {C C' : SimplicialSpaceEtaleSite D} (h : C' = C) :
    Function.Bijective (K.val.map (eqToHom h).op) := by
  subst h
  have : (K.val.map (𝟙 C').op : _ → _) = id := by
    funext x
    rw [op_id, PresheafOfModules.map_id]
    rfl
  rw [eqToHom_refl, this]
  exact Function.bijective_id

section Abstract

/- The degree restrictions and their sections at degree charts, as variables. -/
variable {K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
  {N : ∀ n : SemiSimplexCategoryᵒᵖ, SheafOfModules.{u + 1} (ringCatSheaf (spRing (D.obj n)))}
  (d : ∀ (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
    ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W))) ≃
      ↥((N n).val.obj (op W)))

/-- The value of a transition map on pulled-back sections. -/
private def IsTransition {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}}
    (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n)
    (t : (spModPb q').obj (N n) ⟶ (spModPb q).obj (N m)) : Prop :=
  ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject (ofAlgSpace T).toSchPseudofunctor)
    (r : (SimplicialSpaceEtaleSite.degreeInclusion D m).obj V ⟶
      (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W) (_ : r.hom.right = φ)
    (s : SpacePair q V U) (s' : SpacePair q' W U) (_ : s.1 ≫ r.hom.left = s'.1)
    (x : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)))),
    t.val.app (op U) (pairPull q' _ s' (d n W x)) = pairPull q _ s (d m V (K.val.map r.op x))

/-- Transition maps commute with pullback along a map of spaces. -/
private theorem transition_spPull {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T T' : AlgSpace.{u}}
    (f : T' ⟶ T) (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q')
    (s : T' ⟶ D.obj m) (s' : T' ⟶ D.obj n) (h₁ : f ≫ q = s) (h₂ : f ≫ q' = s')
    (t : (spModPb q').obj (N n) ⟶ (spModPb q).obj (N m))
    (t' : (spModPb s').obj (N n) ⟶ (spModPb s).obj (N m))
    (ht : IsTransition d φ q q' t) (ht' : IsTransition d φ s s' t')
    (z : chartSections ((spModPb q').obj (N n))) :
    t'.val.app (op (identityChart T')) (spPull (N n) f h₂ z) =
      spPull (N m) f h₁ (t.val.app (op (identityChart T)) z) := by
  refine spPull_map_of_hom f h₂ h₁ _ _ t t' ?_ z
  intro W U b y
  obtain ⟨V', b₁, b₂, hb⟩ := exists_spacePair_factor_of_eq h₂ b
  obtain ⟨V, c₁, c₂, hc⟩ := exists_spacePair_factor_of_eq h b₂
  obtain ⟨r, hr, hr'⟩ := exists_arrow_of_pair φ c₂
  obtain ⟨a, ha⟩ := exists_spacePair_comp h₁ b₁ c₁
  obtain ⟨x, rfl⟩ := (d n W).surjective y
  have e₁ : c₁.1 ≫ r.hom.left = b₂.1 := (congrArg (c₁.1 ≫ ·) hr').trans hc
  have e₂ : a.1 ≫ r.hom.left = b.1 :=
    (congrArg (· ≫ r.hom.left) ha).trans ((Category.assoc _ _ _).trans
      ((congrArg (b₁.1 ≫ ·) e₁).trans hb))
  exact ⟨V', V, b₁, b₂, c₁, a, d m V (K.val.map r.op x), hb, ha.symm,
    ht W V V' r hr c₁ b₂ e₁ x, ht' W V U r hr a b e₂ x⟩

/-- Transition maps compose. -/
private theorem transition_comp {m n k : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) (ψ : n ⟶ k)
    (χ : m ⟶ k) (hχ : φ ≫ ψ = χ) {T : AlgSpace.{u}} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n)
    (q'' : T ⟶ D.obj k) (h : q ≫ D.map φ = q') (h' : q' ≫ D.map ψ = q'')
    (t₁ : (spModPb q').obj (N n) ⟶ (spModPb q).obj (N m))
    (t₂ : (spModPb q'').obj (N k) ⟶ (spModPb q').obj (N n))
    (t₃ : (spModPb q'').obj (N k) ⟶ (spModPb q).obj (N m))
    (h₁ : IsTransition d φ q q' t₁) (h₂ : IsTransition d ψ q' q'' t₂)
    (h₃ : IsTransition d χ q q'' t₃) : t₃ = t₂ ≫ t₁ := by
  apply pairPull_hom_ext
  intro W U b y
  obtain ⟨V', b₁, b₂, hb⟩ := exists_spacePair_factor_of_eq h' b
  obtain ⟨V, c₁, c₂, hc⟩ := exists_spacePair_factor_of_eq h b₁
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_arrow_of_pair φ c₂
  obtain ⟨r₂, hr₂, hr₂'⟩ := exists_arrow_of_pair ψ b₂
  obtain ⟨x, rfl⟩ := (d k W).surjective y
  have e₁ : b₁.1 ≫ r₂.hom.left = b.1 := (congrArg (b₁.1 ≫ ·) hr₂').trans hb
  have e₂ : c₁.1 ≫ r₁.hom.left = b₁.1 := (congrArg (c₁.1 ≫ ·) hr₁').trans hc
  have e₃ : c₁.1 ≫ r₁.hom.left ≫ r₂.hom.left = b.1 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r₂.hom.left) e₂).trans e₁)
  have e₄ : r₁.hom.right ≫ r₂.hom.right = χ :=
    (congrArg₂ (fun a b => a ≫ b) hr₁ hr₂).trans hχ
  have f₁ := h₂ W V' U r₂ hr₂ b₁ b e₁ x
  have f₂ := h₁ V' V U r₁ hr₁ c₁ b₁ e₂ (K.val.map r₂.op x)
  have f₃ := h₃ W V U (r₁ ≫ r₂) e₄ c₁ b e₃ x
  have f₄ : K.val.map (r₁ ≫ r₂).op x = K.val.map r₁.op (K.val.map r₂.op x) := by
    rw [op_comp, PresheafOfModules.map_comp_apply]
  refine f₃.trans (Eq.trans ?_ ((congrArg (t₁.val.app (op U)) f₁).trans f₂).symm)
  exact congrArg (fun w => pairPull q _ c₁ (d m V w)) f₄

/-- Chart values of a restriction, by pullback and a transition map. -/
private theorem transition_restrict {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n)
    {A A' : AlgSpace.{u}} (g : A' ⟶ A) (c : A ⟶ D.obj n) (c' : A' ⟶ D.obj m)
    (k : A' ⟶ D.obj n) (hk : g ≫ c = k)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor}
    (p : SpacePair c W (identityChart A)) (p' : SpacePair c' V (identityChart A'))
    (r : (SimplicialSpaceEtaleSite.degreeInclusion D m).obj V ⟶
      (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W) (hr : r.hom.right = φ)
    (hp : p'.1 ≫ r.hom.left = (spSectionPair g).1 ≫ p.1)
    (t : (spModPb k).obj (N n) ⟶ (spModPb c').obj (N m)) (ht : IsTransition d φ c' k t)
    (x : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)))) :
    pairPull c' (N m) p' (d m V (K.val.map r.op x)) =
      t.val.app (op (identityChart A')) (spPull (N n) g hk (pairPull c (N n) p (d n W x))) := by
  obtain ⟨s, hs⟩ := exists_spacePair_comp hk (spSectionPair g) p
  have h₁ := spPull_pairPull g hk (N n) p s hs.symm (d n W x)
  have h₂ := ht W V (identityChart A') r hr p' s (hp.trans hs.symm) x
  exact ((congrArg (t.val.app (op (identityChart A'))) h₁).trans h₂).symm

end Abstract

/-- Restriction of sections around a commutative square of the total site. -/
private theorem map_square (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) {X Y Z Z' : SimplicialSpaceEtaleSite D} (a : X ⟶ Y)
    (r : Y ⟶ Z) (b : Z' ⟶ Z) (r' : X ⟶ Z') (h : a ≫ r = r' ≫ b) (x : ↥(K.val.obj (op Z))) :
    K.val.map a.op (K.val.map r.op x) = K.val.map r'.op (K.val.map b.op x) := by
  rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply, ← op_comp,
    ← op_comp, h]

/-- The arrow between the inclusions of the own charts of two total charts. -/
private theorem exists_chartArrow {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) :
    ∃ r' : (SimplicialSpaceEtaleSite.degreeInclusion D E.obj.right).obj (chartOf E) ⟶
        (SimplicialSpaceEtaleSite.degreeInclusion D C.obj.right).obj (chartOf C),
      r'.hom.right = r.hom.right ∧ r'.hom.left = r.hom.left ∧
      ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) (x : ↥(K.val.obj (op C))),
        K.val.map (eqToHom (incl_chartOf E)).op (K.val.map r.op x) =
          K.val.map r'.op (K.val.map (eqToHom (incl_chartOf C)).op x) := by
  refine ⟨eqToHom (incl_chartOf E) ≫ r ≫ eqToHom (incl_chartOf C).symm, ?_, ?_, fun K x => ?_⟩
  · change 𝟙 E.obj.right ≫ r.hom.right ≫ 𝟙 C.obj.right = r.hom.right
    rw [Category.id_comp, Category.comp_id]
  · change 𝟙 E.obj.left ≫ r.hom.left ≫ 𝟙 C.obj.left = r.hom.left
    rw [Category.id_comp, Category.comp_id]
  · exact map_square K _ _ _ _ (by
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]) x

/-- The degree restrictions with their sections at degree charts and their transition maps, as a
named family. -/
private theorem exists_degreeData :
    ∃ (M : ∀ n : SemiSimplexCategoryᵒᵖ, SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) ⥤
        SheafOfModules.{u + 1} (ringCatSheaf (spRing (D.obj n))))
      (_ : ∀ n, M n = SimplicialSpaceEtaleSite.degreeModuleRestriction D n)
      (d : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) (n : SemiSimplexCategoryᵒᵖ)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
        ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W))) ≃
          ↥(((M n).obj K).val.obj (op W))),
      (∀ {K K' : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))} (α : K ⟶ K') (n : SemiSimplexCategoryᵒᵖ)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (x : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)))),
        d K' n W (α.val.app (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)) x) =
          ((M n).map α).val.app (op W) (d K n W x)) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
        (n : SemiSimplexCategoryᵒᵖ)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (x y : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)))),
        d K n W (x + y) = d K n W x + d K n W y) ∧
      ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}}
        (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (_ : q ≫ D.map φ = q'),
        ∃ t : (spModPb q').obj ((M n).obj K) ⟶ (spModPb q).obj ((M m).obj K),
          IsTransition (N := fun n => (M n).obj K) (d K) φ q q' t ∧
            (simplicialFaceCartesian φ K → IsIso t) :=
  ⟨SimplicialSpaceEtaleSite.degreeModuleRestriction D, fun _ => rfl,
    fun K n W => degreeSec n K W, fun α n W x => degreeSec_naturality n α W x,
    fun K n W x y => degreeSec_add n K W x y,
    fun K _ _ φ _ q q' h => exists_transitionHom K φ q q' h⟩

/-- A bijective map of modules on sections. -/
private theorem app_bijective_of_isIso {A : AlgSpace.{u}}
    {F G : SheafOfModules.{u + 1} (ringCatSheaf (spRing A))} (t : F ⟶ G) [IsIso t] :
    Function.Bijective (t.val.app (op (identityChart A))) :=
  (congrArg Function.Bijective (funext fun x =>
    sectionEquivOfIso_apply (op (identityChart A)) (asIso t) x)).mp
      (sectionEquivOfIso (op (identityChart A)) (asIso t)).bijective

/-- The bijection between sections at a total chart and chart sections, over a named family of
degree restrictions. -/
private theorem exists_chartValue (C : SimplicialSpaceEtaleSite D) :
    ∃ p : SpacePair (A := C.obj.left) C.obj.hom (chartOf C) (identityChart C.obj.left),
      p.1 = structHom (identityChart C.obj.left) ∧
      ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing (D.obj C.obj.right))))
        (d : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D C.obj.right).obj
          (chartOf C)))) ≃ ↥(N.val.obj (op (chartOf C)))),
        ∃ e : ↥(K.val.obj (op C)) ≃ Sec N C.obj.left C.obj.hom,
          ∀ x, e x = pairPull (A := C.obj.left) C.obj.hom N p
            (d (K.val.map (eqToHom (incl_chartOf C)).op x)) := by
  obtain ⟨p, hp, hb⟩ := exists_idPair (A := C.obj.left) C.obj.hom C.property
  exact ⟨p, hp, fun K N d => ⟨Equiv.ofBijective _ ((hb N).comp
    (d.bijective.comp (cast_bijective K (incl_chartOf C)))), fun x => rfl⟩⟩

/-- Pullback along a section pair is additive. -/
private theorem pairPull_add {A B : AlgSpace.{u}} (f : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (p : SpacePair f W U) (x y : ↥(N.val.obj (op W))) :
    pairPull f N p (x + y) = pairPull f N p x + pairPull f N p y := by
  rw [pairPull_eq, pairPull_eq, pairPull_eq]
  exact etaleSectionPullbackPub_add (X := ofAlgSpace B) (X' := ofAlgSpace A)
    (Pseudofunctor.ofPresheafMap f.hom) (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) N W U p x y

/-- Pullback along a map of spaces keeps the structure maps of the identity charts. -/
private theorem spSectionPair_structHom {A B : AlgSpace.{u}} (f : A ⟶ B) :
    (spSectionPair f).1 ≫ structHom (identityChart B) = structHom (identityChart A) ≫ f := by
  apply ObjectProperty.hom_ext
  exact spacePair_comm f (spSectionPair f)

/-- Values given by pulling back along a section pair are natural in the module. -/
private theorem value_naturality {A B : AlgSpace.{u}} (c : A ⟶ B)
    {N N' : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))} (β : N ⟶ N')
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    (p : SpacePair c W (identityChart A)) {X X' : Type (u + 1)}
    (e : X → chartSections ((spModPb c).obj N)) (e' : X' → chartSections ((spModPb c).obj N'))
    (ρ : X → ↥(N.val.obj (op W))) (ρ' : X' → ↥(N'.val.obj (op W)))
    (he : ∀ x, e x = pairPull c N p (ρ x)) (he' : ∀ x, e' x = pairPull c N' p (ρ' x))
    (x : X) (x' : X') (h : ρ' x' = β.val.app (op W) (ρ x)) :
    e' x' = ((spModPb c).map β).val.app (op (identityChart A)) (e x) :=
  ((he' x').trans (congrArg (pairPull c N' p) h)).trans
    ((pairPull_naturality c β p (ρ x)).symm.trans
      (congrArg (((spModPb c).map β).val.app (op (identityChart A))) (he x).symm))

/-- Values of a restriction, by pullback and a transition map, for values given by pulling back
along section pairs. -/
private theorem value_restrict (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) {N : ∀ n : SemiSimplexCategoryᵒᵖ, SheafOfModules.{u + 1} (ringCatSheaf (spRing (D.obj n)))}
    (d : ∀ (n : SemiSimplexCategoryᵒᵖ)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W))) ≃
        ↥((N n).val.obj (op W)))
    {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n)
    {A A' : AlgSpace.{u}} (g : A' ⟶ A) (c : A ⟶ D.obj n) (c' : A' ⟶ D.obj m)
    (k : A' ⟶ D.obj n) (hk : g ≫ c = k)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor}
    (p : SpacePair c W (identityChart A)) (p' : SpacePair c' V (identityChart A'))
    (r : (SimplicialSpaceEtaleSite.degreeInclusion D m).obj V ⟶
      (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W) (hr : r.hom.right = φ)
    (h₁ : p'.1 ≫ r.hom.left = (spSectionPair g).1 ≫ p.1)
    (t : (spModPb k).obj (N n) ⟶ (spModPb c').obj (N m)) (ht : IsTransition d φ c' k t)
    {X X' : Type (u + 1)}
    (e : X → chartSections ((spModPb c).obj (N n)))
    (e' : X' → chartSections ((spModPb c').obj (N m)))
    (ρ : X → ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W))))
    (ρ' : X' → ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D m).obj V))))
    (he : ∀ x, e x = pairPull c (N n) p (d n W (ρ x)))
    (he' : ∀ x, e' x = pairPull c' (N m) p' (d m V (ρ' x)))
    (x : X) (x' : X') (h : ρ' x' = K.val.map r.op (ρ x)) :
    e' x' = t.val.app (op (identityChart A')) (spPull (N n) g hk (e x)) := by
  have h₂ := transition_restrict d φ g c c' k hk p p' r hr h₁ t ht (ρ x)
  exact ((he' x').trans (congrArg (fun y => pairPull c' (N m) p' (d m V y)) h)).trans
    (h₂.trans (congrArg (fun z => t.val.app (op (identityChart A')) (spPull (N n) g hk z))
      (he x).symm))

/-- The section pairs of two total charts at their identity charts lie over a common square. -/
private theorem idPair_square {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C)
    (p : SpacePair (A := C.obj.left) C.obj.hom (chartOf C) (identityChart C.obj.left))
    (p' : SpacePair (A := E.obj.left) E.obj.hom (chartOf E) (identityChart E.obj.left))
    (hp : p.1 = structHom (identityChart C.obj.left))
    (hp' : p'.1 = structHom (identityChart E.obj.left))
    (r' : (SimplicialSpaceEtaleSite.degreeInclusion D E.obj.right).obj (chartOf E) ⟶
      (SimplicialSpaceEtaleSite.degreeInclusion D C.obj.right).obj (chartOf C))
    (hl : r'.hom.left = r.hom.left) :
    p'.1 ≫ r'.hom.left = (spSectionPair (A := E.obj.left) (B := C.obj.left) r.hom.left).1 ≫ p.1 := by
  rw [hp, hp', hl]
  exact (spSectionPair_structHom (A := E.obj.left) (B := C.obj.left) r.hom.left).symm

/-- Transition maps between chart sections in different degrees, for a module on the total site
of a semi-simplicial algebraic space: sections at a total chart are chart sections of the degree
restrictions, restriction is pullback followed by a transition map, and the transition maps
commute with pullback, compose, and are bijective where the module is cartesian. The bijections with chart sections and the transition
maps are additive. The degree restrictions enter as a named family of functors, so that users can treat them as variables. -/
theorem total_site_chart_section_additive_transitions :
    ∃ (M : ∀ n : SemiSimplexCategoryᵒᵖ,
          SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) ⥤
            SheafOfModules.{u + 1} (ringCatSheaf (spRing (D.obj n))))
      (_ : ∀ n, M n = SimplicialSpaceEtaleSite.degreeModuleRestriction D n)
      (θ : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          (C : SimplicialSpaceEtaleSite D), ↥(K.val.obj (op C)) ≃
            Sec ((M C.obj.right).obj K) C.obj.left C.obj.hom)
      (tr : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ D.obj m)
          (q' : T ⟶ D.obj n), q ≫ D.map φ = q' → Sec ((M n).obj K) T q' → Sec ((M m).obj K) T q),
      (∀ {K K' : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
          (α : K ⟶ K') (C : SimplicialSpaceEtaleSite D) (x : ↥(K.val.obj (op C))),
        θ K' C (α.val.app (op C) x) = ((spModPb (A := C.obj.left) C.obj.hom).map
          ((M C.obj.right).map α)).val.app
            (op (identityChart C.obj.left)) (θ K C x)) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) (x : ↥(K.val.obj (op C))),
        θ K E (K.val.map r.op x) = tr K r.hom.right (T := E.obj.left) E.obj.hom (@CategoryStruct.comp AlgSpace.{u} _ E.obj.left C.obj.left (D.obj C.obj.right)
            r.hom.left C.obj.hom) r.hom.w.symm
          (spPull (A := E.obj.left) (B := C.obj.left) _ r.hom.left rfl (θ K C x))) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T T' : AlgSpace.{u}} (t : T' ⟶ T)
          (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q')
          (s : T' ⟶ D.obj m) (s' : T' ⟶ D.obj n) (h₁ : t ≫ q = s) (h₂ : t ≫ q' = s')
          (h' : s ≫ D.map φ = s') (z : Sec ((M n).obj K) T q'),
        tr K φ s s' h' (spPull _ t h₂ z) = spPull _ t h₁ (tr K φ q q' h z)) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n k : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) (ψ : n ⟶ k) (χ : m ⟶ k) (_ : φ ≫ ψ = χ)
          {T : AlgSpace.{u}} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (q'' : T ⟶ D.obj k)
          (h : q ≫ D.map φ = q') (h' : q' ≫ D.map ψ = q'') (h'' : q ≫ D.map χ = q'')
          (z : Sec ((M k).obj K) T q''),
        tr K χ q q'' h'' z = tr K φ q q' h (tr K ψ q' q'' h' z)) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n), simplicialFaceCartesian φ K →
          ∀ {T : AlgSpace.{u}} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q'),
            Function.Bijective (tr K φ q q' h)) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          (C : SimplicialSpaceEtaleSite D) (x y : ↥(K.val.obj (op C))),
        θ K C (x + y) = θ K C x + θ K C y) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ D.obj m)
          (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q') (y z : Sec ((M n).obj K) T q'),
        tr K φ q q' h (y + z) = tr K φ q q' h y + tr K φ q q' h z) := by
  obtain ⟨M, hM, d, hd, hda, H⟩ := exists_degreeData (D := D)
  choose p hp e' he' using fun C : SimplicialSpaceEtaleSite D => exists_chartValue C
  choose t ht hi using H
  refine ⟨M, hM, fun K C => e' C K ((M C.obj.right).obj K) (d K C.obj.right (chartOf C)),
    fun K m n φ T q q' h z => (t K φ q q' h).val.app (op (identityChart T)) z,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K K' α C x
    exact value_naturality (A := C.obj.left) C.obj.hom ((M C.obj.right).map α) (p C) _ _
      (fun x => d K C.obj.right (chartOf C) (K.val.map (eqToHom (incl_chartOf C)).op x))
      (fun x => d K' C.obj.right (chartOf C) (K'.val.map (eqToHom (incl_chartOf C)).op x))
      (he' C K _ _) (he' C K' _ _) x _
      ((congrArg (d K' C.obj.right (chartOf C)) (PresheafOfModules.naturality_apply α.val
        (eqToHom (incl_chartOf C)).op x).symm).trans (hd α C.obj.right (chartOf C) _))
  · intro K E C r x
    obtain ⟨r', hr, hl, hx⟩ := exists_chartArrow r
    exact value_restrict K (N := fun n => (M n).obj K) (d K) r.hom.right
      (A := C.obj.left) (A' := E.obj.left) r.hom.left C.obj.hom E.obj.hom _ rfl (p C) (p E) r' hr
      (idPair_square r (p C) (p E) (hp C) (hp E) r' hl) _
      (ht K r.hom.right (T := E.obj.left) E.obj.hom _ r.hom.w.symm) _ _
      (fun x => K.val.map (eqToHom (incl_chartOf C)).op x)
      (fun x => K.val.map (eqToHom (incl_chartOf E)).op x)
      (he' C K _ _) (he' E K _ _) x _ (hx K x)
  · intro K m n φ T T' g q q' h s s' h₁ h₂ h' z
    exact transition_spPull (N := fun n => (M n).obj K) (d K) φ g q q' h s s' h₁ h₂ _ _
      (ht K φ q q' h) (ht K φ s s' h') z
  · intro K m n k φ ψ χ hχ T q q' q'' h h' h'' z
    exact ConcreteCategory.congr_hom (congrArg (fun a => a.val.app (op (identityChart T)))
        (transition_comp (N := fun n => (M n).obj K) (d K) φ ψ χ hχ q q' q'' h h' _ _ _
          (ht K φ q q' h) (ht K ψ q' q'' h') (ht K χ q q'' h''))) z
  · intro K m n φ hc T q q' h
    have := hi K φ q q' h hc
    exact app_bijective_of_isIso (t K φ q q' h)
  · intro K C x y
    exact (he' C K _ _ (x + y)).trans ((congrArg (pairPull (A := C.obj.left) C.obj.hom _ (p C))
      ((congrArg (d K C.obj.right (chartOf C)) (map_add (K.val.map
        (eqToHom (incl_chartOf C)).op).hom x y)).trans (hda K _ _ _ _))).trans
      ((pairPull_add (A := C.obj.left) C.obj.hom _ (p C) _ _).trans
        (congrArg₂ (· + ·) (he' C K _ _ x).symm (he' C K _ _ y).symm)))
  · intro K m n φ T q q' h y z
    exact map_add ((t K φ q q' h).val.app (op (identityChart T))).hom y z

/-- Transition maps between chart sections in different degrees, for a module on the total site
of a semi-simplicial algebraic space: sections at a total chart are chart sections of the degree
restrictions, restriction is pullback followed by a transition map, and the transition maps
commute with pullback, compose, and are bijective where the module is cartesian. The degree
restrictions enter as a named family of functors, so that users can treat them as variables. -/
theorem total_site_chart_section_transitions :
    ∃ (M : ∀ n : SemiSimplexCategoryᵒᵖ,
          SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) ⥤
            SheafOfModules.{u + 1} (ringCatSheaf (spRing (D.obj n))))
      (_ : ∀ n, M n = SimplicialSpaceEtaleSite.degreeModuleRestriction D n)
      (θ : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          (C : SimplicialSpaceEtaleSite D), ↥(K.val.obj (op C)) ≃
            Sec ((M C.obj.right).obj K) C.obj.left C.obj.hom)
      (tr : ∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ D.obj m)
          (q' : T ⟶ D.obj n), q ≫ D.map φ = q' → Sec ((M n).obj K) T q' → Sec ((M m).obj K) T q),
      (∀ {K K' : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
          (α : K ⟶ K') (C : SimplicialSpaceEtaleSite D) (x : ↥(K.val.obj (op C))),
        θ K' C (α.val.app (op C) x) = ((spModPb (A := C.obj.left) C.obj.hom).map
          ((M C.obj.right).map α)).val.app
            (op (identityChart C.obj.left)) (θ K C x)) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {E C : SimplicialSpaceEtaleSite D} (r : E ⟶ C) (x : ↥(K.val.obj (op C))),
        θ K E (K.val.map r.op x) = tr K r.hom.right (T := E.obj.left) E.obj.hom (@CategoryStruct.comp AlgSpace.{u} _ E.obj.left C.obj.left (D.obj C.obj.right)
            r.hom.left C.obj.hom) r.hom.w.symm
          (spPull (A := E.obj.left) (B := C.obj.left) _ r.hom.left rfl (θ K C x))) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) {T T' : AlgSpace.{u}} (t : T' ⟶ T)
          (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q')
          (s : T' ⟶ D.obj m) (s' : T' ⟶ D.obj n) (h₁ : t ≫ q = s) (h₂ : t ≫ q' = s')
          (h' : s ≫ D.map φ = s') (z : Sec ((M n).obj K) T q'),
        tr K φ s s' h' (spPull _ t h₂ z) = spPull _ t h₁ (tr K φ q q' h z)) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n k : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) (ψ : n ⟶ k) (χ : m ⟶ k) (_ : φ ≫ ψ = χ)
          {T : AlgSpace.{u}} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (q'' : T ⟶ D.obj k)
          (h : q ≫ D.map φ = q') (h' : q' ≫ D.map ψ = q'') (h'' : q ≫ D.map χ = q'')
          (z : Sec ((M k).obj K) T q''),
        tr K χ q q'' h'' z = tr K φ q q' h (tr K ψ q' q'' h' z)) ∧
      (∀ (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n), simplicialFaceCartesian φ K →
          ∀ {T : AlgSpace.{u}} (q : T ⟶ D.obj m) (q' : T ⟶ D.obj n) (h : q ≫ D.map φ = q'),
            Function.Bijective (tr K φ q q' h)) := by
  obtain ⟨M, hM, θ, tr, h₁, h₂, h₃, h₄, h₅, -, -⟩ :=
    total_site_chart_section_additive_transitions (D := D)
  exact ⟨M, hM, θ, tr, h₁, h₂, h₃, h₄, h₅⟩

end HodgeAtoms.Stack

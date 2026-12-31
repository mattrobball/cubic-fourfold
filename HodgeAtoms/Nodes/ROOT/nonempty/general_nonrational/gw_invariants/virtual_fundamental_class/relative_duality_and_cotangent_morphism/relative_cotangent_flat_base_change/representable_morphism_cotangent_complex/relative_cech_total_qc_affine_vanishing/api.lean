module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor
public import StacksFrontier.CategoryTheory.Sites.Continuous.CoveringPullbacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The image of a fibre-product cone of the degree-`n` small étale site in the total
site is a fibre-product cone: a cone over the image cospan has both indexing legs over
one map to `n`, and its underlying spaces factor through the presheaf fibre product. -/
noncomputable def isLimit_degreeInclusion_map_pullbackCone
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    {A C V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
    (f : A ⟶ V) (g : C ⟶ V)
    {P : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
    {p₁ : P ⟶ A} {p₂ : P ⟶ C} {h : p₁ ≫ f = p₂ ≫ g}
    (hP : IsPullback (EtaleSiteHom.φ p₁).hom (EtaleSiteHom.φ p₂).hom
      (EtaleSiteHom.φ f).hom (EtaleSiteHom.φ g).hom) :
    IsLimit (PullbackCone.mk
      (f := (SimplicialSpaceEtaleSite.degreeInclusion D n).map f)
      (g := (SimplicialSpaceEtaleSite.degreeInclusion D n).map g)
      ((SimplicialSpaceEtaleSite.degreeInclusion D n).map p₁)
      ((SimplicialSpaceEtaleSite.degreeInclusion D n).map p₂)
      (by rw [← Functor.map_comp, ← Functor.map_comp, h])) := by
  classical
  have hom_inj : ∀ {U W : SimplicialSpaceEtaleSite D} {a b : U ⟶ W},
      SimplicialSpaceEtaleSite.hom a = SimplicialSpaceEtaleSite.hom b → a = b := by
    intro U W a b hab
    rw [← SimplicialSpaceEtaleSite.homMk_hom a, ← SimplicialSpaceEtaleSite.homMk_hom b, hab]
  have id_right : ∀ {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
      (q : W ⟶ W'), ((SimplicialSpaceEtaleSite.degreeInclusion D n).map q).hom.right = 𝟙 n := by
    intro W W' q
    exact rfl
  have key : ∀ s : PullbackCone ((SimplicialSpaceEtaleSite.degreeInclusion D n).map f)
        ((SimplicialSpaceEtaleSite.degreeInclusion D n).map g),
      ∃ t : s.pt ⟶ (SimplicialSpaceEtaleSite.degreeInclusion D n).obj P,
        t ≫ (SimplicialSpaceEtaleSite.degreeInclusion D n).map p₁ = s.fst ∧
        t ≫ (SimplicialSpaceEtaleSite.degreeInclusion D n).map p₂ = s.snd ∧
        ∀ m : s.pt ⟶ (SimplicialSpaceEtaleSite.degreeInclusion D n).obj P,
          m ≫ (SimplicialSpaceEtaleSite.degreeInclusion D n).map p₁ = s.fst →
          m ≫ (SimplicialSpaceEtaleSite.degreeInclusion D n).map p₂ = s.snd → m = t := by
    intro s
    have hcond2 := congrArg SimplicialSpaceEtaleSite.hom s.condition
    have hb : s.fst.hom.right = s.snd.hom.right := by
      have hr : s.fst.hom.right ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map f).hom.right =
          s.snd.hom.right ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map g).hom.right :=
        congrArg (fun q => q.right) hcond2
      rw [id_right, id_right] at hr
      exact (Category.comp_id _).symm.trans (hr.trans (Category.comp_id _))
    have hcond : s.fst.hom.left.hom ≫ (EtaleSiteHom.φ f).hom =
        s.snd.hom.left.hom ≫ (EtaleSiteHom.φ g).hom := by
      have hl : s.fst.hom.left ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map f).hom.left =
          s.snd.hom.left ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map g).hom.left :=
        congrArg (fun q => q.left) hcond2
      exact congrArg (fun q : (SimplicialSpaceEtaleSite.obj s.pt).left ⟶
        (SimplicialSpaceEtaleSite.obj ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V)).left =>
        q.hom) hl
    set ℓ := hP.lift s.fst.hom.left.hom s.snd.hom.left.hom hcond with hℓdef
    have hw : (⟨ℓ⟩ : (SimplicialSpaceEtaleSite.obj s.pt).left ⟶ P.V) ≫
        (SimplicialSpaceEtaleSite.obj ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj P)).hom =
        (SimplicialSpaceEtaleSite.obj s.pt).hom ≫ D.map s.fst.hom.right := by
      apply InducedCategory.hom_ext
      show ℓ ≫ homOfStrongTrans P.v =
        ((SimplicialSpaceEtaleSite.obj s.pt).hom ≫ D.map s.fst.hom.right).hom
      have step1 : ℓ ≫ homOfStrongTrans P.v =
          (ℓ ≫ (EtaleSiteHom.φ p₁).hom) ≫ homOfStrongTrans A.v := by
        rw [hℓdef, ← etaleSiteHom_φ_hom_comp p₁, Category.assoc]
      have step2 : (ℓ ≫ (EtaleSiteHom.φ p₁).hom) ≫ homOfStrongTrans A.v =
          s.fst.hom.left.hom ≫ homOfStrongTrans A.v := by
        rw [hℓdef]
        exact congrArg (· ≫ homOfStrongTrans A.v) (hP.lift_fst _ _ _)
      exact step1.trans (step2.trans (congrArg
        (fun q : (SimplicialSpaceEtaleSite.obj s.pt).left ⟶
          D.obj (SimplicialSpaceEtaleSite.obj
            ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj A)).right => q.hom)
          s.fst.hom.w))
    refine ⟨SimplicialSpaceEtaleSite.homMk
      { left := ⟨ℓ⟩, right := s.fst.hom.right, w := hw }, ?_, ?_, ?_⟩
    · -- factorisation over p₁
      apply hom_inj
      apply Comma.hom_ext
      · show (⟨ℓ⟩ : (SimplicialSpaceEtaleSite.obj s.pt).left ⟶ P.V) ≫
            ((SimplicialSpaceEtaleSite.degreeInclusion D n).map p₁).hom.left = s.fst.hom.left
        apply InducedCategory.hom_ext
        show ℓ ≫ (EtaleSiteHom.φ p₁).hom = s.fst.hom.left.hom
        exact hP.lift_fst _ _ _
      · show s.fst.hom.right ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map p₁).hom.right =
          s.fst.hom.right
        rw [id_right]
        exact Category.comp_id _
    · -- factorisation over p₂
      apply hom_inj
      apply Comma.hom_ext
      · show (⟨ℓ⟩ : (SimplicialSpaceEtaleSite.obj s.pt).left ⟶ P.V) ≫
            ((SimplicialSpaceEtaleSite.degreeInclusion D n).map p₂).hom.left = s.snd.hom.left
        apply InducedCategory.hom_ext
        show ℓ ≫ (EtaleSiteHom.φ p₂).hom = s.snd.hom.left.hom
        exact hP.lift_snd _ _ _
      · show s.fst.hom.right ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map p₂).hom.right =
          s.snd.hom.right
        rw [id_right]
        exact (Category.comp_id _).trans hb
    · -- uniqueness
      intro m hm₁ hm₂
      apply hom_inj
      apply Comma.hom_ext
      · show m.hom.left = (⟨ℓ⟩ : (SimplicialSpaceEtaleSite.obj s.pt).left ⟶ P.V)
        apply InducedCategory.hom_ext
        show m.hom.left.hom = ℓ
        apply hP.hom_ext
        · show m.hom.left.hom ≫ (EtaleSiteHom.φ p₁).hom = ℓ ≫ (EtaleSiteHom.φ p₁).hom
          have hcc : m.hom.left ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map p₁).hom.left =
              s.fst.hom.left :=
            congrArg (fun q => (SimplicialSpaceEtaleSite.hom q).left) hm₁
          have step3 : s.fst.hom.left.hom = ℓ ≫ (EtaleSiteHom.φ p₁).hom := by
            rw [hℓdef]
            exact (hP.lift_fst _ _ _).symm
          exact (congrArg (fun q : (SimplicialSpaceEtaleSite.obj s.pt).left ⟶
            (SimplicialSpaceEtaleSite.obj
              ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj A)).left => q.hom) hcc).trans
            step3
        · show m.hom.left.hom ≫ (EtaleSiteHom.φ p₂).hom = ℓ ≫ (EtaleSiteHom.φ p₂).hom
          have hcc : m.hom.left ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map p₂).hom.left =
              s.snd.hom.left :=
            congrArg (fun q => (SimplicialSpaceEtaleSite.hom q).left) hm₂
          have step3 : s.snd.hom.left.hom = ℓ ≫ (EtaleSiteHom.φ p₂).hom := by
            rw [hℓdef]
            exact (hP.lift_snd _ _ _).symm
          exact (congrArg (fun q : (SimplicialSpaceEtaleSite.obj s.pt).left ⟶
            (SimplicialSpaceEtaleSite.obj
              ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj C)).left => q.hom) hcc).trans
            step3
      · show m.hom.right = s.fst.hom.right
        have hcc : m.hom.right ≫ ((SimplicialSpaceEtaleSite.degreeInclusion D n).map p₁).hom.right =
            s.fst.hom.right :=
          congrArg (fun q => (SimplicialSpaceEtaleSite.hom q).right) hm₁
        rw [id_right] at hcc
        exact (Category.comp_id _).symm.trans hcc
  refine PullbackCone.IsLimit.mk _ (fun s => (key s).choose)
    (fun s => (key s).choose_spec.1) (fun s => (key s).choose_spec.2.1)
    (fun s m h₁ h₂ => (key s).choose_spec.2.2 m h₁ h₂)

/-- The degree-`n` inclusion preserves fibre products. -/
theorem degreeInclusion_preservesLimitsOfShapeWalkingCospan
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ) :
    PreservesLimitsOfShape WalkingCospan (SimplicialSpaceEtaleSite.degreeInclusion D n) where
  preservesLimit {K} := by
    obtain ⟨P, p₁, p₂, h, hlim, hP⟩ := underlyingPresheafOverlapPullback _
      (K.obj WalkingCospan.left) (K.obj WalkingCospan.right) _
      (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr)
    have hlim' := isLimit_degreeInclusion_map_pullbackCone n (K.map WalkingCospan.Hom.inl)
      (K.map WalkingCospan.Hom.inr) (h := h) hP
    haveI : PreservesLimit (cospan (K.map WalkingCospan.Hom.inl)
        (K.map WalkingCospan.Hom.inr)) (SimplicialSpaceEtaleSite.degreeInclusion D n) :=
      preservesLimit_of_preserves_limit_cone hlim
        ((isLimitMapConePullbackConeEquiv _ _).symm hlim')
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm

/-- The degree-`n` inclusion preserves covering pullbacks: the fibre products of the
degree-`n` étale site exist and are preserved by the inclusion. -/
theorem preservesCoveringPullbacks_degreeInclusion
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ) :
    Stacks.Sites.PreservesCoveringPullbacks
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.degreeInclusion D n) := by
  haveI : ∀ {U₁ U₂ W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
      {a : U₁ ⟶ W} {b : U₂ ⟶ W}, HasLimit (cospan a b) := by
    intro U₁ U₂ W a b
    obtain ⟨P, p₁, p₂, h, hlim, -⟩ := underlyingPresheafOverlapPullback _ U₁ U₂ W a b
    exact ⟨⟨PullbackCone.mk p₁ p₂ h, hlim⟩⟩
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor) :=
    hasPullbacks_of_hasLimit_cospan _
  haveI := degreeInclusion_preservesLimitsOfShapeWalkingCospan (D := D) n
  refine ⟨?_⟩
  intro U S hS
  refine ⟨S.arrows, ?_, le_rfl, ?_⟩
  · have hgen : Sieve.generate S.arrows = S := by
      ext Y f
      constructor
      · rintro ⟨Z, h, g, hg, rfl⟩
        exact S.downward_closed hg h
      · intro hf
        exact ⟨Y, 𝟙 Y, f, hf, Category.id_comp f⟩
    rw [hgen]
    exact hS
  · intro V f _hf W g
    exact ⟨inferInstance, inferInstance⟩

namespace SimplicialSpaceEtaleSite

/-- The carrier of sections of a degree-`n` restriction at an étale `V` over `D_n` is
the carrier of sections of the original module at the degree-`n` chart. -/
theorem degreeModuleRestriction_obj_carrier_eq
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    (Z : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheaf D)))
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor) :
    (↑(((degreeModuleRestriction D n).obj Z).val.obj (Opposite.op V)) : Type (u + 1)) =
      ↑(Z.val.obj (Opposite.op ((degreeInclusion D n).obj V))) := by
  simp only [degreeModuleRestriction]
  rfl

/-- The section map of degree-`n` restriction at an étale `V` over `D_n` is the section
map of the original morphism at the degree-`n` chart. -/
theorem degreeModuleRestriction_map_val_app_apply
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    {Z Y : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheaf D))} (φ : Z ⟶ Y)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (s : ((degreeModuleRestriction D n).obj Z).val.obj (Opposite.op V)) :
    ((degreeModuleRestriction D n).map φ).val.app (Opposite.op V) s =
      cast (degreeModuleRestriction_obj_carrier_eq n Y V).symm
        (φ.val.app (Opposite.op ((degreeInclusion D n).obj V))
          (cast (degreeModuleRestriction_obj_carrier_eq n Z V) s)) := by
  cases degreeModuleRestriction_obj_carrier_eq n Z V
  cases degreeModuleRestriction_obj_carrier_eq n Y V
  simp only [degreeModuleRestriction]
  rfl

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack

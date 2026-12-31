module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTestRestrictCell
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_atlas.point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.curveOverlapSieve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.chartRefinements
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalTestRestrictCell.api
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



attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Transport two comparison cells along equal scheme legs and check equality on sections. -/
theorem nodalTest_cell_transport
    {X : StackInGroupoids.{u}} {W I J : Scheme.{u}}
    (u₀ : StackInGroupoids.Hom (schemeStack I) X)
    (v₀ : StackInGroupoids.Hom (schemeStack J) X)
    {a a' l l' : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack I).toSchPseudofunctor}
    {b b' m m' : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack J).toSchPseudofunctor}
    (ha : a = l) (hb : b = m) (ha' : a' = l') (hb' : b' = m')
    (hi : a = a') (hj : b = b')
    (d : Cell(schemeStack W, X; l.vcomp u₀, m.vcomp v₀))
    (d' : Cell(schemeStack W, X; l'.vcomp u₀, m'.vcomp v₀))
    (h : ∀ (D : Scheme.{u}) (x : D ⟶ W),
      (d'.inv.as.app ⟨op D⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
      eqToHom (congrArg (fun g => ((g.vcomp u₀).app ⟨op D⟩).toFunctor.obj
        (ULift.up (Discrete.mk x))) (ha'.symm.trans (hi.symm.trans ha))) ≫
      (d.hom.as.app ⟨op D⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      eqToHom (congrArg (fun g => ((g.vcomp v₀).app ⟨op D⟩).toFunctor.obj
        (ULift.up (Discrete.mk x))) (hb'.symm.trans (hj.symm.trans hb)))) :
    HEq (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso ha) u₀ ≪≫
      d ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hb).symm v₀)
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso ha') u₀ ≪≫
      d' ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso hb').symm v₀) := by
  cases ha
  cases hb
  cases ha'
  cases hb'
  cases hi
  cases hj
  have hd : d = d' := by
    apply Iso.ext
    apply (cancel_epi d'.inv).mp
    rw [Iso.inv_hom_id]
    apply Pseudofunctor.StrongTrans.homCategory.ext
    rintro ⟨D⟩
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext y
    obtain ⟨⟨x⟩⟩ := y
    have hx := h D.unop x
    simp only [eqToHom_refl, Category.id_comp] at hx
    exact hx
  subst d'
  rfl

/-- If `W` is an algebraic space, `toSource : W.obj ⟶ yoneda.obj I` induces a representable étale
stack morphism, `aR₀ : yoneda.obj B ⟶ W.obj` is representable étale on presheaves, and their
composition on stacks equals `schemeStackMap gi`, then `gi : B ⟶ I` is étale. -/
theorem nodalTest_atlas_src_etale
    {I B : Scheme.{u}} {W : AlgSpace.{u}}
    (toSource : W.obj ⟶ yoneda.obj I)
    (hR_et_src : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom toSource))
    (aR₀ : yoneda.obj B ⟶ W.obj)
    (haR₀_et : MorphismProperty.presheaf @Etale aR₀)
    (gi : B ⟶ I)
    (hgi_comp : (ofPresheafHom aR₀).vcomp (ofPresheafHom toSource) = schemeStackMap gi) :
    Etale gi := by
  have haR₀_rep : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace (AlgSpace.ofScheme.obj B)).toSchPseudofunctor ⟶
          (ofAlgSpace W).toSchPseudofunctor from
        ofPresheafHom aR₀) :=
    HodgeAtoms.Stack.isRepresentableEtale_of_presheaf (W := W) aR₀ haR₀_et
  have hgi_rep : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap gi) := by
    rw [← hgi_comp]
    exact HodgeAtoms.Stack.compositionRepresentableEtale
      (show (ofAlgSpace (AlgSpace.ofScheme.obj B)).toSchPseudofunctor ⟶
          (ofAlgSpace W).toSchPseudofunctor from
        ofPresheafHom aR₀)
      (show (ofAlgSpace W).toSchPseudofunctor ⟶
          (ofAlgSpace (AlgSpace.ofScheme.obj I)).toSchPseudofunctor from
        ofPresheafHom toSource)
      haR₀_rep hR_et_src
  exact etale_of_isRepresentableWith_etale_schemeStackMap gi hgi_rep

/-- Given two nodal test comparison cells `e` and `α.symm` whose pullback legs agree on `W'`,
if `α` and `e` compose to the canonical transport on every scheme section of `W'`, then their
restricted comparison cells agree heterogeneously. -/
theorem nodalTest_restrict_match
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (U V : NodalSchemeChart f)
    {T W' B : Scheme.{u}}
    (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    (gi : B ⟶ U.curve) (gj : B ⟶ V.curve)
    (α : Cell(schemeStack B, X; (schemeStackMap gj).vcomp V.toCurve,
      (schemeStackMap gi).vcomp U.toCurve))
    (p₁ : W' ⟶ T) (p₂ : W' ⟶ B)
    (hp_bi : p₁ ≫ k_U = p₂ ≫ gi) (hp_bj : p₁ ≫ k_V = p₂ ≫ gj)
    (hpt : ∀ (D : Scheme.{u}) (x : D ⟶ W'),
      ((α.hom.as.app ⟨op D⟩).toNatTrans.app (ULift.up (Discrete.mk (x ≫ p₂)))) ≫
        eqToHom (congrArg (fun g : D ⟶ U.curve =>
          (U.toCurve.app ⟨op D⟩).toFunctor.obj (ULift.up (Discrete.mk g)))
          (show (x ≫ p₂) ≫ gi = (x ≫ p₁) ≫ k_U by simp only [Category.assoc, hp_bi])) ≫
        ((e.hom.as.app ⟨op D⟩).toNatTrans.app (ULift.up (Discrete.mk (x ≫ p₁)))) =
      eqToHom (congrArg (fun g : D ⟶ V.curve =>
        (V.toCurve.app ⟨op D⟩).toFunctor.obj (ULift.up (Discrete.mk g)))
        (show (x ≫ p₂) ≫ gj = (x ≫ p₁) ≫ k_V by simp only [Category.assoc, hp_bj]))) :
    HEq (nodalTestRestrictCell U V p₁ k_U k_V e)
      (nodalTestRestrictCell U V p₂ gi gj α.symm) := by
  rw [nodalTestRestrictCell_def, nodalTestRestrictCell_def]
  let d : Cell(schemeStack W', X;
      ((schemeStackMap p₁).vcomp (schemeStackMap k_U)).vcomp U.toCurve,
      ((schemeStackMap p₁).vcomp (schemeStackMap k_V)).vcomp V.toCurve) :=
    Pseudofunctor.StrongTrans.associator (schemeStackMap p₁) (schemeStackMap k_U) U.toCurve ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap p₁) e ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap p₁) (schemeStackMap k_V) V.toCurve).symm
  let d' : Cell(schemeStack W', X;
      ((schemeStackMap p₂).vcomp (schemeStackMap gi)).vcomp U.toCurve,
      ((schemeStackMap p₂).vcomp (schemeStackMap gj)).vcomp V.toCurve) :=
    Pseudofunctor.StrongTrans.associator (schemeStackMap p₂) (schemeStackMap gi) U.toCurve ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap p₂) α.symm ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap p₂) (schemeStackMap gj) V.toCurve).symm
  have hcell := nodalTest_cell_transport U.toCurve V.toCurve
    (schemeStackMap_comp_eq p₁ k_U) (schemeStackMap_comp_eq p₁ k_V)
    (schemeStackMap_comp_eq p₂ gi) (schemeStackMap_comp_eq p₂ gj)
    (congrArg schemeStackMap hp_bi) (congrArg schemeStackMap hp_bj) d d' (by
      intro D x
      have he := hpt D x
      dsimp only [d, d']
      simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app]
      change ((𝟙 _ ≫ (α.hom.as.app ⟨op D⟩).toNatTrans.app (ULift.up (Discrete.mk (x ≫ p₂)))) ≫
        𝟙 _) ≫ eqToHom _ ≫ (𝟙 _ ≫ (e.hom.as.app ⟨op D⟩).toNatTrans.app
          (ULift.up (Discrete.mk (x ≫ p₁))) ≫ 𝟙 _) = _
      simp only [Category.id_comp, Category.comp_id]
      exact he)
  simpa only [d, d', Iso.trans_assoc] using hcell

/-- For two nodal charts étale on their bases, every test pair with comparison cell factors after a surjective étale cover through a test étale over both curves, with equal composite legs and equal restricted comparison cells. -/
theorem nodalTest_etale_factor
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (U V : NodalSchemeChart f)
    (eu : IsRepresentableWith (HoldsViaSome @Etale) U.toBase)
    (ev : IsRepresentableWith (HoldsViaSome @Etale) V.toBase)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    ∃ (W B : Scheme.{u}) (p : W ⟶ T) (q : W ⟶ B)
      (i : B ⟶ U.curve) (j : B ⟶ V.curve)
      (c : Cell(schemeStack B, X; (schemeStackMap i).vcomp U.toCurve,
        (schemeStackMap j).vcomp V.toCurve)),
      Etale p ∧ Surjective p ∧ Etale i ∧ Etale j ∧
      p ≫ k_U = q ≫ i ∧ p ≫ k_V = q ≫ j ∧
      HEq (nodalTestRestrictCell U V p k_U k_V e) (nodalTestRestrictCell U V q i j c) := by
  have hvBase_i := nodalChart_toCurve_isRepresentableEtale U eu
  have hvBase_j := nodalChart_toCurve_isRepresentableEtale V ev
  obtain ⟨R, π, hπ⟩ := ((isRepresentableWith_iff _).mp hvBase_i).2.2 V.curve V.toCurve
  let aR₀ := π.a
  have hR_et_src : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom R.toSource) :=
    HodgeAtoms.Stack.spaceRep_toSource_isRepresentableEtale R hvBase_j
  let Ψ : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} U.toCurve V.toCurve :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} U.toCurve V.toCurve
      (schemeStackMap k_U) (schemeStackMap k_V) e
  let uR : yoneda.obj T ⟶ R.space := homOfStrongTrans (Ψ.vcomp R.bicategoricalEquivalence.inv)
  obtain ⟨W', p₁, p₂, hp₁, hs₁, hh⟩ := π.exists_etale_surjective_lift uR
  have hcommR : yoneda.map p₁ ≫ uR = yoneda.map p₂ ≫ aR₀ := hh.symm
  let gi : π.U ⟶ U.curve := yoneda.preimage (aR₀ ≫ R.toSource)
  let gj : π.U ⟶ V.curve := yoneda.preimage (aR₀ ≫ R.toBase)
  have hgi : yoneda.map gi = aR₀ ≫ R.toSource := yoneda.map_preimage _
  have hgj : yoneda.map gj = aR₀ ≫ R.toBase := yoneda.map_preimage _
  let R_iso : @Iso ((Pseudofunctor.ofPresheaf.{u + 1} R.space) ⟶ X.toSchPseudofunctor) _
      ((ofPresheafHom R.toSource).vcomp U.toCurve)
      ((ofPresheafHom R.toBase).vcomp V.toCurve) :=
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        R.bicategoricalEquivalenceToSource U.toCurve).symm ≪≫
      Pseudofunctor.StrongTrans.associator R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.toCurve V.toCurve) U.toCurve ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} U.toCurve V.toCurve) ≪≫
      (Pseudofunctor.StrongTrans.associator R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.toCurve V.toCurve) V.toCurve).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        R.bicategoricalEquivalenceToBase V.toCurve
  have hgi_comp : (ofPresheafHom aR₀).vcomp (ofPresheafHom R.toSource) = schemeStackMap gi := by
    rw [HodgeAtoms.schemeStackMap_def, hgi]
    exact (HodgeAtoms.Stack.ofPresheafHom_comp_algSpace
      (A := AlgSpace.ofScheme.obj (π.U)) (B := ⟨R.space, R.isAlgebraicSpace⟩)
      (C := AlgSpace.ofScheme.obj U.curve) aR₀ R.toSource).symm
  have hgj_comp : (ofPresheafHom aR₀).vcomp (ofPresheafHom R.toBase) = schemeStackMap gj := by
    rw [HodgeAtoms.schemeStackMap_def, hgj]
    exact (HodgeAtoms.Stack.ofPresheafHom_comp_algSpace
      (A := AlgSpace.ofScheme.obj (π.U)) (B := ⟨R.space, R.isAlgebraicSpace⟩)
      (C := AlgSpace.ofScheme.obj V.curve) aR₀ R.toBase).symm
  let α : Cell(schemeStack (π.U), X;
      (schemeStackMap gj).vcomp V.toCurve, (schemeStackMap gi).vcomp U.toCurve) :=
    eqToIso (congrArg (fun m => m.vcomp V.toCurve) hgj_comp.symm) ≪≫
      Pseudofunctor.StrongTrans.associator (ofPresheafHom aR₀) (ofPresheafHom R.toBase) V.toCurve ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (ofPresheafHom aR₀) R_iso.symm ≪≫
      (Pseudofunctor.StrongTrans.associator (ofPresheafHom aR₀) (ofPresheafHom R.toSource) U.toCurve).symm ≪≫
      eqToIso (congrArg (fun m => m.vcomp U.toCurve) hgi_comp)
  have hgj_et : Etale gj := hπ
  have hgi_et : Etale gi :=
    nodalTest_atlas_src_etale (W := ⟨R.space, R.isAlgebraicSpace⟩) R.toSource hR_et_src aR₀
      π.isEtaleAtlas.etale gi hgi_comp
  have huR_src : uR ≫ R.toSource = yoneda.map k_U := by
    ext b x
    change R.toSource.app b (uR.app b x) = (yoneda.map k_U).app b x
    rw [HodgeAtoms.Stack.spaceRep_homOfStrongTrans_inv_app R Ψ b x]
    exact HodgeAtoms.Stack.SpaceRep.toSource_pointOf R _
  have huR_base : uR ≫ R.toBase = yoneda.map k_V := by
    ext b x
    change R.toBase.app b (uR.app b x) = (yoneda.map k_V).app b x
    rw [HodgeAtoms.Stack.spaceRep_homOfStrongTrans_inv_app R Ψ b x, SpaceRep.toBase_app]
    obtain ⟨e⟩ := R.objOf_pointOf_iso ((Ψ.app ⟨b⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm x))
    exact hom_eq (yoneda.obj V.curve) e.hom.snd
  have hp_bi : p₁ ≫ k_U = p₂ ≫ gi := by
    apply yoneda.map_injective
    rw [Functor.map_comp (f := p₁), Functor.map_comp (f := p₂), ← huR_src, hgi,
      ← Category.assoc, hcommR, Category.assoc]
  have hp_bj : p₁ ≫ k_V = p₂ ≫ gj := by
    apply yoneda.map_injective
    rw [Functor.map_comp (f := p₁), Functor.map_comp (f := p₂), ← huR_base, hgj,
      ← Category.assoc, hcommR, Category.assoc]
  refine ⟨W', π.U, p₁, p₂, gi, gj, α.symm, hp₁, hs₁, hgi_et, hgj_et, hp_bi, hp_bj, ?_⟩
  exact nodalTest_restrict_match U V k_U k_V e gi gj α p₁ p₂ hp_bi hp_bj
    (nodalAtlas_overlap_spaceRep_compat U.toCurve V.toCurve R k_U k_V e
      aR₀ gi gj hgi hgj hgi_comp hgj_comp p₁ p₂ hcommR hp_bi hp_bj)

end HodgeAtoms

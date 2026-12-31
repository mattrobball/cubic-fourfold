module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_flat
public import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.closed_substack_flat
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stack_lift
public import StacksFrontier.AlgebraicGeometry.Descent.IdealSheafFpqcDescent
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Descent.ClosedSubschemeLocalRepresentatives
public import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.Rigidity
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_theta_of_unique_aux1b

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

/-- For a closed substack `F` of the total space of a deformation space whose pullback along a
Rees chart atlas is cut out by the strict transform ideal, the restriction of the parameter map
to `F` is flat. -/
theorem flat_strictTransform_closedSubstack
    {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (T : Over (Spec (CommRingCat.of k)))
    (U : Scheme.{u}) (i : U ⟶ T.left) [AlgebraicGeometry.IsClosedImmersion i]
    (a : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.total.X)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hpar : a.vcomp D.parameter = schemeStackMap
      ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        AffineSpace.map PUnit.{u + 1} T.hom))
    (q : T.left.IdealSheafData)
    (F : ClosedSubstack D.total.X)
    (hF : ∀ (S : Scheme.{u}) (x : D.total.X.toSchPseudofunctor.obj ⟨op S⟩)
        (V' : Scheme.{u}) (p : V' ⟶ S)
        (v : V' ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left),
        Etale p → Surjective p →
        Nonempty (((a.app ⟨op V'⟩).toFunctor.obj (schemePt v)) ≅
          (D.total.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) →
        (F.objects.prop ⟨op S⟩ x ↔
          (strictTransformIdeal i.ker q).comap v = ⊥)) :
    IsFlatMorphismDMStacks ((F.inclusionOver D.total).left.vcomp D.parameter) := by
  classical
  refine isFlatMorphismDMStacks_closedSubstack_of_chart_flat (W := F) (a := a)
    haE haS hpar ?_
  intro J ιJ rJ hιJ hcartJ
  let A : Scheme.{u} := (Scheme.IdealSheafData.deformationSpace i.ker).left
  let K : A.IdealSheafData := strictTransformIdeal i.ker q
  let f0 : A ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) :=
    (Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
      AffineSpace.map PUnit.{u + 1} T.hom
  have hIdIso : ∀ (T' : Scheme.{u}) (x : D.total.X.toSchPseudofunctor.obj ⟨op T'⟩),
      Nonempty (x ≅ (D.total.X.toSchPseudofunctor.map (𝟙 T').op.toLoc).toFunctor.obj x) := by
    intro T' x
    refine ⟨?_⟩
    exact (asIso ((D.total.X.toSchPseudofunctor.mapId ⟨op T'⟩).hom.toNatTrans.app x)).symm
  have hprop_of_rJ : ∀ (J : Scheme.{u}) (ιJ : J ⟶ A)
      (rJ : StackInGroupoids.Hom (schemeStack J) F.toStack),
      IsTwoCartesian rJ (schemeStackMap ιJ) (F.inclusionOver D.total).left a →
      F.objects.prop ⟨op J⟩ ((a.app ⟨op J⟩).toFunctor.obj (schemePt ιJ)) := by
    intro J0 ιJ0 rJ0 hcart0
    let xJ : D.total.X.toSchPseudofunctor.obj ⟨op J0⟩ :=
      (a.app ⟨op J0⟩).toFunctor.obj (schemePt ιJ0)
    let zJ : (schemeStack J0).toSchPseudofunctor.obj ⟨op J0⟩ := schemePt (𝟙 J0)
    let yJ : F.toStack.toSchPseudofunctor.obj ⟨op J0⟩ :=
      (rJ0.app ⟨op J0⟩).toFunctor.obj zJ
    have hyprop : F.objects.prop ⟨op J0⟩
        (((F.inclusionOver D.total).left.app ⟨op J0⟩).toFunctor.obj yJ) := yJ.property
    obtain ⟨cell⟩ := hcart0.twoCell
    let cellJ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨op J0⟩)).app zJ
    have hcell : (((F.inclusionOver D.total).left.app ⟨op J0⟩).toFunctor.obj yJ) ≅ xJ := by
      have hv1 : ((rJ0.vcomp (F.inclusionOver D.total).left).app ⟨op J0⟩).toFunctor.obj zJ =
          ((F.inclusionOver D.total).left.app ⟨op J0⟩).toFunctor.obj
            ((rJ0.app ⟨op J0⟩).toFunctor.obj zJ) :=
        HodgeAtoms.Stack.aux_vcomp_app_obj rJ0 (F.inclusionOver D.total).left (b := ⟨op J0⟩) zJ
      have hv2 : (((schemeStackMap ιJ0).vcomp a).app ⟨op J0⟩).toFunctor.obj zJ =
          (a.app ⟨op J0⟩).toFunctor.obj
            (((schemeStackMap ιJ0).app ⟨op J0⟩).toFunctor.obj zJ) :=
        HodgeAtoms.Stack.aux_vcomp_app_obj (schemeStackMap ιJ0) a (b := ⟨op J0⟩) zJ
      have hR : (((schemeStackMap ιJ0).vcomp a).app ⟨op J0⟩).toFunctor.obj zJ = xJ := by
        rw [hv2, HodgeAtoms.Stack.schemeStackMap_obj_schemePt ιJ0 (op J0) (𝟙 J0)]
        dsimp [xJ, zJ]
        rw [Category.id_comp]
      exact eqToIso hv1.symm ≪≫ cellJ ≪≫ eqToIso hR
    haveI := F.isClosedUnderIsomorphisms
    exact ObjectProperty.prop_of_iso (P := F.objects.prop ⟨op J0⟩) hcell hyprop
  have hKcomap : K.comap ιJ = ⊥ := by
    have hxJ := hprop_of_rJ J ιJ rJ hcartJ
    exact (hF J ((a.app ⟨op J⟩).toFunctor.obj (schemePt ιJ)) J (𝟙 J) ιJ
      inferInstance inferInstance (hIdIso J _)).1 hxJ
  -- lift the canonical strict transform subscheme to J through hcartJ
  let T0 : Scheme.{u} := K.subscheme
  let z2 : (schemeStack A).toSchPseudofunctor.obj ⟨op T0⟩ := schemePt K.subschemeι
  let x0 : D.total.X.toSchPseudofunctor.obj ⟨op T0⟩ :=
    (a.app ⟨op T0⟩).toFunctor.obj z2
  have hKzero : K.comap K.subschemeι = ⊥ :=
    (Stacks.Divisors.comap_eq_bot_iff_le K K).2 le_rfl
  have hx0_prop : F.objects.prop ⟨op T0⟩ x0 :=
    (hF T0 x0 T0 (𝟙 T0) K.subschemeι inferInstance inferInstance (hIdIso T0 x0)).2 hKzero
  let z1 : F.toStack.toSchPseudofunctor.obj ⟨op T0⟩ := ⟨x0, hx0_prop⟩
  let γ : ((F.inclusionOver D.total).left.app ⟨op T0⟩).toFunctor.obj z1 ≅
      (a.app ⟨op T0⟩).toFunctor.obj z2 := Iso.refl x0
  obtain ⟨y0, ⟨-, ⟨hyleft⟩⟩⟩ :=
    HodgeAtoms.Stack.exists_lift_of_isTwoCartesian hcartJ T0 z1 z2 γ
  let gT : T0 ⟶ J := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj J) (op T0) y0
  have hgT : gT ≫ ιJ = K.subschemeι := by
    have hy0 : y0 = schemePt gT := HodgeAtoms.Stack.eq_schemePt_objEquiv (op T0) y0
    rw [hy0] at hyleft
    have hb : ((schemeStackMap ιJ).app (⟨op T0⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)).toFunctor.obj
        (schemePt gT) = schemePt (gT ≫ ιJ) :=
      HodgeAtoms.Stack.schemeStackMap_obj_schemePt ιJ (op T0) gT
    have hiso : schemePt (gT ≫ ιJ) ≅ schemePt K.subschemeι :=
      eqToIso hb.symm ≪≫ hyleft
    exact HodgeAtoms.Stack.eq_of_hom_schemePt hiso.hom
  have hker_le : ιJ.ker ≤ K := by
    have h := Stacks.AlgebraicGeometry.Scheme.IdealSheafData.ker_le_ker_comp gT ιJ
    rw [hgT, Scheme.IdealSheafData.ker_subschemeι] at h
    exact h
  obtain ⟨g0, hg0⟩ :=
    (Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_bot_iff_exists K ιJ).1 hKcomap
  have hK_le : K ≤ ιJ.ker := by
    obtain ⟨eK, heK⟩ := Stacks.AlgebraicGeometry.exists_iso_subscheme_ker ιJ (ιJ.ker) rfl
    have hcomp : (K.comap (ιJ.ker).subschemeι).comap eK.hom = ⊥ := by
      rw [← Scheme.IdealSheafData.comap_comp K eK.hom (ιJ.ker).subschemeι, heK]
      exact hKcomap
    have hzero : K.comap (ιJ.ker).subschemeι = ⊥ := by
      have h2 := Scheme.IdealSheafData.comap_comp
        (K.comap (ιJ.ker).subschemeι) eK.inv eK.hom
      rw [eK.inv_hom_id, Scheme.IdealSheafData.comap_id] at h2
      rw [h2, hcomp, Scheme.IdealSheafData.comap_bot]
    exact (Stacks.Divisors.comap_eq_bot_iff_le K ιJ.ker).mp hzero
  have hker_eq : ιJ.ker = K := le_antisymm hker_le hK_le
  have hker_eq_sub : ιJ.ker = K.subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hker_eq]
  haveI hg0Iso : IsIso g0 :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq ιJ K.subschemeι g0 hg0 hker_eq_sub
  change Flat (ιJ ≫ f0)
  rw [← hg0]
  rw [Category.assoc]
  have hchartFlat : Flat (K.subschemeι ≫ f0) := by
    change Flat ((strictTransformIdeal i.ker q).subschemeι ≫
      (Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        AffineSpace.map PUnit.{u + 1} T.hom)
    exact flat_strictTransformIdeal_subscheme (f := T.hom) (I := i.ker) (V := q)
  infer_instance

end HodgeAtoms.Stack

end

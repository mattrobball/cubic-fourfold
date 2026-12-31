module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1_public.totalPullbackIdentityComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R A P : Sheaf J CommRingCat.{w}} {S T : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S)

open RingedToposMorphism in
theorem traceKernel_inverse_left (A : Sheaf J CommRingCat.{w}) :
    (inverseImageTwoMorphismComparison
      (ringedToposIsoSymm (leftUnitor f)).toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison (GeometricMorphism.id J) f.geometric).hom.app A ≫
      (ringedInverseImage f.geometric).map ((inverseImageIdentityComparison J).hom.app A) =
      𝟙 _ := by
  let g : RingedToposMorphism A ((ringedInverseImage f.geometric).obj A) :=
    ⟨f.geometric, 𝟙 _⟩
  have h := (ringedToposIsoSymm (leftUnitor g)).structureMap_compat
  rw [ringedToposIsoSymm_toGeometricIso] at h ⊢
  change (inverseImageTwoMorphismComparison
    (geometricIsoFromInverseImage (f := f.geometric)
      (g := GeometricMorphism.comp (GeometricMorphism.id J) f.geometric)
      (Functor.leftUnitor f.geometric.L).symm)).hom.app A ≫
    (inverseImageCompositionComparison (GeometricMorphism.id J) f.geometric).hom.app A ≫
    (ringedInverseImage f.geometric).map ((inverseImageIdentityComparison J).hom.app A) ≫
    𝟙 _ = 𝟙 _ at h
  rw [Category.comp_id] at h
  exact h

open RingedToposMorphism in
theorem traceKernel_inverse_left_map (g : A ⟶ P)
    (b : (ringedInverseImage f.geometric).obj P ⟶ T) :
    (ringedInverseImage f.geometric).map g ≫ b =
    (inverseImageTwoMorphismComparison
      (ringedToposIsoSymm (leftUnitor f)).toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison (GeometricMorphism.id J) f.geometric).hom.app A ≫
      (ringedInverseImage f.geometric).map ((inverseImageIdentityComparison J).hom.app A ≫ g) ≫ b := by
  have aux {C₁ C₂ : Type (w+1)} [Category.{w} C₁] [Category.{w} C₂]
      (F : C₁ ⥤ C₂) {U V W : C₁} {L M : C₂} (i : F.obj V ⟶ L)
      (j : L ⟶ F.obj U) (k : U ⟶ V) (g : V ⟶ W) (b : F.obj W ⟶ M)
      (h : i ≫ j ≫ F.map k = 𝟙 _) :
      F.map g ≫ b = i ≫ j ≫ F.map (k ≫ g) ≫ b := by
    have e := congrArg (· ≫ F.map g ≫ b) h
    simp only [Category.assoc, Category.id_comp] at e
    rw [F.map_comp, Category.assoc]
    exact e.symm
  exact aux (ringedInverseImage f.geometric) _ _ ((inverseImageIdentityComparison J).hom.app A)
    g b (traceKernel_inverse_left f A)

variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

theorem traceKernel_paste_left (X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) :
    let _ := (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose_spec.2
    (ringedToposPastedPullbackComp (RingedToposMorphism.id R) f f
      (ringedToposIsoSymm (RingedToposMorphism.leftUnitor f))).inv.app X =
      (ringedToposTotalLeftPullback R S f).map ((totalPullbackIdentityComparison R).inv.app X) := by
  intro addI derI
  let _ := (ringedToposTotalLeftPullback_coherence.{w}.2.1 f).choose
  let _ := (ringedToposTotalLeftPullback_coherence.{w}.2.1 f).choose_spec
  let _ := (ringedToposTotalLeftPullback_coherence.{w}.2.1 (RingedToposMorphism.id S)).choose
  let _ := (ringedToposTotalLeftPullback_coherence.{w}.2.1 (RingedToposMorphism.id S)).choose_spec
  let _ := (ringedToposTotalLeftPullback_coherence.{w}.2.1 ((RingedToposMorphism.id R).comp f)).choose
  let _ := (ringedToposTotalLeftPullback_coherence.{w}.2.1 ((RingedToposMorphism.id R).comp f)).choose_spec
  let _ := (ringedToposTotalLeftPullback_coherence.{w}.2.1 (f.comp (RingedToposMorphism.id S))).choose
  let _ := (ringedToposTotalLeftPullback_coherence.{w}.2.1 (f.comp (RingedToposMorphism.id S))).choose_spec
  have hu : totalPullbackCompositionComparison (RingedToposMorphism.id R) f ≪≫
        Functor.isoWhiskerRight (totalPullbackIdentityComparison R) _ ≪≫
        Functor.leftUnitor _ =
      totalPullbackTwoMorphismComparison (RingedToposMorphism.leftUnitor f) := by
    refine Eq.trans ?_ (totalPullbackTwoMorphismComparison_eq_coherence (RingedToposMorphism.leftUnitor f)).symm
    exact (ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose_spec.2.2.2.2 f).1
  rw [ringedToposPastedPullbackComp_inv]
  erw [totalPullbackTwoMorphismComparison_symm (RingedToposMorphism.leftUnitor f), ← hu]
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Category.id_comp,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

theorem traceKernel_cotangent_left (g : A ⟶ P) (r : P ⟶ R) (q : T ⟶ S)
    (b : (ringedInverseImage f.geometric).obj P ⟶ T)
    (hb : (ringedInverseImage f.geometric).map r ≫ f.structureMap = b ≫ q)
    (hc : (ringedInverseImage f.geometric).map (g ≫ r) ≫ f.structureMap =
      ((ringedInverseImage f.geometric).map g ≫ b) ≫ q)
    (hi : (ringedInverseImage (RingedToposMorphism.id R).geometric).map (g ≫ r) ≫
      (RingedToposMorphism.id R).structureMap =
      ((RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ g) ≫ r) :
    let _ := (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose
    let _ := (modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)).choose_spec.2
    ringedToposCotangentMap (g ≫ r) q f _ hc =
      (ringedToposTotalLeftPullback R S f).map
        ((totalPullbackIdentityComparison R).inv.app
          ((DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))).obj (cotangentCochainComplexOfSheafMap.{w} (g ≫ r))) ≫
         ringedToposCotangentMap (g ≫ r) r (RingedToposMorphism.id R) _ hi) ≫
      ringedToposCotangentMap r q f b hb := by
  intro addI derI
  erw [Functor.map_comp (ringedToposTotalLeftPullback R S f), Category.assoc, ← traceKernel_paste_left f]
  refine ringedToposCotangentMap_paste (σP := ringedToposIsoSymm (RingedToposMorphism.leftUnitor f))
    (a₁ := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ g)
    (a₂ := b) ?_ hi hb hc
  exact traceKernel_inverse_left_map f g b

end HodgeAtoms.Stack

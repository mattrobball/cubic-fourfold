module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_proj_module_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_exact_iso_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_module_restriction_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

universe w

/-- Derived pullback comparison for a 2-cell `f.comp g ≅ h`, composed as
`Lf^* ⋙ Lg^* ≅ Lh^*`. -/
noncomputable def projDerivedIso
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    (h : Sheaf.RingedToposMorphism R T)
    (e : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp f g) h)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))] :
    Sheaf.ringedToposTotalLeftPullback R S f ⋙
        Sheaf.ringedToposTotalLeftPullback S T g ≅
      Sheaf.ringedToposTotalLeftPullback R T h := by
  have hf := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 f
  have hg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 g
  have hfg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (Sheaf.RingedToposMorphism.comp f g)
  have hh := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 h
  letI := hf.choose
  letI := hg.choose
  letI := hfg.choose
  letI := hh.choose
  letI := hf.choose_spec
  letI := hg.choose_spec
  letI := hfg.choose_spec
  letI := hh.choose_spec
  exact (Sheaf.totalPullbackCompositionComparison f g).symm ≪≫
    Sheaf.totalPullbackTwoMorphismComparison e

attribute [local instance] _root_.Child1

/-- Compatibility of the derived slice-projection comparison with the derived
module-restriction composition isomorphism. -/
theorem sliceProjDerived_compat_derivedModuleRestriction
    {D : Type w} [SmallCategory D]
    {K : GrothendieckTopology D}
    [HasSheafify K (Type w)]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {T : Sheaf K CommRingCat.{w}} {V V' : D} (b : V' ⟶ V)
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V')))]
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (rFl' : Sheaf.RingedToposMorphism T (T.over V'))
    (eFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (eFl' : rFl'.geometric.L ≅ K.overPullback (Type w) V')
    (hStructFl : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{w})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T))
    (hStructFl' : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl'.geometric).hom.app T ≫
        (sheafCompose (K.over V') (forget CommRingCat.{w})).map rFl'.structureMap =
      eFl'.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)) :
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.2
    letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V').Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overMap.{w} (ringCatSheaf T) b).Additive :=
      { map_add := by intros; rfl }
    letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))
    letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V')) :=
      inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V'))))
    let gFl := sliceMapRingedMorphism T b
    let resFl := Sheaf.ringedToposTotalLeftPullback T (T.over V) rFl
    let resFl' := Sheaf.ringedToposTotalLeftPullback T (T.over V') rFl'
    let gFlD := Sheaf.ringedToposTotalLeftPullback (T.over V) (T.over V') gFl
    let overMapT := (SheafOfModules.overMap.{w} (ringCatSheaf T) b).mapDerivedCategory
    let aFl := totalLeftPullback_exactIso T (T.over V) rFl
      (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)
      (sliceProj_modulePullbackIso T V rFl eFl hStructFl)
    let aFl' := totalLeftPullback_exactIso T (T.over V') rFl'
      (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V')
      (sliceProj_modulePullbackIso T V' rFl' eFl' hStructFl')
    let aGFl := totalLeftPullback_exactIso (T.over V) (T.over V') gFl
      (SheafOfModules.overMap.{w} (ringCatSheaf T) b)
      (sliceMapRingedMorphism_modulePullbackIso T b)
    let cFl := derivedSliceModuleRestrictionComp (ringCatSheaf T) b
    let projFlD := projDerivedIso rFl gFl rFl'
      (sliceProjTwoIso T b rFl rFl' eFl eFl' hStructFl hStructFl')
    Functor.isoWhiskerLeft resFl aGFl ≪≫
        Functor.isoWhiskerRight aFl overMapT ≪≫ cFl =
      projFlD ≪≫ aFl' := by
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V').1.2
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf T) V).2 b |>.2
  letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive :=
    { map_add := by intros; rfl }
  letI : (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V').Additive :=
    { map_add := by intros; rfl }
  letI : (SheafOfModules.overMap.{w} (ringCatSheaf T) b).Additive :=
    { map_add := by intros; rfl }
  letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V)) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))
  letI : HasDerivedCategory.{w} (SheafOfModules.{w} ((ringCatSheaf T).over V')) :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V'))))
  let f := rFl
  let g := sliceMapRingedMorphism T b
  let h' := rFl'
  let e := sliceProjTwoIso T b rFl rFl' eFl eFl' hStructFl hStructFl'
  have hf := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := T) (S := T.over V) f
  have hg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := T.over V) (S := T.over V') g
  have hh := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := T) (S := T.over V') h'
  have hfg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := T) (S := T.over V') (f.comp g)
  letI := hf.choose; letI := hg.choose; letI := hh.choose; letI := hfg.choose
  letI := hf.choose_spec; letI := hg.choose_spec; letI := hh.choose_spec
  letI := hfg.choose_spec
  have hproj : projDerivedIso rFl (sliceMapRingedMorphism T b) rFl'
        (sliceProjTwoIso T b rFl rFl' eFl eFl' hStructFl hStructFl') =
      ringedToposPastedPullbackComp rFl (sliceMapRingedMorphism T b) rFl'
        (ringedToposIsoSymm (sliceProjTwoIso T b rFl rFl' eFl eFl' hStructFl hStructFl')) := by
    change projDerivedIso f g h' e =
      ringedToposPastedPullbackComp f g h' (ringedToposIsoSymm e)
    have hsymm : Sheaf.totalPullbackTwoMorphismComparison (ringedToposIsoSymm e) =
        (Sheaf.totalPullbackTwoMorphismComparison e).symm := by
      have ht := Sheaf.totalPullbackTwoMorphismComparison_trans e (ringedToposIsoSymm e)
      have hid : e.trans (ringedToposIsoSymm e) =
          Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g) := by
        apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
        calc (e.trans (ringedToposIsoSymm e)).toGeometricIso.alpha
            = e.toGeometricIso.alpha ≪≫ e.toGeometricIso.alpha.symm := by
              simp only [Sheaf.RingedToposMorphism.Iso.trans_alpha,
                ringedToposIsoSymm_alpha]
          _ = Iso.refl _ := by apply Iso.ext; simp
          _ = (Sheaf.RingedToposMorphism.Iso.refl
                (Sheaf.RingedToposMorphism.comp f g)).toGeometricIso.alpha :=
              ((Sheaf.RingedToposMorphism.twoMorphismIdentity_projections _).1).symm
      have hrefl : Sheaf.totalPullbackTwoMorphismComparison
          (Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g)) =
          Iso.refl _ := by
        have h2 := Sheaf.totalPullbackTwoMorphismComparison_trans
          (Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g))
          (Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g))
        have hrr : (Sheaf.RingedToposMorphism.Iso.refl
              (Sheaf.RingedToposMorphism.comp f g)).trans
            (Sheaf.RingedToposMorphism.Iso.refl
              (Sheaf.RingedToposMorphism.comp f g)) =
            Sheaf.RingedToposMorphism.Iso.refl (Sheaf.RingedToposMorphism.comp f g) := by
          apply Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq
          rw [Sheaf.RingedToposMorphism.Iso.trans_alpha,
            Sheaf.RingedToposMorphism.Iso.refl_alpha,
            CategoryTheory.Iso.refl_trans]
        rw [hrr] at h2
        apply Iso.ext
        have h3 := congrArg Iso.hom h2
        exact (cancel_epi (Sheaf.totalPullbackTwoMorphismComparison
          (Sheaf.RingedToposMorphism.Iso.refl
            (Sheaf.RingedToposMorphism.comp f g))).hom).mp
          (by simpa [Category.comp_id] using h3.symm)
      rw [hid, hrefl] at ht
      apply Iso.ext
      exact (cancel_epi (Sheaf.totalPullbackTwoMorphismComparison e).hom).mp
        (by simpa using (congrArg Iso.hom ht).symm)
    let P := ringedToposPastedPullbackComp f g h' (ringedToposIsoSymm e)
    let Q := projDerivedIso f g h' e
    let A := (Sheaf.totalPullbackTwoMorphismComparison e).inv ≫
      (Sheaf.totalPullbackCompositionComparison f g).hom
    have hP : P.inv = A := by
      have h := ringedToposPastedPullbackComp_inv.{w} f g h' (ringedToposIsoSymm e)
      rw [hsymm] at h
      simpa only [P, A, Iso.symm_hom] using h
    have hQ : Q.inv = A := by
      simp only [Q, A, projDerivedIso, Iso.trans_inv, Iso.symm_inv]
    have hA : A ≫ P.hom = 𝟙 _ := by
      rw [← hP]
      exact Iso.inv_hom_id P
    have hB : A ≫ Q.hom = 𝟙 _ := by
      simp only [A, Q, projDerivedIso, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
    have hhom : P.hom = Q.hom := (cancel_epi A).mp (hA.trans hB.symm)
    change Q = P
    exact Iso.ext hhom.symm
  have h := totalLeftPullback_exactIso_comp.{w}
    (R := T) (S := T.over V) (T := T.over V')
    (f := rFl) (g := sliceMapRingedMorphism T b) (h := rFl')
    (e := sliceProjTwoIso T b rFl rFl' eFl eFl' hStructFl hStructFl')
    (F := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)
    (G := SheafOfModules.overMap.{w} (ringCatSheaf T) b)
    (Hfun := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V')
    (bF := sliceProj_modulePullbackIso T V rFl eFl hStructFl)
    (bG := sliceMapRingedMorphism_modulePullbackIso T b)
    (bH := sliceProj_modulePullbackIso T V' rFl' eFl' hStructFl')
    (θ := SheafOfModules.overFunctorMap.{w} (ringCatSheaf T) b)
    (sliceProjTwoIso_modulePullback_triangle T b rFl rFl' eFl eFl' hStructFl hStructFl')
  have hcf : derivedSliceModuleRestrictionComp (ringCatSheaf T) b =
      Functor.mapDerivedCategoryCompIso (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)
        (SheafOfModules.overMap.{w} (ringCatSheaf T) b) ≪≫
      NatIso.mapDerivedCategory (SheafOfModules.overFunctorMap.{w} (ringCatSheaf T) b) := by
    rw [derivedSliceModuleRestrictionComp_def]
    congr 1
    apply Iso.ext
    apply Localization.natTrans_ext
      (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T)))
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    intro X
    rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app,
      NatIso.mapDerivedCategory_hom, NatTrans.mapDerivedCategory_app_Q_obj]
    simp only [Localization.Lifting.iso]
    have hhom : (NatIso.mapHomologicalComplex
        (SheafOfModules.overFunctorMap.{w} (ringCatSheaf T) b) (ComplexShape.up ℤ)).hom =
        NatTrans.mapHomologicalComplex
          (SheafOfModules.overFunctorMap.{w} (ringCatSheaf T) b).hom (ComplexShape.up ℤ) := by
      apply NatTrans.ext
      funext Y
      apply HomologicalComplex.hom_ext
      intro n
      rw [NatIso.mapHomologicalComplex_hom_app_f, NatTrans.mapHomologicalComplex_app_f]
    have hwhisk : (Functor.isoWhiskerRight
        (NatIso.mapHomologicalComplex
          (SheafOfModules.overFunctorMap.{w} (ringCatSheaf T) b) (ComplexShape.up ℤ))
        DerivedCategory.Q).hom.app X =
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (SheafOfModules.overFunctorMap.{w} (ringCatSheaf T) b).hom
            (ComplexShape.up ℤ)).app X) := by
      change DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (SheafOfModules.overFunctorMap.{w} (ringCatSheaf T) b) (ComplexShape.up ℤ)).hom.app X) =
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (SheafOfModules.overFunctorMap.{w} (ringCatSheaf T) b).hom
            (ComplexShape.up ℤ)).app X)
      rw [hhom]
    rw [hwhisk]
  simpa [hproj, hcf] using h


end HodgeAtoms.Stack

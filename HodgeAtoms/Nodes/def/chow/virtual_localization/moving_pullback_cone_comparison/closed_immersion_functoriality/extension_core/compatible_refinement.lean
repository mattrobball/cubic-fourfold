module
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.target_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame


public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_frame_splitting
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.free_refinement
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- On a refinement over the identity the comparison of pullbacks is compatible
both with the cochain comparison and with the descended cotangent morphisms. -/
theorem coneSpecialization_compatibleRefinement (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) {c b : RelativeConeEmbeddingChart p}
    (sq : RelativeChartSquare (p := p) (p' := p) (g := 𝟙 X.toSchPseudofunctor)
      (i := 𝟙 S.toSchPseudofunctor) ((Bicategory.leftUnitor p) ≪≫ (Bicategory.rightUnitor p).symm) c b)
    (I : RelativeDmCotangentPresentation (schemeStackMap c.i))
    (I' : RelativeDmCotangentPresentation (schemeStackMap b.i)) :
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.U)
    let hP := (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)).isAlgebraicStack
    let hP' := (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.P)).isAlgebraicStack
    let R := structureSheafCommRing X.toSchPseudofunctor
    let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
    let RV := structureSheafCommRing (schemeStack b.U).toSchPseudofunctor
    let f := inducedEtaleRingedToposMorphism c.toSource hX hU
    let g := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hV
    let h := inducedEtaleRingedToposMorphism b.toSource hX hV
    let F := Sheaf.modulePullback R RU f
    let G := Sheaf.modulePullback RU RV g
    let H := Sheaf.modulePullback R RV h
    let L := dmStackDerivedPullback c.toSource hX hU
    let LG := Sheaf.ringedToposTotalLeftPullback RU RV g
    let LH := dmStackDerivedPullback b.toSource hX hV
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU f).choose
    letI : G.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV g).choose
    letI : H.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RV h).choose
    ∃ (a : LH ⟶ L ⋙ LG) (m : H ≅ F ⋙ G)
      (d : LG.obj (I.cotangentObject hU hP) ⟶ I'.cotangentObject hV hP'),
      IsIso d ∧
      (∀ K : CochainComplex Mod(X.toSchPseudofunctor) ℤ,
        a.app (DerivedCategory.Q.obj K) ≫ LG.map ((Sheaf.ringedToposPullbackCochainComparison R RU f).app K) ≫
          (Sheaf.ringedToposPullbackCochainComparison RU RV g).app ((F.mapHomologicalComplex (.up ℤ)).obj K) =
        (Sheaf.ringedToposPullbackCochainComparison R RV h).app K ≫ DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex m (.up ℤ)).hom.app K)) ∧
      (RelativeDmCotangentDescent hX hV hS hP' p (schemeStackMap b.i)
        b.toSource b.toTarget b.overTarget.symm A I').val =
        a.app (A.cotangentObject hX hS) ≫ LG.map
          (RelativeDmCotangentDescent hX hU hS hP p (schemeStackMap c.i)
            c.toSource c.toTarget c.overTarget.symm A I).val ≫ d := by
  intro hU hV hP hP' R RU RV f g h F G H L LG LH
  let : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU f).choose
  let : G.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV g).choose
  let : H.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RV h).choose
  let src' : (schemeStack b.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := b.toSource
  let tgt' : (schemeStack b.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := b.toTarget
  let emb' : (schemeStack b.U).toSchPseudofunctor ⟶ (schemeStack b.P).toSchPseudofunctor :=
    schemeStackMap b.i
  let emb : (schemeStack c.U).toSchPseudofunctor ⟶ (schemeStack c.P).toSchPseudofunctor :=
    schemeStackMap c.i
  let arr' : (schemeStack b.P).toSchPseudofunctor ⟶ (schemeStack c.P).toSchPseudofunctor :=
    schemeStackMap sq.r
  let arr : (schemeStack b.U).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    schemeStackMap sq.h
  let src : (schemeStack c.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := c.toSource
  let tgt : (schemeStack c.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := c.toTarget
  let eId : (𝟙 X.toSchPseudofunctor) ≫ p ≅ p ≫ (𝟙 S.toSchPseudofunctor) :=
    Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm
  let α : src' ≅ arr ≫ src :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) src').symm ≪≫ sq.c₁
  let β : tgt' ≅ arr' ≫ tgt :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) tgt').symm ≪≫ sq.c₂
  have hγ_eq : arr ≫ emb = emb' ≫ arr' :=
    (HodgeAtoms.Stack.schemeStackMap_comp_eq sq.h c.i).symm.trans <|
      (congrArg HodgeAtoms.schemeStackMap sq.isPullback.w.symm).trans
        (HodgeAtoms.Stack.schemeStackMap_comp_eq b.i sq.r)
  let γ : arr ≫ emb ≅ emb' ≫ arr' := eqToIso hγ_eq
  let fg : Sheaf.RingedToposMorphism R RV :=
    inducedEtaleRingedToposMorphism ((schemeStackMap sq.h).vcomp c.toSource) hX hV
  let e₁ : Sheaf.RingedToposMorphism.Iso h fg := etaleRingedToposTwoCellIso hX hV α
  let e₂ : Sheaf.RingedToposMorphism.Iso fg (Sheaf.RingedToposMorphism.comp f g) :=
    etaleRingedToposCompositionIso c.toSource (schemeStackMap sq.h) hX hU hV
  let e : Sheaf.RingedToposMorphism.Iso h (Sheaf.RingedToposMorphism.comp f g) :=
    Sheaf.RingedToposMorphism.Iso.trans e₁ e₂
  let aIso : LH ≅ L ⋙ LG :=
    dmEtaleDerivedTwoMorphism hX hV α ≪≫
      dmDerivedPullbackCompIso c.toSource (schemeStackMap sq.h) hX hU hV
  let m : H ≅ F ⋙ G :=
    Sheaf.modulePullbackTwoIso.{1} e ≪≫ Sheaf.modulePullbackCompIso.{1} f g
  let d : LG.obj (I.cotangentObject hU hP) ⟶ I'.cotangentObject hV hP' :=
    (RelativeDmCotangentDescent hU hV hP hP' emb emb' arr arr' γ I I').val
  have hflat : Flat sq.r := sq.flat
  refine ⟨aIso.hom, m, d, isIso_cotangentDescent_of_schemePullback sq.isPullback.flip hU hV hP hP' γ I I', ?_, ?_⟩
  · intro K
    let : (Sheaf.modulePullback R RU f).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU f).choose
    let : ((Sheaf.modulePullback R RU f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU f).choose_spec.2
    let : (Sheaf.modulePullback RU RV g).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV g).choose
    let : ((Sheaf.modulePullback RU RV g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV g).choose_spec.2
    let : (Sheaf.modulePullback R RV h).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RV h).choose
    let : ((Sheaf.modulePullback R RV h).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RV h).choose_spec.2
    let : (Sheaf.modulePullback R RV fg).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RV fg).choose
    let : ((Sheaf.modulePullback R RV fg).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RV fg).choose_spec.2
    let : (Sheaf.modulePullback R RV (Sheaf.RingedToposMorphism.comp f g)).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RV (Sheaf.RingedToposMorphism.comp f g)).choose
    let : ((Sheaf.modulePullback R RV (Sheaf.RingedToposMorphism.comp f g)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RV
        (Sheaf.RingedToposMorphism.comp f g)).choose_spec.2
    have ha₁ : dmEtaleDerivedTwoMorphism hX hV α =
        Sheaf.totalPullbackTwoMorphismComparison.{1} e₁ :=
      dmEtaleDerivedTwoMorphism_eq hX hV α
    have ha₂ : dmDerivedPullbackCompIso c.toSource (schemeStackMap sq.h) hX hU hV =
        Sheaf.totalPullbackTwoMorphismComparison.{1} e₂ ≪≫
          Sheaf.totalPullbackCompositionComparison.{1} f g :=
      dmDerivedPullbackCompIso_eq c.toSource (schemeStackMap sq.h) hX hU hV
    have ha₃ : Sheaf.totalPullbackTwoMorphismComparison.{1} e =
        Sheaf.totalPullbackTwoMorphismComparison.{1} e₁ ≪≫
          Sheaf.totalPullbackTwoMorphismComparison.{1} e₂ :=
      Sheaf.totalPullbackTwoMorphismComparison_trans e₁ e₂
    have ha : aIso =
        Sheaf.totalPullbackTwoMorphismComparison.{1} e ≪≫
          Sheaf.totalPullbackCompositionComparison.{1} f g := by
      have h0 : aIso =
          Sheaf.totalPullbackTwoMorphismComparison.{1} e₁ ≪≫
            (Sheaf.totalPullbackTwoMorphismComparison.{1} e₂ ≪≫
              Sheaf.totalPullbackCompositionComparison.{1} f g) :=
        congrArg₂ Iso.trans ha₁ ha₂
      exact h0.trans ((Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ _) ha₃.symm))
    have hside : ∀ {C₁ C₂ C₃ : Type 1} [SmallCategory.{1} C₁] [SmallCategory.{1} C₂] [SmallCategory.{1} C₃]
        {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
        {R₁ : Sheaf J₁ CommRingCat.{1}} {R₂ : Sheaf J₂ CommRingCat.{1}} {R₃ : Sheaf J₃ CommRingCat.{1}}
        [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R₁))]
        [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R₂))]
        [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R₃))]
        (f₁ : Sheaf.RingedToposMorphism R₁ R₂) (g₁ : Sheaf.RingedToposMorphism R₂ R₃)
        (h₁ : Sheaf.RingedToposMorphism R₁ R₃)
        (e₀ : Sheaf.RingedToposMorphism.Iso h₁ (Sheaf.RingedToposMorphism.comp f₁ g₁))
        [(Sheaf.modulePullback R₁ R₂ f₁).Additive]
        [((Sheaf.modulePullback R₁ R₂ f₁).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).HasLeftDerivedFunctor
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(Sheaf.modulePullback R₂ R₃ g₁).Additive]
        [((Sheaf.modulePullback R₂ R₃ g₁).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).HasLeftDerivedFunctor
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(Sheaf.modulePullback R₁ R₃ h₁).Additive]
        [((Sheaf.modulePullback R₁ R₃ h₁).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            DerivedCategory.Qh).HasLeftDerivedFunctor
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(Sheaf.modulePullback R₁ R₃ (Sheaf.RingedToposMorphism.comp f₁ g₁)).Additive]
        [((Sheaf.modulePullback R₁ R₃ (Sheaf.RingedToposMorphism.comp f₁ g₁)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
            (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        (X₀ : CochainComplex (SheafOfModules.{1} (ringCatSheaf R₁)) ℤ),
        (Sheaf.totalPullbackTwoMorphismComparison.{1} e₀ ≪≫
            Sheaf.totalPullbackCompositionComparison.{1} f₁ g₁).hom.app (DerivedCategory.Q.obj X₀) ≫
          (Sheaf.ringedToposTotalLeftPullback R₂ R₃ g₁).map
            ((Sheaf.ringedToposPullbackCochainComparison R₁ R₂ f₁).app X₀) ≫
          (Sheaf.ringedToposPullbackCochainComparison R₂ R₃ g₁).app
            (((Sheaf.modulePullback R₁ R₂ f₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj X₀) =
        (Sheaf.ringedToposPullbackCochainComparison R₁ R₃ h₁).app X₀ ≫
          DerivedCategory.Q.map
            ((NatIso.mapHomologicalComplex
              (Sheaf.modulePullbackTwoIso.{1} e₀ ≪≫ Sheaf.modulePullbackCompIso.{1} f₁ g₁)
              (ComplexShape.up ℤ)).hom.app X₀) := by
      intro C₁ C₂ C₃ _ _ _ J₁ J₂ J₃ R₁ R₂ R₃ _ _ _ f₁ g₁ h₁ e₀ _ _ _ _ _ _ _ _ X₀
      have h1 := Sheaf.ringedToposCochainComparison_comp f₁ g₁ X₀
      have h2 := Sheaf.ringedToposCochainComparison_twoIso e₀ X₀
      rw [Iso.trans_hom, NatTrans.comp_app]
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (CategoryStruct.comp _) h1).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (fun u => u ≫ _) h2).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine congrArg (CategoryStruct.comp _) ?_
      exact (DerivedCategory.Q.map_comp _ _).symm
    rw [ha]
    exact hside (R₁ := R) (R₂ := RU) (R₃ := RV) f g h e K
  · let ov' : emb' ≫ tgt' ≅ src' ≫ p := b.overTarget
    let ov : emb ≫ tgt ≅ src ≫ p := c.overTarget
    have h₀ := (chartPastingIsoA_def eId c b).symm.trans (sq.pasting.trans
      (chartPastingIsoB_def c b sq.h sq.r sq.isPullback sq.c₁ sq.c₂))
    have hwh : ∀ {u p' b' : SchPseudofunctor.{0}} {a₁ a₂ : u ⟶ p'} (heq : a₁ = a₂)
        (t : p' ⟶ b') {c₀ : u ⟶ b'} (o : a₂ ≫ t ≅ c₀) (o' : a₁ ≫ t ≅ c₀),
        HEq o o' → Bicategory.whiskerRightIso (eqToIso heq) t ≪≫ o = o' := by
      intro u p' b' a₁ a₂ heq t c₀ o o' ho
      subst heq
      obtain rfl := eq_of_heq ho
      apply Iso.ext
      simp
    have h₁ : Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def b.i)) tgt' ≪≫
        b.overTarget = ov' := hwh _ _ _ _ HEq.rfl
    have h₂ : Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def c.i)) tgt ≪≫
        c.overTarget = ov := hwh _ _ _ _ HEq.rfl
    dsimp only at h₀
    rw [h₁, h₂] at h₀
    have h_chart_cells : ∀ {𝓑 : Type 2} [Bicategory.{1, 1} 𝓑] {u' p' x' b' u p₀ x b₀ : 𝓑}
        {emb' : u' ⟶ p'} {tgt' : p' ⟶ b'} {src' : u' ⟶ x'} {q' : x' ⟶ b'} {g₀ : x' ⟶ x}
        {i₀ : b' ⟶ b₀} {q : x ⟶ b₀} {emb : u ⟶ p₀} {tgt : p₀ ⟶ b₀} {src : u ⟶ x}
        {h₀ : u' ⟶ u} {r₀ : p' ⟶ p₀}
        (ov' : emb' ≫ tgt' ≅ src' ≫ q') (ov : emb ≫ tgt ≅ src ≫ q) (e : g₀ ≫ q ≅ q' ≫ i₀)
        (c₁ : src' ≫ g₀ ≅ h₀ ≫ src) (c₂ : tgt' ≫ i₀ ≅ r₀ ≫ tgt) (w : emb' ≫ r₀ ≅ h₀ ≫ emb),
        Bicategory.whiskerRightIso ov' i₀ ≪≫ α_ src' q' i₀ ≪≫
            Bicategory.whiskerLeftIso src' e.symm ≪≫ (α_ src' g₀ q).symm =
          α_ emb' tgt' i₀ ≪≫ Bicategory.whiskerLeftIso emb' c₂ ≪≫ (α_ emb' r₀ tgt).symm ≪≫
            Bicategory.whiskerRightIso w tgt ≪≫ α_ h₀ emb tgt ≪≫
            Bicategory.whiskerLeftIso h₀ ov ≪≫ (α_ h₀ src q).symm ≪≫
            Bicategory.whiskerRightIso c₁.symm q →
        Bicategory.whiskerRightIso c₁ q ≪≫ (α_ h₀ src q ≪≫ Bicategory.whiskerLeftIso h₀ ov.symm ≪≫
            (α_ h₀ emb tgt).symm ≪≫ Bicategory.whiskerRightIso w.symm tgt ≪≫ α_ emb' r₀ tgt) =
          (α_ src' g₀ q ≪≫ Bicategory.whiskerLeftIso src' e ≪≫ (α_ src' q' i₀).symm ≪≫
            Bicategory.whiskerRightIso ov'.symm i₀ ≪≫ α_ emb' tgt' i₀) ≪≫
            Bicategory.whiskerLeftIso emb' c₂ := by
      intro 𝓑 _ u' p' x' b' u p₀ x b₀ emb' tgt' src' q' g₀ i₀ q emb tgt src h₀ r₀
        ov' ov e c₁ c₂ w hpasting
      have hmove : ∀ {C : Type 1} [Category.{1} C] {x₁ x₂ x₃ x₄ : C}
          (P : x₁ ≅ x₂) (Q : x₁ ≅ x₃) (R : x₃ ≅ x₄) (S₀ : x₂ ≅ x₄),
          P = Q ≪≫ R ≪≫ S₀.symm → S₀ ≪≫ R.symm = P.symm ≪≫ Q := by
        intro C _ x₁ x₂ x₃ x₄ P Q R S₀ hP
        subst hP; apply Iso.ext; simp
      have key := hmove
        (Bicategory.whiskerRightIso ov' i₀ ≪≫ α_ src' q' i₀ ≪≫
          Bicategory.whiskerLeftIso src' e.symm ≪≫ (α_ src' g₀ q).symm)
        (α_ emb' tgt' i₀ ≪≫ Bicategory.whiskerLeftIso emb' c₂)
        ((α_ emb' r₀ tgt).symm ≪≫ Bicategory.whiskerRightIso w tgt ≪≫ α_ h₀ emb tgt ≪≫
          Bicategory.whiskerLeftIso h₀ ov ≪≫ (α_ h₀ src q).symm)
        (Bicategory.whiskerRightIso c₁ q)
        (hpasting.trans (by apply Iso.ext; simp))
      have key' := congrArg Iso.hom key
      apply Iso.ext
      simpa using key'
    have h_cells :
        Bicategory.whiskerRightIso sq.c₁ p ≪≫
          (α_ arr src p ≪≫ Bicategory.whiskerLeftIso arr ov.symm ≪≫
            (α_ arr emb tgt).symm ≪≫ Bicategory.whiskerRightIso γ tgt ≪≫ α_ emb' arr' tgt) =
        (α_ src' (𝟙 X.toSchPseudofunctor) p ≪≫ Bicategory.whiskerLeftIso src' eId ≪≫
            (α_ src' p (𝟙 S.toSchPseudofunctor)).symm ≪≫
            Bicategory.whiskerRightIso ov'.symm (𝟙 S.toSchPseudofunctor) ≪≫
            α_ emb' tgt' (𝟙 S.toSchPseudofunctor)) ≪≫
          Bicategory.whiskerLeftIso emb' sq.c₂ := by
      have h3 := h_chart_cells ov' ov eId sq.c₁ sq.c₂ _ h₀
      rwa [iso_to_schemeStack_eq (Iso.symm _) γ] at h3
    have h_unit_gen : ∀ {𝓑 : Type 2} [Bicategory.{1, 1} 𝓑] {u' p' x s : 𝓑}
        (emb' : u' ⟶ p') (tgt' : p' ⟶ s) (src' : u' ⟶ x) (q : x ⟶ s)
        (ov' : emb' ≫ tgt' ≅ src' ≫ q),
        Bicategory.whiskerRightIso (Bicategory.rightUnitor src').symm q ≪≫
          (α_ src' (𝟙 x) q ≪≫
            Bicategory.whiskerLeftIso src' (Bicategory.leftUnitor q ≪≫ (Bicategory.rightUnitor q).symm) ≪≫
            (α_ src' q (𝟙 s)).symm ≪≫
            Bicategory.whiskerRightIso ov'.symm (𝟙 s) ≪≫
            α_ emb' tgt' (𝟙 s)) =
        ov'.symm ≪≫ Bicategory.whiskerLeftIso emb' (Bicategory.rightUnitor tgt').symm := by
      intro 𝓑 _ u' p' x s emb' tgt' src' q ov'
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
      rw [← Category.assoc (α_ src' (𝟙 x) q).hom,
        Bicategory.triangle, ← Category.assoc, ← Bicategory.comp_whiskerRight,
        Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]
      rw [← Category.assoc (src' ◁ (Bicategory.rightUnitor q).inv), ← Bicategory.rightUnitor_comp_inv]
      rw [← Category.assoc (Bicategory.rightUnitor (src' ≫ q)).inv,
        ← Bicategory.rightUnitor_inv_naturality]
      rw [Category.assoc, Bicategory.rightUnitor_comp_inv, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have h_unit := h_unit_gen emb' tgt' src' p ov'
    have hcompat :
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫
          ((Bicategory.associator arr src p) ≪≫ Bicategory.whiskerLeftIso arr ov.symm ≪≫
            (Bicategory.associator arr emb tgt).symm ≪≫ Bicategory.whiskerRightIso γ tgt ≪≫
            Bicategory.associator emb' arr' tgt) =
        ov'.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) emb' β := by
      have hL : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p =
          Bicategory.whiskerRightIso (Bicategory.rightUnitor src').symm p ≪≫
            Bicategory.whiskerRightIso sq.c₁ p := by
        apply Iso.ext; simp [α]
      have hR : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) emb' β =
          Bicategory.whiskerLeftIso emb' (Bicategory.rightUnitor tgt').symm ≪≫
            Bicategory.whiskerLeftIso emb' sq.c₂ := by
        apply Iso.ext; simp [β]
      calc Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α p ≪≫ _
          = (Bicategory.whiskerRightIso (Bicategory.rightUnitor src').symm p ≪≫
              Bicategory.whiskerRightIso sq.c₁ p) ≪≫ _ := congrArg (· ≪≫ _) hL
        _ = Bicategory.whiskerRightIso (Bicategory.rightUnitor src').symm p ≪≫
              (Bicategory.whiskerRightIso sq.c₁ p ≪≫ _) := Iso.trans_assoc _ _ _
        _ = Bicategory.whiskerRightIso (Bicategory.rightUnitor src').symm p ≪≫
              ((α_ src' (𝟙 X.toSchPseudofunctor) p ≪≫ Bicategory.whiskerLeftIso src' eId ≪≫
                (α_ src' p (𝟙 S.toSchPseudofunctor)).symm ≪≫
                Bicategory.whiskerRightIso ov'.symm (𝟙 S.toSchPseudofunctor) ≪≫
                α_ emb' tgt' (𝟙 S.toSchPseudofunctor)) ≪≫
                Bicategory.whiskerLeftIso emb' sq.c₂) := congrArg (_ ≪≫ ·) h_cells
        _ = (Bicategory.whiskerRightIso (Bicategory.rightUnitor src').symm p ≪≫
              (α_ src' (𝟙 X.toSchPseudofunctor) p ≪≫ Bicategory.whiskerLeftIso src' eId ≪≫
                (α_ src' p (𝟙 S.toSchPseudofunctor)).symm ≪≫
                Bicategory.whiskerRightIso ov'.symm (𝟙 S.toSchPseudofunctor) ≪≫
                α_ emb' tgt' (𝟙 S.toSchPseudofunctor))) ≪≫
              Bicategory.whiskerLeftIso emb' sq.c₂ := (Iso.trans_assoc _ _ _).symm
        _ = (ov'.symm ≪≫ Bicategory.whiskerLeftIso emb' (Bicategory.rightUnitor tgt').symm) ≪≫
              Bicategory.whiskerLeftIso emb' sq.c₂ := congrArg (· ≪≫ _) h_unit
        _ = ov'.symm ≪≫ (Bicategory.whiskerLeftIso emb' (Bicategory.rightUnitor tgt').symm ≪≫
              Bicategory.whiskerLeftIso emb' sq.c₂) := Iso.trans_assoc _ _ _
        _ = ov'.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) emb' β :=
              congrArg (_ ≪≫ ·) hR.symm
    have htr := relativeDmCotangentDescent_val_transport (X := X) (S := S)
      (X' := schemeStack b.U) (S' := schemeStack b.P)
      (f := p) (f' := emb') (A := A) (A' := I')
      hX hV hS hP' α β hcompat
    have hcomp := relativeDmCotangentDescent_comp hX hU hV hS hP hP'
      (f := p) (f' := emb) (f'' := emb')
      (g := src) (h := tgt) (g' := arr) (h' := arr')
      (e := ov.symm) (e' := γ) A I I'
    have hstep :
        (RelativeDmCotangentDescent hX hV hS hP' p emb' src' tgt' ov'.symm A I').val =
          (dmEtaleDerivedTwoMorphism hX hV α).hom.app (A.cotangentObject hX hS) ≫
            (RelativeDmCotangentDescent hX hV hS hP' p emb' (arr ≫ src) (arr' ≫ tgt)
              ((Bicategory.associator arr src p) ≪≫ Bicategory.whiskerLeftIso arr ov.symm ≪≫
                (Bicategory.associator arr emb tgt).symm ≪≫ Bicategory.whiskerRightIso γ tgt ≪≫
                Bicategory.associator emb' arr' tgt) A I').val := by
      have hinv : (dmEtaleDerivedTwoMorphism hX hV α).hom.app (A.cotangentObject hX hS) ≫
          (dmEtaleDerivedTwoMorphism hX hV α).inv.app (A.cotangentObject hX hS) = 𝟙 _ :=
        Iso.hom_inv_id_app (dmEtaleDerivedTwoMorphism hX hV α) (A.cotangentObject hX hS)
      exact ((Category.id_comp _).symm.trans <|
        (congrArg (· ≫ _) hinv.symm).trans <|
          (Category.assoc _ _ _).trans <|
            congrArg ((dmEtaleDerivedTwoMorphism hX hV α).hom.app (A.cotangentObject hX hS) ≫ ·)
              htr.symm)
    exact hstep.trans <|
      (congrArg ((dmEtaleDerivedTwoMorphism hX hV α).hom.app (A.cotangentObject hX hS) ≫ ·) hcomp).trans <|
        (Category.assoc _ _ _).symm

end HodgeAtoms.Stack

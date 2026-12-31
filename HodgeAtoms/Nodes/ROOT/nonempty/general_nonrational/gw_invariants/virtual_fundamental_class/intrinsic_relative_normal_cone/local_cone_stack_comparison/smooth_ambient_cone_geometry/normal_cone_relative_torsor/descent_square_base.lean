module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_pullback_homology_comp_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_terminal
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit

public section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackRightUnitInv_base
    {X X' : StackInGroupoids.{u}} (hP : IsDeligneMumford X) (hP' : IsDeligneMumford X')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (Labs : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :
    (dmEtaleDerivedTwoMorphism hP hP' (Bicategory.rightUnitor g)).inv.app Labs ≫
      (dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) g hP hP hP').hom.app Labs =
      (dmStackDerivedPullback g hP hP').map
        ((dmDerivedPullbackIdentityIso X hP).inv.app Labs) := by
  have happ : (dmEtaleDerivedTwoMorphism hP hP' (Bicategory.rightUnitor g)).hom.app Labs =
      (dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) g hP hP hP').hom.app Labs ≫
        (dmStackDerivedPullback g hP hP').map
          ((dmDerivedPullbackIdentityIso X hP).hom.app Labs) := by
    have h := congrArg (fun z => z.hom.app Labs)
      (dmEtaleDerivedPullbackRightUnit hP hP' g)
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
    exact h.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  apply (cancel_mono ((dmStackDerivedPullback g hP hP').map
    ((dmDerivedPullbackIdentityIso X hP).hom.app Labs))).mp
  simp only [Category.assoc, ← happ, Iso.inv_hom_id_app, ← Functor.map_comp]
  exact (CategoryTheory.Functor.map_id _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackLeftUnitInv_base
    {X X' : StackInGroupoids.{u}} (hP : IsDeligneMumford X) (hP' : IsDeligneMumford X')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (Labs : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :
    (dmEtaleDerivedTwoMorphism hP hP' (Bicategory.leftUnitor g)).inv.app Labs ≫
      (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hP hP' hP').hom.app Labs =
      (dmDerivedPullbackIdentityIso X' hP').inv.app
        ((dmStackDerivedPullback g hP hP').obj Labs) := by
  have happ : (dmEtaleDerivedTwoMorphism hP hP' (Bicategory.leftUnitor g)).hom.app Labs =
      (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hP hP' hP').hom.app Labs ≫
        (dmDerivedPullbackIdentityIso X' hP').hom.app
          ((dmStackDerivedPullback g hP hP').obj Labs) := by
    have h := congrArg (fun z => z.hom.app Labs)
      (dmEtaleDerivedPullbackLeftUnit hP hP' g)
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
    exact h.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  apply (cancel_mono ((dmDerivedPullbackIdentityIso X' hP').hom.app
    ((dmStackDerivedPullback g hP hP').obj Labs))).mp
  simp only [Category.assoc, ← happ, Iso.inv_hom_id_app]
  exact rfl

set_option backward.isDefEq.respectTransparency false in
private theorem descentSquareMid_base
    {X X' S S' Z : StackInGroupoids.{u}} (hP : IsDeligneMumford X) (hP' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hZ : IsDeligneMumford Z)
    {f : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {k : S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {k' : S'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hsub : ∀ {a b : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (x y : a ≅ b), x = y)
    (ecell : 𝟙 X.toSchPseudofunctor ≫ f ≅ p ≫ k)
    (ecell' : 𝟙 X'.toSchPseudofunctor ≫ f' ≅ p' ≫ k')
    (cμ : g ≫ p ≅ p' ≫ m)
    (e0 : g ≫ f ≅ f' ≫ 𝟙 Z.toSchPseudofunctor)
    (β0 : m ≫ k ≅ k' ≫ 𝟙 Z.toSchPseudofunctor)
    (e1 : g ≫ f ≅ p' ≫ (m ≫ k))
    (Aabs : RelativeDmCotangentPresentation f) (Aabs' : RelativeDmCotangentPresentation f')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    :
    (dmStackDerivedPullback g hP hP').map
        ((dmDerivedPullbackIdentityIso X hP).inv.app (Aabs.cotangentObject hP hZ.isAlgebraicStack)) ≫
      (dmStackDerivedPullback g hP hP').map
        (RelativeDmCotangentDescent hP hP hZ.isAlgebraicStack hS f p (𝟙 _) k ecell Aabs A).val ≫
      (RelativeDmCotangentDescent hP hP' hS hS' p p' g m cμ A A').val =
    (RelativeDmCotangentDescent hP hP' hZ.isAlgebraicStack hZ.isAlgebraicStack f f' g (𝟙 _) e0
        Aabs Aabs').val ≫
      (dmDerivedPullbackIdentityIso X' hP').inv.app
        (Aabs'.cotangentObject hP' hZ.isAlgebraicStack) ≫
      (RelativeDmCotangentDescent hP' hP' hZ.isAlgebraicStack hS' f' p' (𝟙 _) k' ecell' Aabs' A').val := by
  have hZa := hZ.isAlgebraicStack
  have hW1 := (relativeDmCotangent_pasting hP hP hP' hZa hS hS' (𝟙 _) k g m ecell cμ
    Aabs A A').2.1
  have hW2 := (relativeDmCotangent_pasting hP hP' hP' hZa hZa hS' g (𝟙 _) (𝟙 _) k' e0 ecell'
    Aabs Aabs' A').2.1
  have hT1 := fun c₀ : (g ≫ 𝟙 _) ≫ f ≅ p' ≫ (m ≫ k) =>
    cotangentDescentTwoCellTransport (f := f) (f' := p') hP hP' hZa hS'
    (Bicategory.rightUnitor g) (Iso.refl _) c₀ e1 (hsub _ _) Aabs A'
  have hT2 := fun c₀ : (𝟙 _ ≫ g) ≫ f ≅ p' ≫ (k' ≫ 𝟙 _) =>
    cotangentDescentTwoCellTransport (f := f) (f' := p') hP hP' hZa hS'
    (Bicategory.leftUnitor g) β0.symm c₀ e1 (hsub _ _) Aabs A'
  have hR := pullbackRightUnitInv_base hP hP' g (Aabs.cotangentObject hP hZa)
  have hL := pullbackLeftUnitInv_base hP hP' g (Aabs.cotangentObject hP hZa)
  have hn := (dmDerivedPullbackIdentityIso X' hP').inv.naturality
    (RelativeDmCotangentDescent hP hP' hZa hZa f f' g (𝟙 _) e0
        Aabs Aabs').val
  simp only [Functor.id_map] at hn
  rw [← hR, Category.assoc, ← hW1]
  refine (hT1 _).symm.trans ((hT2 _).trans ((congrArg (_ ≫ ·) hW2).trans ?_))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hL).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hn.symm).trans ?_
  exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The square formed by the descended absolute cotangent maps of two presentations and the
relative cotangent map between them commutes, with possibly different target stacks `S` and
`S'` linked by `m : S' ⟶ S`. -/
theorem descentSquare_base
    {X X' S S' Z : StackInGroupoids.{u}} (hP : IsDeligneMumford X) (hP' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hZ : IsDeligneMumford Z)
    {f : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {k : S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {k' : S'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hsub : ∀ {a b : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (x y : a ≅ b), x = y)
    (ecell : 𝟙 X.toSchPseudofunctor ≫ f ≅ p ≫ k)
    (ecell' : 𝟙 X'.toSchPseudofunctor ≫ f' ≅ p' ≫ k')
    (cμ : g ≫ p ≅ p' ≫ m)
    (e0 : g ≫ f ≅ f' ≫ 𝟙 Z.toSchPseudofunctor)
    (β0 : m ≫ k ≅ k' ≫ 𝟙 Z.toSchPseudofunctor)
    (e1 : g ≫ f ≅ p' ≫ (m ≫ k))
    (Aabs : RelativeDmCotangentPresentation f) (Aabs' : RelativeDmCotangentPresentation f')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    :
    let δ : Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism f hZ hP).comp (inducedEtaleRingedToposMorphism g hP hP'))
        ((inducedEtaleRingedToposMorphism (𝟙 Z.toSchPseudofunctor) hZ hZ).comp
          (inducedEtaleRingedToposMorphism f' hZ hP')) :=
      (ringedToposIsoSymm (etaleRingedToposCompositionIso f g hZ hP hP')).trans
        ((etaleRingedToposTwoCellIso hZ hP'
            (Bicategory.whiskerRightIso (Iso.refl g).symm f ≪≫ e0)).trans
          (etaleRingedToposCompositionIso (𝟙 Z.toSchPseudofunctor) f' hZ hZ hP'))
    (dmStackDerivedPullback g hP hP').map
        ((dmCotangentPresentationIso hP hZ f Aabs).hom ≫
          (dmDerivedPullbackIdentityIso X hP).inv.app
            (Aabs.cotangentObject hP hZ.isAlgebraicStack) ≫
          (RelativeDmCotangentDescent hP hP hZ.isAlgebraicStack hS f p (𝟙 _) k ecell Aabs A).val) ≫
      (RelativeDmCotangentDescent hP hP' hS hS' p p' g m cμ A A').val =
    ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism f hZ hP)
        (inducedEtaleRingedToposMorphism f' hZ hP')
        (inducedEtaleRingedToposMorphism (𝟙 Z.toSchPseudofunctor) hZ hZ)
        (inducedEtaleRingedToposMorphism g hP hP') δ ≫
      (dmCotangentPresentationIso hP' hZ f' Aabs').hom ≫
        (dmDerivedPullbackIdentityIso X' hP').inv.app
          (Aabs'.cotangentObject hP' hZ.isAlgebraicStack) ≫
        (RelativeDmCotangentDescent hP' hP' hZ.isAlgebraicStack hS' f' p' (𝟙 _) k' ecell' Aabs' A').val := by
  intro δ
  have hmid := descentSquareMid_base hP hP' hS hS' hZ g m hsub ecell ecell' cμ e0 β0 e1
    Aabs Aabs' A A'
  have hrefl := cotangentDescentTwoCellTransport (f := f) (f' := f') hP hP' hZ.isAlgebraicStack
    hZ.isAlgebraicStack (Iso.refl g) (Iso.refl (𝟙 _)) e0 e0 (hsub _ _) Aabs Aabs'
  have hnat := dmCotangentPresentationIso_naturality hP hZ hP' hZ (g := g) (g' := g)
    (h := 𝟙 _) (Iso.refl _) e0 Aabs Aabs'
  dsimp only at hnat
  rw [← Category.assoc ((dmEtaleDerivedTwoMorphism hP hP' (Iso.refl g)).inv.app _), ← hrefl] at hnat
  rw [← Category.assoc, Iso.comp_inv_eq] at hnat
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hmid,
    ← Category.assoc, hnat, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Existential form of `descentSquare_base`: the ringed-topos comparison exists and makes
the square commute. -/
theorem descentSquare_base_exists
    {X X' S S' Z : StackInGroupoids.{u}} (hP : IsDeligneMumford X) (hP' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hZ : IsDeligneMumford Z)
    {f : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (m : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {k : S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {k' : S'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hsub : ∀ {a b : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (x y : a ≅ b), x = y)
    (ecell : 𝟙 X.toSchPseudofunctor ≫ f ≅ p ≫ k)
    (ecell' : 𝟙 X'.toSchPseudofunctor ≫ f' ≅ p' ≫ k')
    (cμ : g ≫ p ≅ p' ≫ m)
    (e0 : g ≫ f ≅ f' ≫ 𝟙 Z.toSchPseudofunctor)
    (β0 : m ≫ k ≅ k' ≫ 𝟙 Z.toSchPseudofunctor)
    (e1 : g ≫ f ≅ p' ≫ (m ≫ k))
    (Aabs : RelativeDmCotangentPresentation f) (Aabs' : RelativeDmCotangentPresentation f')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    :
    ∃ δ : Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism f hZ hP).comp (inducedEtaleRingedToposMorphism g hP hP'))
        ((inducedEtaleRingedToposMorphism (𝟙 Z.toSchPseudofunctor) hZ hZ).comp
          (inducedEtaleRingedToposMorphism f' hZ hP')),
      (dmStackDerivedPullback g hP hP').map
          ((dmCotangentPresentationIso hP hZ f Aabs).hom ≫
            (dmDerivedPullbackIdentityIso X hP).inv.app
              (Aabs.cotangentObject hP hZ.isAlgebraicStack) ≫
            (RelativeDmCotangentDescent hP hP hZ.isAlgebraicStack hS f p
              (𝟙 _) k ecell Aabs A).val) ≫
        (RelativeDmCotangentDescent hP hP' hS hS' p p' g m cμ A A').val =
      ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism f hZ hP)
          (inducedEtaleRingedToposMorphism f' hZ hP')
          (inducedEtaleRingedToposMorphism (𝟙 Z.toSchPseudofunctor) hZ hZ)
          (inducedEtaleRingedToposMorphism g hP hP') δ ≫
        (dmCotangentPresentationIso hP' hZ f' Aabs').hom ≫
        (dmDerivedPullbackIdentityIso X' hP').inv.app
          (Aabs'.cotangentObject hP' hZ.isAlgebraicStack) ≫
        (RelativeDmCotangentDescent hP' hP' hZ.isAlgebraicStack hS' f' p'
          (𝟙 _) k' ecell' Aabs' A').val :=
  ⟨_, descentSquare_base hP hP' hS hS' hZ g m hsub ecell ecell' cμ e0 β0 e1
    Aabs Aabs' A A'⟩

end HodgeAtoms.Stack

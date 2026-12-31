module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_terminal
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.flat_map_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.terminal_descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.absolute_flat_value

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

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Two-base form of `descentSquare`: the descended absolute and relative cotangent
comparisons commute when the relative square has base change `i : S' ⟶ S`. -/
@[blueprint "HodgeAtoms.Stack.descentSquare_etaleBase"]
theorem descentSquare_etaleBase
    {X X' S S' Z : StackInGroupoids.{u}}
    (hP : IsDeligneMumford X) (hP' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (hZ : IsDeligneMumford Z)
    {f : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {k : S.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {k' : S'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hsub : ∀ {a b : X'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (x y : a ≅ b), x = y)
    (ecell : 𝟙 X.toSchPseudofunctor ≫ f ≅ p ≫ k)
    (ecell' : 𝟙 X'.toSchPseudofunctor ≫ f' ≅ p' ≫ k')
    (cmu : g ≫ p ≅ p' ≫ i)
    (e0 : g ≫ f ≅ f' ≫ 𝟙 Z.toSchPseudofunctor)
    (β0 : i ≫ k ≅ k' ≫ 𝟙 Z.toSchPseudofunctor)
    (e1 : g ≫ f ≅ p' ≫ (i ≫ k))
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
      (RelativeDmCotangentDescent hP hP' hS hS' p p' g i cmu A A').val =
    ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism f hZ hP)
        (inducedEtaleRingedToposMorphism f' hZ hP')
        (inducedEtaleRingedToposMorphism (𝟙 Z.toSchPseudofunctor) hZ hZ)
        (inducedEtaleRingedToposMorphism g hP hP') δ ≫
      (dmCotangentPresentationIso hP' hZ f' Aabs').hom ≫
        (dmDerivedPullbackIdentityIso X' hP').inv.app
          (Aabs'.cotangentObject hP' hZ.isAlgebraicStack) ≫
        (RelativeDmCotangentDescent hP' hP' hZ.isAlgebraicStack hS' f' p' (𝟙 _) k' ecell' Aabs' A').val := by
  intro δ
  have hZa := hZ.isAlgebraicStack
  have hmid :
      (dmStackDerivedPullback g hP hP').map
          ((dmDerivedPullbackIdentityIso X hP).inv.app (Aabs.cotangentObject hP hZa)) ≫
        (dmStackDerivedPullback g hP hP').map
          (RelativeDmCotangentDescent hP hP hZa hS f p (𝟙 _) k ecell Aabs A).val ≫
        (RelativeDmCotangentDescent hP hP' hS hS' p p' g i cmu A A').val =
      (RelativeDmCotangentDescent hP hP' hZa hZa f f' g (𝟙 _) e0
          Aabs Aabs').val ≫
        (dmDerivedPullbackIdentityIso X' hP').inv.app
          (Aabs'.cotangentObject hP' hZa) ≫
        (RelativeDmCotangentDescent hP' hP' hZa hS' f' p' (𝟙 _) k' ecell' Aabs' A').val := by
    have hW1 := (relativeDmCotangent_pasting hP hP hP' hZa hS hS' (𝟙 _) k g i ecell cmu
      Aabs A A').2.1
    have hW2 := (relativeDmCotangent_pasting hP hP' hP' hZa hZa hS' g (𝟙 _) (𝟙 _) k' e0 ecell'
      Aabs Aabs' A').2.1
    have hT1 := fun c₀ : (g ≫ 𝟙 _) ≫ f ≅ p' ≫ (i ≫ k) =>
      cotangentDescentTwoCellTransport (f := f) (f' := p') hP hP' hZa hS'
        (Bicategory.rightUnitor g) (Iso.refl _) c₀ e1 (hsub _ _) Aabs A'
    have hT2 := fun c₀ : (𝟙 _ ≫ g) ≫ f ≅ p' ≫ (k' ≫ 𝟙 _) =>
      cotangentDescentTwoCellTransport (f := f) (f' := p') hP hP' hZa hS'
        (Bicategory.leftUnitor g) β0.symm c₀ e1 (hsub _ _) Aabs A'
    have hR : (dmEtaleDerivedTwoMorphism hP hP' (Bicategory.rightUnitor g)).inv.app
          (Aabs.cotangentObject hP hZa) ≫
        (dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) g hP hP hP').hom.app
          (Aabs.cotangentObject hP hZa) =
        (dmStackDerivedPullback g hP hP').map
          ((dmDerivedPullbackIdentityIso X hP).inv.app
            (Aabs.cotangentObject hP hZa)) := by
      have happ : (dmEtaleDerivedTwoMorphism hP hP' (Bicategory.rightUnitor g)).hom.app
            (Aabs.cotangentObject hP hZa) =
          (dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) g hP hP hP').hom.app
            (Aabs.cotangentObject hP hZa) ≫
          (dmStackDerivedPullback g hP hP').map
            ((dmDerivedPullbackIdentityIso X hP).hom.app
              (Aabs.cotangentObject hP hZa)) := by
        have h := congrArg (fun z => z.hom.app (Aabs.cotangentObject hP hZa))
          (dmEtaleDerivedPullbackRightUnit hP hP' g)
        simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
          Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
        exact h.trans (congrArg (_ ≫ ·) (Category.comp_id _))
      apply (cancel_mono ((dmStackDerivedPullback g hP hP').map
        ((dmDerivedPullbackIdentityIso X hP).hom.app
          (Aabs.cotangentObject hP hZa)))).mp
      simp only [Category.assoc, ← happ, Iso.inv_hom_id_app, ← Functor.map_comp]
      exact (CategoryTheory.Functor.map_id _ _).symm
    have hL : (dmEtaleDerivedTwoMorphism hP hP' (Bicategory.leftUnitor g)).inv.app
          (Aabs.cotangentObject hP hZa) ≫
        (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hP hP' hP').hom.app
          (Aabs.cotangentObject hP hZa) =
        (dmDerivedPullbackIdentityIso X' hP').inv.app
          ((dmStackDerivedPullback g hP hP').obj (Aabs.cotangentObject hP hZa)) := by
      have happ : (dmEtaleDerivedTwoMorphism hP hP' (Bicategory.leftUnitor g)).hom.app
            (Aabs.cotangentObject hP hZa) =
          (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hP hP' hP').hom.app
            (Aabs.cotangentObject hP hZa) ≫
          (dmDerivedPullbackIdentityIso X' hP').hom.app
            ((dmStackDerivedPullback g hP hP').obj (Aabs.cotangentObject hP hZa)) := by
        have h := congrArg (fun z => z.hom.app (Aabs.cotangentObject hP hZa))
          (dmEtaleDerivedPullbackLeftUnit hP hP' g)
        simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
          Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
        exact h.trans (congrArg (_ ≫ ·) (Category.comp_id _))
      apply (cancel_mono ((dmDerivedPullbackIdentityIso X' hP').hom.app
        ((dmStackDerivedPullback g hP hP').obj (Aabs.cotangentObject hP hZa)))).mp
      simp only [Category.assoc, ← happ, Iso.inv_hom_id_app]
      exact rfl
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
  have hrefl := cotangentDescentTwoCellTransport (f := f) (f' := f') hP hP'
    hZa hZa (Iso.refl g) (Iso.refl (𝟙 _)) e0 e0 (hsub _ _) Aabs Aabs'
  have hnat := dmCotangentPresentationIso_naturality hP hZ hP' hZ (g := g) (g' := g)
    (h := 𝟙 _) (Iso.refl _) e0 Aabs Aabs'
  dsimp only at hnat
  rw [← Category.assoc ((dmEtaleDerivedTwoMorphism hP hP' (Iso.refl g)).inv.app _), ← hrefl] at hnat
  rw [← Category.assoc, Iso.comp_inv_eq] at hnat
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hmid,
    ← Category.assoc, hnat, Category.assoc]

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Two-base form of `absoluteCotangentSquare`: the absolute cotangent maps of two
charts and the relative base-change cotangent maps commute. -/
@[blueprint "HodgeAtoms.Stack.absoluteCotangentSquare_etaleBase"]
theorem absoluteCotangentSquare_etaleBase
    {S S' : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {P P' : Scheme.{u}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : P' ⟶ P) [Smooth q]
    (cmu :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p' ≫ i)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (a' : SmoothAtlas S'.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    (k : S.toSchPseudofunctor ⟶ (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
    (k' : S'.toSchPseudofunctor ⟶ (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
    (ecell : (𝟙 (schemeStack P).toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P) ≅ p ≫ k)
    (ecell' : (𝟙 (schemeStack P').toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P') ≅ p' ≫ k') :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S') (f := p') hP' hS' a'
    let μ := (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S' hP hP' hS hS' p p'
      (schemeStackMap q) i cmu A A' locP locP').val
    let Z := Spec (.of (ULift.{u} ℤ))
    let f : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
      schemeStackMap (specULiftZIsTerminal.from P)
    let f' : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
      schemeStackMap (specULiftZIsTerminal.from P')
    let g : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor :=
      schemeStackMap q
    let idZ : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor := 𝟙 _
    let idP : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor := 𝟙 _
    let idP' : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor := 𝟙 _
    let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
    let hZa := hZ.isAlgebraicStack
    let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P)
      (S := schemeStack Z) (f := f) hP hZa hZa.nonempty_smoothAtlas.some
    let Aabs' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
      (S := schemeStack Z) (f := f') hP' hZa hZa.nonempty_smoothAtlas.some
    let presP := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f Aabs locP
    let presP' := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z) hP' hZ f' Aabs' locP'
    let descP := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
      hP hP hZa hS f p idP k ecell Aabs A locP locP).val
    let descP' := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z) (schemeStack P') S'
      hP' hP' hZa hS' f' p' idP' k' ecell' Aabs' A' locP' locP').val
    let Labs := (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) (schemeStack Z) f hP hZa Aabs locP)
    let Labs' := (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack Z) f' hP' hZa Aabs' locP')
    let μet := presP.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P) hP).inv.app Labs ≫ descP
    let μet' := presP'.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P') hP').inv.app Labs' ≫ descP'
    let K0 := @dmEtaleCotangentComplex (schemeStack P) (schemeStack Z) f hP hZ locP
    let L0 := @dmEtaleCotangentComplex (schemeStack P') (schemeStack Z) f' hP' hZ locP'
    ∃ δ : Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism f hZ hP).comp (inducedEtaleRingedToposMorphism g hP hP'))
        ((inducedEtaleRingedToposMorphism idZ hZ hZ).comp
          (inducedEtaleRingedToposMorphism f' hZ hP')),
      (dmStackDerivedPullback g hP hP').map μet ≫ μ =
        (show (dmStackDerivedPullback g hP hP').obj K0 ⟶ L0 from
          ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism f hZ hP)
            (inducedEtaleRingedToposMorphism f' hZ hP') (inducedEtaleRingedToposMorphism idZ hZ hZ)
            (inducedEtaleRingedToposMorphism g hP hP') δ) ≫ μet' := by
  intro hP hP' A A' μ Z f f' g idZ idP idP' hZ hZa Aabs Aabs' presP presP' descP descP' Labs Labs' μet μet' K0 L0
  obtain ⟨e0⟩ := terminalMapsIso (g ≫ f) (f' ≫ idZ)
  obtain ⟨β0⟩ := terminalMapsIso (i ≫ k) (k' ≫ idZ)
  obtain ⟨e1⟩ := terminalMapsIso (g ≫ f) (p' ≫ (i ≫ k))
  exact ⟨_, descentSquare_etaleBase (X := schemeStack P) (X' := schemeStack P') (Z := schemeStack Z)
    hP hP' hS hS' hZ g i (fun x y => terminalIsoSubsingleton x y) ecell ecell'
    cmu e0 β0 e1 Aabs Aabs' A A'⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Two-base form of `cotangentAbsoluteDerivationSquare`: the degree-zero comparison
of the relative cotangent map of a smooth morphism of ambient schemes carries the
absolute derivation of the target to that of the source across an étale base map. -/
@[blueprint "HodgeAtoms.Stack.cotangentAbsoluteDerivationSquare_etaleBase"]
theorem cotangentAbsoluteDerivationSquare_etaleBase
    {S S' : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {P P' : Scheme.{u}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : P' ⟶ P) [Smooth q]
    (cmu :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p' ≫ i)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (a' : SmoothAtlas S'.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    (Ω : P.Modules) (Ω' : P'.Modules)
    (model :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP
      uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((H₀).obj L))
    (model' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S') (f := p') hP' hS' a'
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S' p' hP' hS' A' locP'
      uliftModulePresheaf.{u + 1} P'.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj L'))
    (k : S.toSchPseudofunctor ⟶ (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
    (k' : S'.toSchPseudofunctor ⟶ (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
    (ecell : (𝟙 (schemeStack P).toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P) ≅ p ≫ k)
    (ecell' : (𝟙 (schemeStack P').toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P') ≅ p' ≫ k')
    (tP : letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
      P.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω)
    (tP' : letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω')
    (htP :
let Z := Spec (.of (ULift.{u} ℤ))
     let f_abs := schemeStackMap (specULiftZIsTerminal.from P)
     let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
     let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
     let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P)
       (S := schemeStack Z) (f := f_abs) hP hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
     let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
     let desc := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
       hP hP hZ.isAlgebraicStack hS f_abs p (𝟙 _) k ecell Aabs A locP locP).val
     let presIso := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f_abs Aabs locP
     let μet := presIso.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P) hP).inv.app
       (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) (schemeStack Z) f_abs hP hZ.isAlgebraicStack Aabs locP) ≫ desc
     letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
     let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P Z (Iso.refl _)
       (specULiftZIsTerminal.from P) locP).exists.choose
     let gabs := (schemeEtaleZariskiModulePresheafMap
       ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
     ∀ (U : P.Opens) (x : Γ(P, U)),
       model.hom.app (op U) (ULift.up (tP.app U ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
         gabs.app (op U) (babs.hom.app (op U) (ULift.up ((P.universalDerivation (ULift.{u} ℤ)).d x))))
    (htP' :
let Z := Spec (.of (ULift.{u} ℤ))
     let f_abs := schemeStackMap (specULiftZIsTerminal.from P')
     let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
     let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
     let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
       (S := schemeStack Z) (f := f_abs) hP hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
     let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S') (f := p') hP hS' a'
     let desc := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z) (schemeStack P') S'
       hP hP hZ.isAlgebraicStack hS' f_abs p' (𝟙 _) k' ecell' Aabs A locP' locP').val
     let presIso := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z) hP hZ f_abs Aabs locP'
     let μet := presIso.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P') hP).inv.app
       (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack Z) f_abs hP hZ.isAlgebraicStack Aabs locP') ≫ desc
     letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
     let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P' Z (Iso.refl _)
       (specULiftZIsTerminal.from P') locP').exists.choose
     let gabs := (schemeEtaleZariskiModulePresheafMap
       ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
     ∀ (U : P'.Opens) (x : Γ(P', U)),
       model'.hom.app (op U) (ULift.up (tP'.app U ((P'.universalDerivation (ULift.{u} ℤ)).d x))) =
         gabs.app (op U) (babs.hom.app (op U) (ULift.up ((P'.universalDerivation (ULift.{u} ℤ)).d x))))
    :
    letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S') (f := p') hP' hS' a'
    let μ := (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S' hP hP' hS hS' p p'
      (schemeStackMap q) i cmu A A' locP locP').val
    ∀ (U : P.Opens) (x : Γ(P, U)),
      (((@flatSchemeDegreeZeroComparison P P' q inferInstance locP locP'
          (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP)
          (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S' p' hP' hS' A' locP')
          Ω Ω' model model').choose_spec.choose_spec μ).exists.choose).app
        ((Opens.map q.base).obj U)
          (q.pullbackSections Ω U (tP.app U ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
        tP'.app (q ⁻¹ᵁ U) ((P'.universalDerivation (ULift.{u} ℤ)).d (q.app U x)) := by
  refine fun U x => ?_
  have hValue :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S') (f := p') hP' hS' a'
      let μ := (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S' hP hP' hS hS' p p'
        (schemeStackMap q) i cmu A A' locP locP').val
      let Z := Spec (.of (ULift.{u} ℤ))
      let f : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
        schemeStackMap (specULiftZIsTerminal.from P)
      let f' : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
        schemeStackMap (specULiftZIsTerminal.from P')
      let g : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor :=
        schemeStackMap q
      let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
      let hZa := hZ.isAlgebraicStack
      let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P)
        (S := schemeStack Z) (f := f) hP hZa hZa.nonempty_smoothAtlas.some
      let Aabs' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
        (S := schemeStack Z) (f := f') hP' hZa hZa.nonempty_smoothAtlas.some
      let presP := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f Aabs locP
      let presP' := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z) hP' hZ f' Aabs' locP'
      let descP := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
        hP hP hZa hS f p (𝟙 _) k ecell Aabs A locP locP).val
      let descP' := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z) (schemeStack P') S'
        hP' hP' hZa hS' f' p' (𝟙 _) k' ecell' Aabs' A' locP' locP').val
      let Labs := (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) (schemeStack Z) f hP hZa Aabs locP)
      let Labs' := (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack Z) f' hP' hZa Aabs' locP')
      let μet := presP.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P) hP).inv.app Labs ≫ descP
      let μet' := presP'.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P') hP').inv.app Labs' ≫ descP'
      let K0 := @dmEtaleCotangentComplex (schemeStack P) (schemeStack Z) f hP hZ locP
      let L0 := @dmEtaleCotangentComplex (schemeStack P') (schemeStack Z) f' hP' hZ locP'
      letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
      letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P Z (Iso.refl _)
        (specULiftZIsTerminal.from P) locP).exists.choose
      let babs' := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P' Z (Iso.refl _)
        (specULiftZIsTerminal.from P') locP').exists.choose
      ∃ (c : (dmStackDerivedPullback g hP hP').obj K0 ⟶ L0)
        (φ : (Scheme.Modules.pullback q).obj (P.relativeDifferentials (ULift.{u} ℤ)) ⟶
          P'.relativeDifferentials (ULift.{u} ℤ)),
        IsFlatDegreeZeroMap q inferInstance K0 L0 (P.relativeDifferentials (ULift.{u} ℤ))
          (P'.relativeDifferentials (ULift.{u} ℤ)) babs babs' c φ ∧
        (dmStackDerivedPullback g hP hP').map μet ≫ μ = c ≫ μet' ∧
        ∀ (U : P.Opens) (x : Γ(P, U)),
          φ.app ((Opens.map q.base).obj U) (q.pullbackSections (P.relativeDifferentials (ULift.{u} ℤ)) U
            ((P.universalDerivation (ULift.{u} ℤ)).d x)) =
          (P'.universalDerivation (ULift.{u} ℤ)).d (q.app U x) := by
    obtain ⟨δ, hsq⟩ := absoluteCotangentSquare_etaleBase hS hS' p p' i q cmu a a' k k' ecell ecell'
    obtain ⟨φ, hφ, hv⟩ := IsFlatDegreeZeroMap.exists_value q inferInstance _ _ _ _ _ _ _
      (absoluteFlatValue (ULift.{u} ℤ) (ULift.{u} ℤ)
        (specULiftZIsTerminal.from P) (specULiftZIsTerminal.from P') q (locP := locP) (locQ := locP')
        (inducedEtaleRingedToposMorphism (𝟙 (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
          (schemeStack_isDeligneMumford _) (schemeStack_isDeligneMumford _)) δ)
    exact ⟨_, φ, hφ, hsq, hv⟩
  obtain ⟨c, φ, hφ, hsq, hc⟩ := hValue
  exact IsFlatDegreeZeroMap.natural q inferInstance _ _ _ _ _ _ _ _ model _ model' _ _ _ _ φ ⟨rfl⟩ hφ _ _ hsq U
    _ _ _ _ (htP U x) (hc U x) (htP' (q ⁻¹ᵁ U) (q.app U x))


@[blueprint "HodgeAtoms.Stack.cotangentAbsoluteDerivationSquare_etaleBase_apply"]
theorem cotangentAbsoluteDerivationSquare_etaleBase_apply
    {S S' : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {P P' : Scheme.{u}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : P' ⟶ P) [Smooth q]
    (cmu :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p' ≫ i)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (a' : SmoothAtlas S'.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    (Ω : P.Modules) (Ω' : P'.Modules)
    (model :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP
      uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((H₀).obj L))
    (model' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S') (f := p') hP' hS' a'
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S' p' hP' hS' A' locP'
      uliftModulePresheaf.{u + 1} P'.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj L'))
    (k : S.toSchPseudofunctor ⟶ (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
    (k' : S'.toSchPseudofunctor ⟶ (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
    (ecell : (𝟙 (schemeStack P).toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P) ≅ p ≫ k)
    (ecell' : (𝟙 (schemeStack P').toSchPseudofunctor) ≫
      schemeStackMap (specULiftZIsTerminal.from P') ≅ p' ≫ k')
    (tP : letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
      P.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω)
    (tP' : letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω')
    (htP :
let Z := Spec (.of (ULift.{u} ℤ))
     let f_abs := schemeStackMap (specULiftZIsTerminal.from P)
     let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
     let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
     let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P)
       (S := schemeStack Z) (f := f_abs) hP hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
     let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
     let desc := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
       hP hP hZ.isAlgebraicStack hS f_abs p (𝟙 _) k ecell Aabs A locP locP).val
     let presIso := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f_abs Aabs locP
     let μet := presIso.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P) hP).inv.app
       (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) (schemeStack Z) f_abs hP hZ.isAlgebraicStack Aabs locP) ≫ desc
     letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
     let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P Z (Iso.refl _)
       (specULiftZIsTerminal.from P) locP).exists.choose
     let gabs := (schemeEtaleZariskiModulePresheafMap
       ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
     ∀ (U : P.Opens) (x : Γ(P, U)),
       model.hom.app (op U) (ULift.up (tP.app U ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
         gabs.app (op U) (babs.hom.app (op U) (ULift.up ((P.universalDerivation (ULift.{u} ℤ)).d x))))
    (htP' :
let Z := Spec (.of (ULift.{u} ℤ))
     let f_abs := schemeStackMap (specULiftZIsTerminal.from P')
     let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
     let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
     let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
       (S := schemeStack Z) (f := f_abs) hP hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
     let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S') (f := p') hP hS' a'
     let desc := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z) (schemeStack P') S'
       hP hP hZ.isAlgebraicStack hS' f_abs p' (𝟙 _) k' ecell' Aabs A locP' locP').val
     let presIso := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z) hP hZ f_abs Aabs locP'
     let μet := presIso.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P') hP).inv.app
       (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack Z) f_abs hP hZ.isAlgebraicStack Aabs locP') ≫ desc
     letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
     let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P' Z (Iso.refl _)
       (specULiftZIsTerminal.from P') locP').exists.choose
     let gabs := (schemeEtaleZariskiModulePresheafMap
       ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
     ∀ (U : P'.Opens) (x : Γ(P', U)),
       model'.hom.app (op U) (ULift.up (tP'.app U ((P'.universalDerivation (ULift.{u} ℤ)).d x))) =
         gabs.app (op U) (babs.hom.app (op U) (ULift.up ((P'.universalDerivation (ULift.{u} ℤ)).d x))))
    :
    letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S') (f := p') hP' hS' a'
    let μ := (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S' hP hP' hS hS' p p'
      (schemeStackMap q) i cmu A A' locP locP').val
    ∀ (m : (Scheme.Modules.pullback q).obj Ω ⟶ Ω'),
      IsFlatDegreeZeroMap q inferInstance
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP)
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S' p' hP' hS' A' locP')
        Ω Ω' model model' μ m →
      ∀ (U : P.Opens) (x : Γ(P, U)),
        m.app ((Opens.map q.base).obj U)
          (q.pullbackSections Ω U (tP.app U ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
        tP'.app (q ⁻¹ᵁ U) ((P'.universalDerivation (ULift.{u} ℤ)).d (q.app U x)) := by
  refine fun m hm U x => ?_
  have hValue :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S') (f := p') hP' hS' a'
      let μ := (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S' hP hP' hS hS' p p'
        (schemeStackMap q) i cmu A A' locP locP').val
      let Z := Spec (.of (ULift.{u} ℤ))
      let f : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
        schemeStackMap (specULiftZIsTerminal.from P)
      let f' : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor :=
        schemeStackMap (specULiftZIsTerminal.from P')
      let g : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor :=
        schemeStackMap q
      let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
      let hZa := hZ.isAlgebraicStack
      let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P)
        (S := schemeStack Z) (f := f) hP hZa hZa.nonempty_smoothAtlas.some
      let Aabs' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P')
        (S := schemeStack Z) (f := f') hP' hZa hZa.nonempty_smoothAtlas.some
      let presP := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f Aabs locP
      let presP' := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z) hP' hZ f' Aabs' locP'
      let descP := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
        hP hP hZa hS f p (𝟙 _) k ecell Aabs A locP locP).val
      let descP' := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z) (schemeStack P') S'
        hP' hP' hZa hS' f' p' (𝟙 _) k' ecell' Aabs' A' locP' locP').val
      let Labs := (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) (schemeStack Z) f hP hZa Aabs locP)
      let Labs' := (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack Z) f' hP' hZa Aabs' locP')
      let μet := presP.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P) hP).inv.app Labs ≫ descP
      let μet' := presP'.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P') hP').inv.app Labs' ≫ descP'
      let K0 := @dmEtaleCotangentComplex (schemeStack P) (schemeStack Z) f hP hZ locP
      let L0 := @dmEtaleCotangentComplex (schemeStack P') (schemeStack Z) f' hP' hZ locP'
      letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
      letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P Z (Iso.refl _)
        (specULiftZIsTerminal.from P) locP).exists.choose
      let babs' := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P' Z (Iso.refl _)
        (specULiftZIsTerminal.from P') locP').exists.choose
      ∃ (c : (dmStackDerivedPullback g hP hP').obj K0 ⟶ L0)
        (φ : (Scheme.Modules.pullback q).obj (P.relativeDifferentials (ULift.{u} ℤ)) ⟶
          P'.relativeDifferentials (ULift.{u} ℤ)),
        IsFlatDegreeZeroMap q inferInstance K0 L0 (P.relativeDifferentials (ULift.{u} ℤ))
          (P'.relativeDifferentials (ULift.{u} ℤ)) babs babs' c φ ∧
        (dmStackDerivedPullback g hP hP').map μet ≫ μ = c ≫ μet' ∧
        ∀ (U : P.Opens) (x : Γ(P, U)),
          φ.app ((Opens.map q.base).obj U) (q.pullbackSections (P.relativeDifferentials (ULift.{u} ℤ)) U
            ((P.universalDerivation (ULift.{u} ℤ)).d x)) =
          (P'.universalDerivation (ULift.{u} ℤ)).d (q.app U x) := by
    obtain ⟨δ, hsq⟩ := absoluteCotangentSquare_etaleBase hS hS' p p' i q cmu a a' k k' ecell ecell'
    obtain ⟨φ, hφ, hv⟩ := IsFlatDegreeZeroMap.exists_value q inferInstance _ _ _ _ _ _ _
      (absoluteFlatValue (ULift.{u} ℤ) (ULift.{u} ℤ)
        (specULiftZIsTerminal.from P) (specULiftZIsTerminal.from P') q (locP := locP) (locQ := locP')
        (inducedEtaleRingedToposMorphism (𝟙 (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor)
          (schemeStack_isDeligneMumford _) (schemeStack_isDeligneMumford _)) δ)
    exact ⟨_, φ, hφ, hsq, hv⟩
  obtain ⟨c, φ, hφ, hsq, hc⟩ := hValue
  exact IsFlatDegreeZeroMap.natural q inferInstance _ _ _ _ _ _ _ _ model _ model' _ _ _ m φ hm hφ _ _ hsq U
    _ _ _ _ (htP U x) (hc U x) (htP' (q ⁻¹ᵁ U) (q.app U x))

end HodgeAtoms.Stack

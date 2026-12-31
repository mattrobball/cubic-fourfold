module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.site_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stable_map_universal_square_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.universal_stable_map_index_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_inverse_image_restriction
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_ringed_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_total_left_pullback_on_cochains
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomSiteEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedDuality.ChartTransport
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

/-- Component at `a` of the round-trip `unliftStrongTrans (liftStrongTrans k) ≅ k`. -/
private def unliftLiftStrongTransAppIso {F G : SchPseudofunctor.{0}} (k : F ⟶ G)
    (a : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    (unliftStrongTrans.{1} (liftStrongTrans.{1} k)).app a ≅ k.app a := by
  apply Cat.Hom.isoMk
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro x y u
  -- Keep the `(unliftStrongTrans …).app` form (avoid early unfold to AppFunctor).
  change ((unliftStrongTrans.{1} (liftStrongTrans.{1} k)).app a).toFunctor.map u ≫ 𝟙 _ =
    𝟙 _ ≫ (k.app a).toFunctor.map u
  simp only [Category.comp_id, Category.id_comp]
  refine (unliftStrongTrans_app_map (liftStrongTrans.{1} k) a u).trans ?_
  simp [liftStrongTrans_app, catULift_map_toFunctor, Functor.comp_map,
    ULiftHom.up, ULiftHom.down, ULift.down_up]

/-- Round-trip isomorphism: unlifting a lifted strong transformation recovers it. -/
private def unliftLiftStrongTransIso {F G : SchPseudofunctor.{0}} (k : F ⟶ G) :
    unliftStrongTrans.{1} (liftStrongTrans.{1} k) ≅ k :=
  Pseudofunctor.StrongTrans.isoMk
    (unliftLiftStrongTransAppIso k)
    (fun {a b} u => by
      apply Cat.Hom₂.ext
      ext x
      have hnat : (((liftStrongTrans.{1} k).naturality u).hom.toNatTrans.app x).down =
          (k.naturality u).hom.toNatTrans.app x := by
        rw [liftStrongTrans_naturality]
        dsimp only [Iso.trans_hom, Iso.symm_hom]
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        change ((catULift.{1}.mapComp (F.map u) (k.app b)).inv.toNatTrans.app x).down ≫
            (((catULift.{1}.mapFunctor _ _).map (k.naturality u).hom).toNatTrans.app x).down ≫
            ((catULift.{1}.mapComp (k.app a) (G.map u)).hom.toNatTrans.app x).down = _
        have h1 : ((catULift.{1}.mapComp (F.map u) (k.app b)).inv.toNatTrans.app x).down = 𝟙 _ :=
          rfl
        have h2 : ((catULift.{1}.mapComp (k.app a) (G.map u)).hom.toNatTrans.app x).down = 𝟙 _ :=
          rfl
        have h3 :
            (((catULift.{1}.mapFunctor _ _).map (k.naturality u).hom).toNatTrans.app x).down =
              (k.naturality u).hom.toNatTrans.app x := rfl
        rw [h1, h2, h3]
        erw [Category.id_comp, Category.comp_id]
      have happ (c : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : F.obj c) :
          (unliftLiftStrongTransAppIso k c).hom.toNatTrans.app y = 𝟙 _ := rfl
      change
          ((unliftLiftStrongTransAppIso k b).hom.toNatTrans.app ((F.map u).toFunctor.obj x) ≫
            (k.naturality u).hom.toNatTrans.app x) =
          (((unliftStrongTrans.{1} (liftStrongTrans.{1} k)).naturality u).hom.toNatTrans.app x ≫
            (G.map u).toFunctor.map
              ((unliftLiftStrongTransAppIso k a).hom.toNatTrans.app x))
      simp only [happ, CategoryTheory.Functor.map_id, Category.id_comp]
      erw [Category.comp_id]
      exact ((unliftStrongTrans_naturality_hom_app (liftStrongTrans.{1} k) u x).trans hnat).symm)

/-- Lower a 2-isomorphism between `liftStrongTrans`-lifted strong transformations via
`unliftStrongTransIso` and the lift/unlift round-trip. -/
private def lowerStrongTransIso {F G : SchPseudofunctor.{0}} {f g : F ⟶ G}
    (η : liftStrongTrans.{1} f ≅ liftStrongTrans.{1} g) : f ≅ g :=
  (unliftLiftStrongTransIso f).symm ≪≫
    unliftStrongTransIso η ≪≫
    unliftLiftStrongTransIso g

/-- Lower a 2-isomorphism `Ψ ≫ liftStrongTrans g ≅ liftStrongTrans h` to
`unliftStrongTrans Ψ ≫ g ≅ h`. -/
private def lowerStrongTransCompIso {F G H : SchPseudofunctor.{0}}
    (Ψ : F.comp catULift.{1} ⟶ G.comp catULift.{1})
    (g : G ⟶ H) (h : F ⟶ H)
    (η : Ψ ≫ liftStrongTrans.{1} g ≅ liftStrongTrans.{1} h) :
    unliftStrongTrans.{1} Ψ ≫ g ≅ h := by
  have hnat_lift : ∀ {A B : SchPseudofunctor.{0}} {a b} (u : a ⟶ b) (k : A ⟶ B)
      (x : (A.comp catULift.{1}).obj a),
      (((liftStrongTrans.{1} k).naturality u).hom.toNatTrans.app x).down =
        (k.naturality u).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} x) := by
    intro A B a b u k x
    dsimp only [liftStrongTrans, Iso.trans_hom, Iso.symm_hom]
    rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    change ((catULift.{1}.mapComp (A.map u) (k.app b)).inv.toNatTrans.app x).down ≫
        (((catULift.{1}.mapFunctor _ _).map (k.naturality u).hom).toNatTrans.app x).down ≫
        ((catULift.{1}.mapComp (k.app a) (B.map u)).hom.toNatTrans.app x).down = _
    have h1 : ((catULift.{1}.mapComp (A.map u) (k.app b)).inv.toNatTrans.app x).down = 𝟙 _ := rfl
    have h2 : ((catULift.{1}.mapComp (k.app a) (B.map u)).hom.toNatTrans.app x).down = 𝟙 _ := rfl
    have h3 : (((catULift.{1}.mapFunctor _ _).map (k.naturality u).hom).toNatTrans.app x).down =
        (k.naturality u).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} x) := rfl
    rw [h1, h2, h3]
    erw [Category.id_comp, Category.comp_id]
  let hlApp (a : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      (liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ)).app a ≅ Ψ.app a :=
    Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl ((Ψ.app a).toFunctor.obj x))
      (fun {x y} u => by
        change ULift.up (((Ψ.app a).toFunctor.map u).down) ≫ 𝟙 _ = 𝟙 _ ≫ (Ψ.app a).toFunctor.map u
        simp only [Category.comp_id, Category.id_comp]
        rfl))
  have hl : liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ) ≅ Ψ :=
    Pseudofunctor.StrongTrans.isoMk hlApp
      (fun {a b} u => by
        apply Cat.Hom₂.ext; ext x
        apply ULift.ext
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
        have hL : (((hlApp b).hom.toNatTrans.app
            (((F.comp catULift.{1}).map u).toFunctor.obj x)) ≫ (Ψ.naturality u).hom.toNatTrans.app x).down =
            ((Ψ.naturality u).hom.toNatTrans.app x).down := by
          exact Category.id_comp _
        have hR : (((liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ)).naturality u).hom.toNatTrans.app x ≫
            ((G.comp catULift.{1}).map u).toFunctor.map
              ((hlApp a).hom.toNatTrans.app x)).down =
            ((Ψ.naturality u).hom.toNatTrans.app x).down := by
          change (((liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ)).naturality u).hom.toNatTrans.app x).down ≫
              (G.map u).toFunctor.map (𝟙 _) = _
          rw [hnat_lift, CategoryTheory.Functor.map_id]
          exact Category.comp_id _
        exact hL.trans hR.symm)
  let compApp (a : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      (liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ ≫ g)).app a ≅
        (liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ) ≫ liftStrongTrans.{1} g).app a :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => Iso.refl (((liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ ≫ g)).app a).toFunctor.obj x))
      (fun {x y} u => by
        apply ULift.ext
        change (g.app a).toFunctor.map (((unliftStrongTrans.{1} Ψ).app a).toFunctor.map u.down) ≫ 𝟙 _ =
          𝟙 _ ≫ (g.app a).toFunctor.map (((unliftStrongTrans.{1} Ψ).app a).toFunctor.map u.down)
        simp only [Category.comp_id, Category.id_comp]))
  have hcomp : liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ ≫ g) ≅
      liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ) ≫ liftStrongTrans.{1} g :=
    Pseudofunctor.StrongTrans.isoMk compApp
      (fun {a b} u => by
        apply Cat.Hom₂.ext; ext x
        apply ULift.ext
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
        have hcomp_nat : ∀ {A B C : SchPseudofunctor.{0}} (α : A ⟶ B) (β : B ⟶ C) (w : A.obj a),
            ((α ≫ β).naturality u).hom.toNatTrans.app w =
              (β.app b).toFunctor.map ((α.naturality u).hom.toNatTrans.app w) ≫
                (β.naturality u).hom.toNatTrans.app ((α.app a).toFunctor.obj w) := by
          intro A B C α β w
          change ((α.vcomp β).naturality u).hom.toNatTrans.app w = _
          simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
            Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
            Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
          simp
        have hcomp_nat' : ∀ {A B C : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
            (α : A ⟶ B) (β : B ⟶ C) (w : A.obj a),
            ((α ≫ β).naturality u).hom.toNatTrans.app w =
              (β.app b).toFunctor.map ((α.naturality u).hom.toNatTrans.app w) ≫
                (β.naturality u).hom.toNatTrans.app ((α.app a).toFunctor.obj w) := by
          intro A B C α β w
          change ((α.vcomp β).naturality u).hom.toNatTrans.app w = _
          simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
            Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
            Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
          simp
        have hL : (((compApp b).hom.toNatTrans.app
            (((F.comp catULift.{1}).map u).toFunctor.obj x)) ≫
            ((liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ) ≫ liftStrongTrans.{1} g).naturality u).hom.toNatTrans.app x).down =
            (g.app b).toFunctor.map (((unliftStrongTrans.{1} Ψ).naturality u).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} x)) ≫
              (g.naturality u).hom.toNatTrans.app (((unliftStrongTrans.{1} Ψ).app a).toFunctor.obj (ULiftHom.objDown.{1, 1} x)) := by
          rw [hcomp_nat']
          change 𝟙 _ ≫ (g.app b).toFunctor.map
              ((((liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ)).naturality u).hom.toNatTrans.app x).down) ≫
              (((liftStrongTrans.{1} g).naturality u).hom.toNatTrans.app _).down = _
          rw [hnat_lift, hnat_lift, Category.id_comp]
          rfl
        have hR : (((liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ ≫ g)).naturality u).hom.toNatTrans.app x ≫
            ((H.comp catULift.{1}).map u).toFunctor.map
              ((compApp a).hom.toNatTrans.app x)).down =
            (g.app b).toFunctor.map (((unliftStrongTrans.{1} Ψ).naturality u).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} x)) ≫
              (g.naturality u).hom.toNatTrans.app (((unliftStrongTrans.{1} Ψ).app a).toFunctor.obj (ULiftHom.objDown.{1, 1} x)) := by
          change (((liftStrongTrans.{1} (unliftStrongTrans.{1} Ψ ≫ g)).naturality u).hom.toNatTrans.app x).down ≫
              (H.map u).toFunctor.map (𝟙 _) = _
          rw [hnat_lift, hcomp_nat, CategoryTheory.Functor.map_id]
          exact Category.comp_id _
        exact hL.trans hR.symm)
  exact lowerStrongTransIso (hcomp ≪≫ Bicategory.whiskerRightIso hl (liftStrongTrans.{1} g) ≪≫ η)

/-- Two absolute universal target lifts for `(Y, n, β)` yield a fibrewise equivalence
between their universal-curve total stacks intertwining the projections to the moduli stack. -/
private theorem universalLiftFiberwiseEquiv
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B₀ C₀ : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B₀)
    (q₀ : StackInGroupoids.Hom C₀ B₀)
    (h₀ : StackInGroupoids.Hom C₀ (schemeStack (Spec (.of ℂ))))
    (F₀ : StackInGroupoids.Hom (twoFibreProductStack p₀ q₀) (schemeStack Y.scheme))
    (hF₀ : IsUniversalStableMapTargetAbsoluteLift Y n β p₀ q₀ h₀ F₀) :
    ∃ (Φ : StackInGroupoids.Hom (twoFibreProductStack p q) (twoFibreProductStack p₀ q₀)),
      Φ.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack p q).toSchPseudofunctor)
        (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
        (Φ ≫ TauCeti.Stack.twoFiberProduct.fst p₀ q₀)
        (TauCeti.Stack.twoFiberProduct.fst p q)) := by
  let U := twoFibreProductStack p q
  let U₀ := twoFibreProductStack p₀ q₀
  let π := TauCeti.Stack.twoFiberProduct.fst p q
  let π₀ := TauCeti.Stack.twoFiberProduct.fst p₀ q₀
  obtain ⟨eAbs, eAbs₀, heAbs, heAbs₀, ⟨hAbsIso⟩⟩ :=
    isUniversalStableMapTargetAbsoluteLift_projection Y n β p q h F hF p₀ q₀ h₀ F₀ hF₀
  have : ∀ a, (eAbs.app a).toFunctor.IsEquivalence := fun a => heAbs a.as.unop
  let E₁ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence eAbs
  let Ψ : U.toSchPseudofunctor.comp catULift.{1} ⟶ U₀.toSchPseudofunctor.comp catULift.{1} :=
    E₁.inv ≫ eAbs₀
  have hΨπ : Ψ ≫ liftStrongTrans.{1} π₀ ≅ liftStrongTrans.{1} π :=
    Bicategory.associator E₁.inv eAbs₀ (liftStrongTrans.{1} π₀) ≪≫
      Bicategory.whiskerLeftIso E₁.inv hAbsIso.symm ≪≫
      (Bicategory.associator E₁.inv eAbs (liftStrongTrans.{1} π)).symm ≪≫
      Bicategory.whiskerRightIso E₁.counit (liftStrongTrans.{1} π) ≪≫
      Bicategory.leftUnitor (liftStrongTrans.{1} π)
  let Φ : StackInGroupoids.Hom U U₀ := unliftStrongTrans.{1} Ψ
  have hΦ : Φ.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have : (eAbs₀.app ⟨op T⟩).toFunctor.IsEquivalence := heAbs₀ T
    have : (E₁.inv.app ⟨op T⟩).toFunctor.IsEquivalence := by
      rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
      change (eAbs.app ⟨op T⟩).toFunctor.inv.IsEquivalence
      infer_instance
    have : (Ψ.app ⟨op T⟩).toFunctor.IsEquivalence := by
      change ((E₁.inv.app ⟨op T⟩).toFunctor ⋙ (eAbs₀.app ⟨op T⟩).toFunctor).IsEquivalence
      infer_instance
    have : (ULiftHom.up.{0, 1, 1} (C := U.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence :=
      (ULiftHom.equiv.{0, 1, 1} (C := U.toSchPseudofunctor.obj ⟨op T⟩)).isEquivalence_functor
    have : (ULiftHom.down.{0, 1, 1} (C := U₀.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence :=
      (ULiftHom.equiv.{0, 1, 1} (C := U₀.toSchPseudofunctor.obj ⟨op T⟩)).isEquivalence_inverse
    set_option backward.isDefEq.respectTransparency false in
      change (ULiftHom.up.{0, 1, 1} (C := U.toSchPseudofunctor.obj ⟨op T⟩) ⋙
        (Ψ.app ⟨op T⟩).toFunctor ⋙
        ULiftHom.down.{0, 1, 1} (C := U₀.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence
    infer_instance
  exact ⟨Φ, hΦ, ⟨lowerStrongTransCompIso Ψ π₀ π hΨπ⟩⟩

/-- Two absolute universal target lifts for `(Y, n, β)` yield a fibrewise equivalence
between their universal-curve total stacks intertwining the projections to the moduli stack
and the target maps. -/
theorem universalLiftFiberwiseEquivBoth
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C B₀ C₀ : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B₀)
    (q₀ : StackInGroupoids.Hom C₀ B₀)
    (h₀ : StackInGroupoids.Hom C₀ (schemeStack (Spec (.of ℂ))))
    (F₀ : StackInGroupoids.Hom (twoFibreProductStack p₀ q₀) (schemeStack Y.scheme))
    (hF₀ : IsUniversalStableMapTargetAbsoluteLift Y n β p₀ q₀ h₀ F₀) :
    ∃ (Φ : StackInGroupoids.Hom (twoFibreProductStack p q) (twoFibreProductStack p₀ q₀)),
      Φ.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack p q).toSchPseudofunctor)
        (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
        (Φ ≫ TauCeti.Stack.twoFiberProduct.fst p₀ q₀)
        (TauCeti.Stack.twoFiberProduct.fst p q)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack p q).toSchPseudofunctor)
        (G := (schemeStack Y.scheme).toSchPseudofunctor))
        (Φ ≫ F₀)
        F) := by
  let U := twoFibreProductStack p q
  let U₀ := twoFibreProductStack p₀ q₀
  let π := TauCeti.Stack.twoFiberProduct.fst p q
  let π₀ := TauCeti.Stack.twoFiberProduct.fst p₀ q₀
  obtain ⟨eAbs, eAbs₀, heAbs, heAbs₀, ⟨hAbsIso⟩, ⟨hTarget⟩⟩ :=
    isUniversalStableMapTargetAbsoluteLift_both Y n β p q h F hF p₀ q₀ h₀ F₀ hF₀
  have : ∀ a, (eAbs.app a).toFunctor.IsEquivalence := fun a => heAbs a.as.unop
  let E₁ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence eAbs
  let Ψ : U.toSchPseudofunctor.comp catULift.{1} ⟶ U₀.toSchPseudofunctor.comp catULift.{1} :=
    E₁.inv ≫ eAbs₀
  have hΨπ : Ψ ≫ liftStrongTrans.{1} π₀ ≅ liftStrongTrans.{1} π :=
    Bicategory.associator E₁.inv eAbs₀ (liftStrongTrans.{1} π₀) ≪≫
      Bicategory.whiskerLeftIso E₁.inv hAbsIso.symm ≪≫
      (Bicategory.associator E₁.inv eAbs (liftStrongTrans.{1} π)).symm ≪≫
      Bicategory.whiskerRightIso E₁.counit (liftStrongTrans.{1} π) ≪≫
      Bicategory.leftUnitor (liftStrongTrans.{1} π)
  have hΨf : Ψ ≫ liftStrongTrans.{1} F₀ ≅ liftStrongTrans.{1} F :=
    Bicategory.associator E₁.inv eAbs₀ (liftStrongTrans.{1} F₀) ≪≫
      Bicategory.whiskerLeftIso E₁.inv hTarget.symm ≪≫
      (Bicategory.associator E₁.inv eAbs (liftStrongTrans.{1} F)).symm ≪≫
      Bicategory.whiskerRightIso E₁.counit (liftStrongTrans.{1} F) ≪≫
      Bicategory.leftUnitor (liftStrongTrans.{1} F)
  let Φ : StackInGroupoids.Hom U U₀ := unliftStrongTrans.{1} Ψ
  have hΦ : Φ.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have : (eAbs₀.app ⟨op T⟩).toFunctor.IsEquivalence := heAbs₀ T
    have : (E₁.inv.app ⟨op T⟩).toFunctor.IsEquivalence := by
      rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
      change (eAbs.app ⟨op T⟩).toFunctor.inv.IsEquivalence
      infer_instance
    have : (Ψ.app ⟨op T⟩).toFunctor.IsEquivalence := by
      change ((E₁.inv.app ⟨op T⟩).toFunctor ⋙ (eAbs₀.app ⟨op T⟩).toFunctor).IsEquivalence
      infer_instance
    have : (ULiftHom.up.{0, 1, 1} (C := U.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence :=
      (ULiftHom.equiv.{0, 1, 1} (C := U.toSchPseudofunctor.obj ⟨op T⟩)).isEquivalence_functor
    have : (ULiftHom.down.{0, 1, 1} (C := U₀.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence :=
      (ULiftHom.equiv.{0, 1, 1} (C := U₀.toSchPseudofunctor.obj ⟨op T⟩)).isEquivalence_inverse
    set_option backward.isDefEq.respectTransparency false in
      change (ULiftHom.up.{0, 1, 1} (C := U.toSchPseudofunctor.obj ⟨op T⟩) ⋙
        (Ψ.app ⟨op T⟩).toFunctor ⋙
        ULiftHom.down.{0, 1, 1} (C := U₀.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence
    infer_instance
  exact ⟨Φ, hΦ, ⟨lowerStrongTransCompIso Ψ π₀ π hΨπ⟩,
    ⟨lowerStrongTransCompIso Ψ F₀ F hΨf⟩⟩

/-- Every covering sieve in `etaleTopology X` over a chart `Q` lifts every point of `Q.V`. -/
private theorem etaleTopology_exists_point_lift (X : SchPseudofunctor.{0})
    {Q : AlgebraicSpaceEtaleObject X} {S : Sieve Q}
    (hS : S ∈ etaleTopology X Q) (x : Points Q.V.obj) :
    ∃ (W : AlgebraicSpaceEtaleObject X) (g : W ⟶ Q),
      S g ∧ ∃ y : Points W.V.obj, Points.map g.φ.hom y = x := by
  have := etalePrecoverage_stableComposition X
  have := etalePrecoverage_stableBaseChange X
  have := etalePrecoverage_hasPullbacks X
  have := etalePrecoverage_hasIsos X
  obtain ⟨R, hR, hRS⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition (J := etalePrecoverage X)).mp hS
  obtain ⟨W, g, hRg, y, hy⟩ := hR.2 x
  exact ⟨W, g, hRS W g hRg, y, hy⟩

/-- `normalChartSliceModules hX Z` preserves finite local freeness and is an equivalence of
categories. -/
theorem normalChartSliceModules_flf_and_equiv
    (X : StackInGroupoids.{0}) (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (∀ M : SheafOfModules.{1}
        (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)),
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)) M →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor))
        ((normalChartSliceModules hX Z).obj M)) ∧
    (normalChartSliceModules hX Z).IsEquivalence := by
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let U_Z := (ofAlgSpace Z.V).toSchPseudofunctor
  let R_Z := structureSheafCommRing U_Z
  let J_X := etaleTopology X.toSchPseudofunctor
  let J_Z := etaleTopology U_Z
  let hInv := sliceSiteInverse hX Z
  let eSlice : AlgebraicSpaceEtaleObject U_Z ≌ Over Z :=
    CategoryTheory.Equivalence.mk (sliceChartFunctor hX Z) (sliceForgetFunctor hX Z)
      hInv.choose.symm hInv.choose_spec.choose
  have : (sliceChartFunctor hX Z).IsDenseSubsite J_Z (J_X.over Z) :=
    sliceChartDense hX Z
  have : eSlice.functor.IsContinuous J_Z (J_X.over Z) :=
    inferInstanceAs ((sliceChartFunctor hX Z).IsContinuous J_Z (J_X.over Z))
  have : eSlice.functor.IsCocontinuous J_Z (J_X.over Z) :=
    inferInstanceAs ((sliceChartFunctor hX Z).IsCocontinuous J_Z (J_X.over Z))
  have : eSlice.inverse.IsContinuous (J_X.over Z) J_Z :=
    eSlice.toAdjunction.isContinuous_of_isCocontinuous J_Z (J_X.over Z)
  let φ₃ : ringCatSheaf R_Z ⟶
      (eSlice.functor.sheafPushforwardContinuous RingCat.{1} J_Z (J_X.over Z)).obj
        (ringCatSheaf (R_X.over Z)) :=
    (sheafCompose J_Z (forget₂ CommRingCat RingCat.{1})).map
      (normalChartSliceStructureIso hX Z).inv
  have : IsIso φ₃ :=
    Functor.map_isIso (sheafCompose J_Z (forget₂ CommRingCat RingCat.{1}))
      (normalChartSliceStructureIso hX Z).inv
  constructor
  · intro M hM
    exact isFiniteLocallyFree_pushforward_of_siteEquiv eSlice φ₃ M hM
  · exact normalChartSliceModules_isEquivalence X hX Z

/-- Given an étale covering family of affine étale objects of a Deligne–Mumford stack `X`,
build a small jointly surjective family of étale scheme charts isomorphic to members of the
covering family. -/
private theorem etaleSchemeCover_of_etaleTopologyCover
    (X : StackInGroupoids.{0}) (hX : IsDeligneMumford X)
    {I : Type 2} (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hCov : (etaleTopology X.toSchPseudofunctor).CoversTop U)
    (hAff : ∀ i, IsAffineEtaleObject (U i)) :
    ∃ (ι : Type 0) (V : ι → Scheme.{0})
      (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
      (iw : ι → I)
      (hvEt : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i)),
      (∀ i, Nonempty ((⟨AlgSpace.ofScheme.obj (V i), v i, hvEt i⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ≅ U (iw i))) ∧
      (∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
        ∃ (i : ι) (R : SpaceRep (v i) t) (y : Points R.space),
          Points.map R.toBase y = schemePoint T x) := by
  classical
  obtain ⟨W, a, haEt, haSurj⟩ := hX.exists_etale_atlas
  let W_obj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj W, a, haEt⟩
  have hPointCover : ∀ w : W,
      ∃ (Zw : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (fw : Zw ⟶ W_obj)
        (iw : I) (kw : Zw ⟶ U iw) (zw : Points Zw.V.obj),
        Points.map fw.φ.hom zw = schemePoint W w := fun w => by
    obtain ⟨Zw, fw, hfw, zw, hzw⟩ :=
      etaleTopology_exists_point_lift X.toSchPseudofunctor (hCov W_obj) (schemePoint W w)
    obtain ⟨iw, ⟨kw⟩⟩ := (Sieve.mem_ofObjects_iff U fw).mp hfw
    exact ⟨Zw, fw, iw, kw, zw, hzw⟩
  choose Zw fw iw kw zw hzw using hPointCover
  have hAffW : ∀ w : W, ∃ Vw : Scheme.{0}, Nonempty ((U (iw w)).V ≅ AlgSpace.ofScheme.obj Vw) :=
    fun w => by
      obtain ⟨Vw, _, he⟩ := hAff (iw w)
      exact ⟨Vw, he⟩
  choose V heV using hAffW
  let eV (w : W) : (U (iw w)).V ≅ AlgSpace.ofScheme.obj (V w) := (heV w).some
  let v (w : W) : StackInGroupoids.Hom (schemeStack (V w)) X :=
    Pseudofunctor.StrongTrans.vcomp
      (CategoryTheory.Pseudofunctor.ofPresheafMap.{1} (eV w).inv.hom) (U (iw w)).v
  have hvEt : ∀ w : W, IsRepresentableWith (HoldsViaSome @Etale) (v w) := fun w => by
    have hEquiv : StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := schemeStack (V w)) (Y := ofAlgSpace (U (iw w)).V)
        (CategoryTheory.Pseudofunctor.ofPresheafMap.{1} (eV w).inv.hom) := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      let F := (CategoryTheory.Pseudofunctor.ofPresheafMap (eV w).inv.hom).app ⟨op T⟩ |>.toFunctor
      let G := (CategoryTheory.Pseudofunctor.ofPresheafMap (eV w).hom.hom).app ⟨op T⟩ |>.toFunctor
      have hGF : ∀ x : (yoneda.obj (V w)).obj (op T),
          (eV w).hom.hom.app (op T) ((eV w).inv.hom.app (op T) x) = x := fun x =>
        congrArg (fun m => m.hom.app (op T) x) (eV w).inv_hom_id
      have hFG : ∀ x : (U (iw w)).V.obj.obj (op T),
          (eV w).inv.hom.app (op T) ((eV w).hom.hom.app (op T) x) = x := fun x =>
        congrArg (fun m => m.hom.app (op T) x) (eV w).hom_inv_id
      exact (CategoryTheory.Equivalence.mk F G
        (NatIso.ofComponents (fun x =>
          Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj (V w)) (X := op T)
            (M := x) (N := (F ⋙ G).obj x) (hGF x.down.as).symm)
          (fun _ => Discrete.hom_eq))
        (NatIso.ofComponents (fun x =>
          Pseudofunctor.ofPresheaf.isoMk (P := (U (iw w)).V.obj) (X := op T)
            (M := (G ⋙ F).obj x) (N := x) (hFG x.down.as))
          (fun _ => Discrete.hom_eq))).isEquivalence_functor
    exact IsRepresentableWith.precomp_fiberwiseEquiv _ hEquiv _ (U (iw w)).isEtale
  have hspec_nonempty : ∀ {L : Scheme.{0}}, IsSpecOfField L → Nonempty L ∧ Subsingleton L := by
    intro L hL
    obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff L).1 hL
    let : Field K := hK.toField
    have : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
    have : Subsingleton (Spec K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have hinv : ∀ z : L, e.inv (e.hom z) = z := fun z => by
      change (e.hom ≫ e.inv) z = z; rw [e.hom_inv_id]; rfl
    exact ⟨⟨e.inv (Classical.arbitrary _)⟩,
      ⟨fun a b => hinv a ▸ hinv b ▸ congrArg e.inv (Subsingleton.elim _ _)⟩⟩
  have hptVal_eq : ∀ {S : Scheme.{0}} {L : Scheme.{0}} (hL : IsSpecOfField L)
      (f : L ⟶ S) (s : S),
      Points.mk ⟨L, hL, f⟩ = schemePoint S s →
        f (hspec_nonempty hL).1.some = s := by
    intro S L hL f s hEq
    let ptVal : FieldPoint (yoneda.obj S) → S := fun p =>
      let fp : p.S ⟶ S := p.x
      fp (hspec_nonempty p.isSpecOfField).1.some
    have ptVal_rel : ∀ p q : FieldPoint (yoneda.obj S), Points.Rel p q → ptVal p = ptVal q := by
      rintro p q ⟨M₀, hM₀, i, j, hij⟩
      let fp : p.S ⟶ S := p.x
      let fq : q.S ⟶ S := q.x
      have m0 : M₀ := (hspec_nonempty hM₀).1.some
      have hp : i m0 = (hspec_nonempty p.isSpecOfField).1.some :=
        (hspec_nonempty p.isSpecOfField).2.elim _ _
      have hq : j m0 = (hspec_nonempty q.isSpecOfField).1.some :=
        (hspec_nonempty q.isSpecOfField).2.elim _ _
      have hcomp : i ≫ fp = j ≫ fq := hij
      calc ptVal p = fp (i m0) := congrArg fp hp.symm
        _ = (i ≫ fp) m0 := rfl
        _ = (j ≫ fq) m0 := congrArg (fun m : M₀ ⟶ S => m m0) hcomp
        _ = fq (j m0) := rfl
        _ = ptVal q := congrArg fq hq
    have hpt := congrArg (Points.lift ptVal ptVal_rel) hEq
    rw [schemePoint, Points.lift_mk, Points.lift_mk] at hpt
    have hrs : ptVal ⟨Spec (S.residueField s),
        IsSpecOfField.ofSpec _ (Field.toIsField _), S.fromSpecResidueField s⟩ = s := by
      have hmem : S.fromSpecResidueField s
          (hspec_nonempty (IsSpecOfField.ofSpec _ (Field.toIsField _))).1.some ∈
          Set.range (S.fromSpecResidueField s) := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hmem
      exact hmem
    exact hpt.trans hrs
  have hvSurj : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (w : W) (R : SpaceRep (v w) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
    intro T t x
    obtain ⟨R₁, π_a, hSurj_a⟩ := haSurj.2.2 T t
    let ga : π_a.U ⟶ T := yoneda.preimage (π_a.a ≫ R₁.toBase)
    have hga_map : yoneda.map ga = π_a.a ≫ R₁.toBase := yoneda.map_preimage _
    obtain ⟨u, hu⟩ := hSurj_a.surj x
    let K₁ : Scheme.{0} := Spec (π_a.U.residueField u)
    have hK₁ : IsSpecOfField K₁ := IsSpecOfField.ofSpec _ (Field.toIsField _)
    let q₁ : K₁ ⟶ π_a.U := π_a.U.fromSpecResidueField u
    let r₁ : R₁.space.obj (op K₁) := π_a.a.app (op K₁) q₁
    let g₁ : K₁ ⟶ T := R₁.toBase.app (op K₁) r₁
    let h₁ : K₁ ⟶ W := R₁.toSource.app (op K₁) r₁
    have hg₁_eq : g₁ = q₁ ≫ ga := by
      change (π_a.a ≫ R₁.toBase).app (op K₁) q₁ = (yoneda.map ga).app (op K₁) q₁
      rw [hga_map]
    let k₁ : K₁ := (hspec_nonempty hK₁).1.some
    have hg₁_pt : g₁ k₁ = x := by
      have hq₁_u : q₁ k₁ = u := by
        have hmem : q₁ k₁ ∈ Set.range (π_a.U.fromSpecResidueField u) := ⟨k₁, rfl⟩
        rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hmem
        exact hmem
      rw [hg₁_eq]
      exact (congrArg ga hq₁_u).trans hu
    let w : W := h₁ k₁
    obtain ⟨p₂, hp₂⟩ := Points.exists_rep (zw w)
    let K₂ : Scheme.{0} := p₂.S
    have hK₂ : IsSpecOfField K₂ := p₂.isSpecOfField
    let z₂ : (Zw w).V.obj.obj (op K₂) := p₂.x
    let h₂ : K₂ ⟶ W := (fw w).φ.hom.app (op K₂) z₂
    let k₂ : K₂ := (hspec_nonempty hK₂).1.some
    have hh₂_pt : h₂ k₂ = w := by
      have hEq : Points.mk ⟨K₂, hK₂, h₂⟩ = schemePoint W w := by
        have := hzw w
        rw [← hp₂, Points.map_mk] at this
        exact this
      exact hptVal_eq hK₂ h₂ w hEq
    let u₂ : K₂ ⟶ V w := (eV w).hom.hom.app (op K₂) ((kw w).φ.hom.app (op K₂) z₂)
    obtain ⟨z_pb, hz_fst, hz_snd⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := h₁) (g := h₂) k₁ k₂ hh₂_pt.symm
    let PB := pullback h₁ h₂
    let L : Scheme.{0} := Spec (PB.residueField z_pb)
    have hL : IsSpecOfField L := IsSpecOfField.ofSpec _ (Field.toIsField _)
    let ι_pb : L ⟶ PB := PB.fromSpecResidueField z_pb
    let α₁ : L ⟶ K₁ := ι_pb ≫ pullback.fst h₁ h₂
    let α₂ : L ⟶ K₂ := ι_pb ≫ pullback.snd h₁ h₂
    have hα_comm : α₁ ≫ h₁ = α₂ ≫ h₂ := by
      simp only [α₁, α₂, Category.assoc, pullback.condition]
    let obj₁ := (R₁.equiv (op K₁)).obj (ULift.up (Discrete.mk r₁))
    have hobj₁_fst : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) (op K₁) obj₁.fst = h₁ :=
      (SpaceRep.toSource_app R₁ (op K₁) r₁).symm
    have hobj₁_snd : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op K₁) obj₁.snd = g₁ :=
      (SpaceRep.toBase_app R₁ (op K₁) r₁).symm
    let iso₁ : (a.app ⟨op K₁⟩).toFunctor.obj (ULift.up (Discrete.mk h₁)) ≅
        (t.app ⟨op K₁⟩).toFunctor.obj (ULift.up (Discrete.mk g₁)) :=
      (a.app ⟨op K₁⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk hobj₁_fst.symm) ≪≫
        obj₁.iso ≪≫
        (t.app ⟨op K₁⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk hobj₁_snd)
    have heV_cancel : (eV w).inv.hom.app (op K₂) u₂ = (kw w).φ.hom.app (op K₂) z₂ :=
      congrArg (fun m => m.hom.app (op K₂) ((kw w).φ.hom.app (op K₂) z₂)) (eV w).hom_inv_id
    let iso₂ : ((v w).app ⟨op K₂⟩).toFunctor.obj (ULift.up (Discrete.mk u₂)) ≅
        (a.app ⟨op K₂⟩).toFunctor.obj (ULift.up (Discrete.mk h₂)) :=
      ((U (iw w)).v.app ⟨op K₂⟩).toFunctor.mapIso
          (Pseudofunctor.ofPresheaf.isoMk (P := (U (iw w)).V.obj) (X := op K₂)
            (M := ((Pseudofunctor.ofPresheafMap.{1} (eV w).inv.hom).app ⟨op K₂⟩).toFunctor.obj
              (ULift.up (Discrete.mk u₂)))
            (N := ULift.up (Discrete.mk ((kw w).φ.hom.app (op K₂) z₂)))
            (by exact heV_cancel)) ≪≫
        ((kw w).α (op K₂) z₂).symm ≪≫
        (fw w).α (op K₂) z₂
    let isoL : ((v w).app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (α₂ ≫ u₂))) ≅
        (t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (α₁ ≫ g₁))) :=
      (Cat.Hom.toNatIso ((v w).naturality α₂.op.toLoc)).app (ULift.up (Discrete.mk u₂)) ≪≫
        (X.toSchPseudofunctor.map α₂.op.toLoc).toFunctor.mapIso iso₂ ≪≫
        ((Cat.Hom.toNatIso (a.naturality α₂.op.toLoc)).app (ULift.up (Discrete.mk h₂))).symm ≪≫
        (a.app ⟨op L⟩).toFunctor.mapIso
          (Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj W) (X := op L)
            (M := ((schemeStack W).toSchPseudofunctor.map α₂.op.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk h₂)))
            (N := ((schemeStack W).toSchPseudofunctor.map α₁.op.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk h₁)))
            (by exact hα_comm.symm)) ≪≫
        (Cat.Hom.toNatIso (a.naturality α₁.op.toLoc)).app (ULift.up (Discrete.mk h₁)) ≪≫
        (X.toSchPseudofunctor.map α₁.op.toLoc).toFunctor.mapIso iso₁ ≪≫
        ((Cat.Hom.toNatIso (t.naturality α₁.op.toLoc)).app (ULift.up (Discrete.mk g₁))).symm
    obtain ⟨R, _⟩ := (hvEt w).2.2 T t
    let cL : CategoricalPullback ((v w).app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk (α₂ ≫ u₂)), ULift.up (Discrete.mk (α₁ ≫ g₁)), isoL⟩
    have := R.isEquivalence (op L)
    let rL : R.space.obj (op L) :=
      Pseudofunctor.ofPresheaf.objEquiv (op L) ((R.equiv (op L)).asEquivalence.inverse.obj cL)
    have hrL_base : R.toBase.app (op L) rL = α₁ ≫ g₁ := by
      have hc : (R.equiv (op L)).obj (ULift.up (Discrete.mk rL)) ≅ cL :=
        (R.equiv (op L)).asEquivalence.counitIso.app cL
      rw [SpaceRep.toBase_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom hc.hom.snd
    refine ⟨w, R, Points.mk ⟨L, hL, rL⟩, ?_⟩
    rw [Points.map_mk]
    have hptEq : (α₁ ≫ g₁) (hspec_nonempty hL).1.some = x := by
      have hl_pb : ι_pb (hspec_nonempty hL).1.some = z_pb := by
        have hmem : ι_pb (hspec_nonempty hL).1.some ∈ Set.range (PB.fromSpecResidueField z_pb) :=
          ⟨_, rfl⟩
        rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hmem
        exact hmem
      have hα₁_k₁ : α₁ (hspec_nonempty hL).1.some = k₁ := by
        change pullback.fst h₁ h₂ (ι_pb (hspec_nonempty hL).1.some) = k₁
        rw [hl_pb, hz_fst]
      change g₁ (α₁ (hspec_nonempty hL).1.some) = x
      rw [hα₁_k₁, hg₁_pt]
    let xL : Spec (T.residueField x) :=
      (hspec_nonempty (IsSpecOfField.ofSpec _ (Field.toIsField _))).1.some
    have hxL : T.fromSpecResidueField x xL = x := by
      have hmem : T.fromSpecResidueField x xL ∈ Set.range (T.fromSpecResidueField x) := ⟨xL, rfl⟩
      rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hmem
      exact hmem
    obtain ⟨zT, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := α₁ ≫ g₁) (g := T.fromSpecResidueField x) (hspec_nonempty hL).1.some xL
      (hptEq.trans hxL.symm)
    let M_T := Spec ((pullback (α₁ ≫ g₁) (T.fromSpecResidueField x)).residueField zT)
    have hMT : IsSpecOfField M_T := IsSpecOfField.ofSpec _ (Field.toIsField _)
    let ιT := (pullback (α₁ ≫ g₁) (T.fromSpecResidueField x)).fromSpecResidueField zT
    rw [schemePoint]
    refine Points.sound ⟨M_T, hMT, ιT ≫ pullback.fst _ _, ιT ≫ pullback.snd _ _, ?_⟩
    change (ιT ≫ pullback.fst _ _) ≫ R.toBase.app (op L) rL =
      (ιT ≫ pullback.snd _ _) ≫ T.fromSpecResidueField x
    calc (ιT ≫ pullback.fst (α₁ ≫ g₁) (T.fromSpecResidueField x)) ≫ R.toBase.app (op L) rL
        = ιT ≫ (pullback.fst (α₁ ≫ g₁) (T.fromSpecResidueField x) ≫ (α₁ ≫ g₁)) := by
            rw [hrL_base]
            exact Category.assoc ιT (pullback.fst (α₁ ≫ g₁) (T.fromSpecResidueField x)) (α₁ ≫ g₁)
      _ = ιT ≫ (pullback.snd (α₁ ≫ g₁) (T.fromSpecResidueField x) ≫ T.fromSpecResidueField x) := by
            rw [pullback.condition]
      _ = (ιT ≫ pullback.snd (α₁ ≫ g₁) (T.fromSpecResidueField x)) ≫ T.fromSpecResidueField x :=
            (Category.assoc _ _ _).symm
  have heZ : ∀ w : W, Nonempty ((⟨AlgSpace.ofScheme.obj (V w), v w, hvEt w⟩ :
      AlgebraicSpaceEtaleObject X.toSchPseudofunctor) ≅ U (iw w)) := fun w => by
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (V w), v w, hvEt w⟩
    let eZ_hom : Z ⟶ U (iw w) := EtaleSiteHom.mk (eV w).inv (Iso.refl _)
    let uV : (ofAlgSpace (U (iw w)).V).toSchPseudofunctor ⟶ X.toSchPseudofunctor := (U (iw w)).v
    let fHom : (ofAlgSpace (U (iw w)).V).toSchPseudofunctor ⟶
        (ofAlgSpace (AlgSpace.ofScheme.obj (V w))).toSchPseudofunctor :=
      CategoryTheory.Pseudofunctor.ofPresheafMap.{1} (eV w).hom.hom
    let fInv : (ofAlgSpace (AlgSpace.ofScheme.obj (V w))).toSchPseudofunctor ⟶
        (ofAlgSpace (U (iw w)).V).toSchPseudofunctor :=
      CategoryTheory.Pseudofunctor.ofPresheafMap.{1} (eV w).inv.hom
    let hId : (𝟙 (ofAlgSpace (U (iw w)).V).toSchPseudofunctor :
          (ofAlgSpace (U (iw w)).V).toSchPseudofunctor ⟶
            (ofAlgSpace (U (iw w)).V).toSchPseudofunctor) ≅
        fHom ≫ fInv :=
      Pseudofunctor.StrongTrans.isoMk
        (fun ⟨T⟩ => Cat.Hom.isoMk (NatIso.ofComponents
          (fun y => Pseudofunctor.ofPresheaf.isoMk (P := (U (iw w)).V.obj) (X := T)
            (M := y)
            (N := ((fHom ≫ fInv).app ⟨T⟩).toFunctor.obj y)
            (congrArg (fun m => m.hom.app T y.down.as) (eV w).hom_inv_id).symm)
          (fun _ => Discrete.hom_eq)))
        (fun _ => by apply Cat.Hom₂.ext; ext _; exact Discrete.hom_eq)
    let eZ_inv_iso : uV ≅ fHom ≫ (Z.v : (ofAlgSpace Z.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :=
      (Bicategory.leftUnitor uV).symm ≪≫
        Bicategory.whiskerRightIso hId uV ≪≫
        Bicategory.associator fHom fInv uV
    let eZ_inv : U (iw w) ⟶ Z := EtaleSiteHom.mk (eV w).hom eZ_inv_iso
    have hgen_isoMk : ∀ {T : Scheme.{0}ᵒᵖ} {A : Type 1} [Category.{0} A]
        (F : ((ofAlgSpace (U (iw w)).V).toSchPseudofunctor.obj ⟨T⟩) ⥤ A)
        {a b : (U (iw w)).V.obj.obj T} (hab : a = b),
        HEq (F.map (Pseudofunctor.ofPresheaf.isoMk (P := (U (iw w)).V.obj) (X := T)
              (M := ULift.up (Discrete.mk a)) (N := ULift.up (Discrete.mk b)) hab).hom)
          (𝟙 (F.obj (ULift.up (Discrete.mk a)))) := by
      rintro T A _ F a _ rfl
      exact heq_of_eq (CategoryTheory.Functor.map_id F _)
    have heZ_hom_α : ∀ (T : Scheme.{0}ᵒᵖ) (y : Z.V.obj.obj T),
        (eZ_hom.α T y).hom = 𝟙 _ := fun T y => by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eZ_hom.iso ⟨T⟩)).hom.app _ = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    have heZ_inv_α : ∀ (T : Scheme.{0}ᵒᵖ) (y : (U (iw w)).V.obj.obj T),
        (eZ_inv.α T y).hom =
          ((U (iw w)).v.app ⟨T⟩).toFunctor.map
            (Pseudofunctor.ofPresheaf.isoMk (P := (U (iw w)).V.obj) (X := T)
              (M := ULift.up (Discrete.mk y))
              (N := ULift.up (Discrete.mk ((eV w).inv.hom.app T ((eV w).hom.hom.app T y))))
              (congrArg (fun m => m.hom.app T y) (eV w).hom_inv_id).symm).hom := fun T y => by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eZ_inv.iso ⟨T⟩)).hom.app _ = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      dsimp [eZ_inv, eZ_inv_iso, hId, EtaleSiteHom.mk]
      simp
      exact Category.id_comp _
    have hcomp_α : ∀ {A B C : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (f : A ⟶ B) (g : B ⟶ C) (T : Scheme.{0}ᵒᵖ) (x : A.V.obj.obj T),
        ((f ≫ g).α T x).hom = (f.α T x).hom ≫ (g.α T (f.φ.hom.app T x)).hom := fun f g T x => by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (EtaleSiteHom.ofComponents (f.φ ≫ g.φ)
          (fun T x => f.α T x ≪≫ g.α T (f.φ.hom.app T x)) _).iso ⟨T⟩)).hom.app _ = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    have hid_α : ∀ {A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (T : Scheme.{0}ᵒᵖ) (x : A.V.obj.obj T), ((𝟙 A : A ⟶ A).α T x).hom = 𝟙 _ := fun T x => by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (EtaleSiteHom.ofComponents (𝟙 _) (fun _ _ => Iso.refl _) _).iso ⟨T⟩)).hom.app _ = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    exact ⟨{
      hom := eZ_hom
      inv := eZ_inv
      hom_inv_id := by
        refine EtaleSiteHom.ext_α (eV w).inv_hom_id (fun T y => ?_)
        rw [hcomp_α, heZ_hom_α, Category.id_comp, heZ_inv_α, hid_α]
        exact hgen_isoMk ((U (iw w)).v.app ⟨T⟩).toFunctor _
      inv_hom_id := by
        refine EtaleSiteHom.ext_α (eV w).hom_inv_id (fun T y => ?_)
        rw [hcomp_α, heZ_inv_α, heZ_hom_α, Category.comp_id, hid_α]
        exact hgen_isoMk ((U (iw w)).v.app ⟨T⟩).toFunctor _ }⟩
  exact ⟨W, V, v, iw, hvEt, heZ, hvSurj⟩

/-- Convert an étale-local perfect presentation on the transferred complex to
`PerfectAmplitudeComplex` in `D(O_X)` on a Deligne–Mumford stack `X`. -/
private theorem perfectAmplitudeComplex_of_etaleLocalPerfectPresentation
    (X : StackInGroupoids.{0}) (hX : IsDeligneMumford X)
    (E : DerivedCategory (Modules X))
    (hPres :
      let comparison := structureSheafDerivedModuleEquivalence X hX
      let changeRings := comparison.choose_spec.choose_spec.choose
      let smallQ : CochainComplex (Modules X) ℤ ⥤
          DerivedCategory.{1} (Modules X) := DerivedCategory.Q
      let largeQ : CochainComplex (Modules X) ℤ ⥤
          @DerivedCategory.{2} (Modules X) _ _ (HasDerivedCategory.standard _) :=
        @DerivedCategory.Q (Modules X) _ _ (HasDerivedCategory.standard _)
      let changeUniverse := Localization.uniq smallQ largeQ
        (HomologicalComplex.quasiIso (Modules X) (ComplexShape.up ℤ))
      etaleLocalPerfectPresentation X.toSchPseudofunctor
        ((changeUniverse.functor ⋙ changeRings.inverse).obj E) (-1) 0) :
    PerfectAmplitudeComplex X hX E := by
  classical
  let comparison := structureSheafDerivedModuleEquivalence X hX
  have : PreservesFiniteLimits (SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom) :=
    comparison.choose
  have : PreservesFiniteColimits (SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom) :=
    comparison.choose_spec.choose
  let changeRings := comparison.choose_spec.choose_spec.choose
  have hChangeRings :
      changeRings.functor =
        @Functor.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _)
          _ _ _ (HasDerivedCategory.standard _)
          (SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom) _ _ _ :=
    comparison.choose_spec.choose_spec.choose_spec.1
  let smallQ : CochainComplex (Modules X) ℤ ⥤ DerivedCategory.{1} (Modules X) :=
    DerivedCategory.Q
  let largeQ : CochainComplex (Modules X) ℤ ⥤
      @DerivedCategory.{2} (Modules X) _ _ (HasDerivedCategory.standard _) :=
    @DerivedCategory.Q (Modules X) _ _ (HasDerivedCategory.standard _)
  let changeUniverse := Localization.uniq smallQ largeQ
    (HomologicalComplex.quasiIso (Modules X) (ComplexShape.up ℤ))
  let transfer := changeUniverse.functor ⋙ changeRings.inverse
  obtain ⟨I, U, hCov, hU⟩ := (etaleLocalPerfectPresentation_iff _ _ _ _).mp hPres
  -- Part A: Build a small jointly surjective family of étale scheme charts.
  obtain ⟨ι, V, v, iw, hvEt, heZ, hvSurj⟩ :=
    etaleSchemeCover_of_etaleTopologyCover X hX U hCov (fun i => (hU i).1)
  -- Part B & C: Local presentation on each scheme chart `(V w, v w)`.
  refine ⟨ι, V, v, hvEt, hvSurj, fun w => ?_⟩
  let hVw : IsDeligneMumford (schemeStack (V w)) := schemeStack_isDeligneMumford (V w)
  let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (V w), v w, hvEt w⟩
  let eZ : Z ≅ U (iw w) := (heZ w).some
  -- Three site-equivalence pushforward functors carrying `P_i` on `Over (U (iw w))` to `Modules (schemeStack (V w))`.
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let R_V := structureSheafCommRing (schemeStack (V w)).toSchPseudofunctor
  let O_X := structureSheaf X.toSchPseudofunctor
  let J_X := etaleTopology X.toSchPseudofunctor
  let J_V := etaleTopology (schemeStack (V w)).toSchPseudofunctor
  let Φ₁ : SheafOfModules.{1} (O_X.over (U (iw w))) ⥤ SheafOfModules.{1} (O_X.over Z) :=
    SheafOfModules.overMap.{1} O_X eZ.hom
  let compZ : (ringCatSheaf R_X).over Z ⟶ O_X.over Z :=
    (J_X.overPullback RingCat.{1} Z).map (structureSheafComparison X).hom
  have : IsIso compZ := by
    change IsIso ((J_X.overPullback RingCat.{1} Z).map (structureSheafComparison X).hom)
    infer_instance
  let Φ₂ : SheafOfModules.{1} (O_X.over Z) ⥤ SheafOfModules.{1} ((ringCatSheaf R_X).over Z) :=
    SheafOfModules.restrictScalars.{1} compZ
  let Φ₃ : SheafOfModules.{1} ((ringCatSheaf R_X).over Z) ⥤ Modules (schemeStack (V w)) :=
    normalChartSliceModules hX Z
  have hΦ₁_flf : ∀ M : SheafOfModules.{1} (O_X.over (U (iw w))),
      SheafOfModules.isFiniteLocallyFree (O_X.over (U (iw w))) M →
      SheafOfModules.isFiniteLocallyFree (O_X.over Z) (Φ₁.obj M) := fun M hM => by
    have : (Over.mapIso eZ).functor.IsContinuous (J_X.over Z) (J_X.over (U (iw w))) :=
      inferInstanceAs ((Over.map eZ.hom).IsContinuous _ _)
    have : (Over.mapIso eZ).inverse.IsContinuous (J_X.over (U (iw w))) (J_X.over Z) :=
      inferInstanceAs ((Over.map eZ.inv).IsContinuous _ _)
    exact isFiniteLocallyFree_pushforward_of_siteEquiv (Over.mapIso eZ)
      (Sheaf.pushforwardOverMapIso O_X eZ.hom).inv M hM
  have hΦ₂_flf : ∀ M : SheafOfModules.{1} (O_X.over Z),
      SheafOfModules.isFiniteLocallyFree (O_X.over Z) M →
      SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R_X).over Z) (Φ₂.obj M) := fun M hM => by
    have : (CategoryTheory.Equivalence.refl (C := Over Z)).functor.IsContinuous
        (J_X.over Z) (J_X.over Z) := inferInstanceAs ((𝟭 (Over Z)).IsContinuous _ _)
    have : (CategoryTheory.Equivalence.refl (C := Over Z)).inverse.IsContinuous
        (J_X.over Z) (J_X.over Z) := inferInstanceAs ((𝟭 (Over Z)).IsContinuous _ _)
    have hpush := isFiniteLocallyFree_pushforward_of_siteEquiv
      (CategoryTheory.Equivalence.refl (C := Over Z))
      (φ := (compZ : (ringCatSheaf R_X).over Z ⟶
        ((𝟭 (Over Z)).sheafPushforwardContinuous RingCat.{1} (J_X.over Z) (J_X.over Z)).obj (O_X.over Z)))
      M hM
    have hiso : (SheafOfModules.pushforward.{1} (F := 𝟭 (Over Z))
        (compZ : (ringCatSheaf R_X).over Z ⟶
          ((𝟭 (Over Z)).sheafPushforwardContinuous RingCat.{1} (J_X.over Z) (J_X.over Z)).obj (O_X.over Z))).obj M ≅
        Φ₂.obj M :=
      (SheafOfModules.fullyFaithfulForget _).preimageIso
        (PresheafOfModules.isoMk (fun _ => Iso.refl _) (by cat_disch))
    exact (SheafOfModules.isFiniteLocallyFree.{1} _).prop_of_iso hiso hpush
  have hΦ₃_props := normalChartSliceModules_flf_and_equiv X hX Z
  have hΦ₃_flf : ∀ M : SheafOfModules.{1} ((ringCatSheaf R_X).over Z),
      SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R_X).over Z) M →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R_V) (Φ₃.obj M) := hΦ₃_props.1
  -- Exactness of `Φ₁`, `Φ₂`, `Φ₃` and of `Sheaf.modulePullback R_X R_V η`.
  have hExact_over := sliceModuleRestriction_exact O_X Z
  have hExact_over_R := sliceModuleRestriction_exact (ringCatSheaf R_X) Z
  have : PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R_X) Z) :=
    hExact_over_R.1.1
  have : PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R_X) Z) :=
    hExact_over_R.1.2
  have : PreservesFiniteLimits Φ₁ := (sliceModuleRestriction_exact O_X (U (iw w))).2 eZ.hom |>.1
  have : PreservesFiniteColimits Φ₁ := (sliceModuleRestriction_exact O_X (U (iw w))).2 eZ.hom |>.2
  have hΦ₂_eqv := sheafRestrictEquivalence (asIso compZ)
  have : PreservesFiniteLimits Φ₂ := hΦ₂_eqv.2.1
  have : PreservesFiniteColimits Φ₂ := hΦ₂_eqv.2.2
  have : Φ₃.IsEquivalence := hΦ₃_props.2
  have : PreservesFiniteLimits Φ₃ := inferInstance
  have : PreservesFiniteColimits Φ₃ := inferInstance
  -- Extract the local complex `P_i` on `Over (U (iw w))` and push it to `schemeStack (V w)`.
  obtain ⟨P_i, hPzero, hPfree, ⟨hPiso⟩⟩ := (hU (iw w)).2
  let Φ : SheafOfModules.{1} (O_X.over (U (iw w))) ⥤ Modules (schemeStack (V w)) :=
    Φ₁ ⋙ Φ₂ ⋙ Φ₃
  let Q_V : CochainComplex (Modules (schemeStack (V w))) ℤ :=
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj P_i
  let hDerSmallX : HasDerivedCategory.{1} (Modules X) := inferInstance
  let hDerSmallV : HasDerivedCategory.{1} (Modules (schemeStack (V w))) := inferInstance
  refine ⟨hVw, hDerSmallV, Q_V, ?_, ?_, ?_⟩
  · intro n hn1 hn0
    have hlt : n < -1 ∨ 0 < n := by omega
    exact Φ.map_isZero (hPzero n hlt)
  · intro n hn
    have hge : -1 ≤ n := by omega
    have hle : n ≤ 0 := by omega
    exact hΦ₃_flf _ (hΦ₂_flf _ (hΦ₁_flf _ (hPfree n hge hle)))
  · -- Identify `dmStackDerivedPullback (v w) hX hVw` with `(modulePullback).mapDerivedCategory`
    -- via `chartEtaleSliceInverseImageRestriction` + `chartEtaleSliceRingedFactor` +
    -- `ringedToposTotalLeftPullback_onCochains`.
    let η := inducedEtaleRingedToposMorphism (v w) hX hVw
    have hDense : (sliceChartFunctor hX Z).IsDenseSubsite J_V (J_X.over Z) :=
      sliceChartDense hX Z
    obtain ⟨eInvImg⟩ := chartEtaleSliceInverseImageRestriction hX (v w) (hvEt w)
    obtain ⟨rEt, vA, sq, ⟨hA⟩, ⟨hv⟩⟩ :=
      chartEtaleSliceRingedFactor hX (v w) (hvEt w) hDense eInvImg
    have hPullIso : Sheaf.modulePullback R_X R_V η ≅
        SheafOfModules.overFunctor.{1} (ringCatSheaf R_X) Z ⋙ Φ₃ :=
      Sheaf.modulePullbackTwoIso (R := R_X) (S := R_V) sq ≪≫
        Sheaf.modulePullbackCompIso (R := R_X) (S := R_X.over Z) (T := R_V) rEt vA ≪≫
        Functor.isoWhiskerRight hA (Sheaf.modulePullback (R_X.over Z) R_V vA) ≪≫
        Functor.isoWhiskerLeft (SheafOfModules.overFunctor.{1} (ringCatSheaf R_X) Z) hv
    have : (Sheaf.modulePullback R_X R_V η).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R_X R_V η).choose
    have : PreservesFiniteLimits (Sheaf.modulePullback R_X R_V η) :=
      preservesFiniteLimits_of_natIso hPullIso.symm
    have : PreservesFiniteColimits (Sheaf.modulePullback R_X R_V η) :=
      preservesFiniteColimits_of_natIso hPullIso.symm
    have : (Sheaf.modulePullback R_X R_V η).PreservesHomology :=
      Functor.preservesHomology_of_preservesEpis_and_kernels _
    have : (dmStackDerivedPullback (v w) hX hVw).IsLeftDerivedFunctor
        (Sheaf.ringedToposPullbackCochainComparison R_X R_V η)
        (HomologicalComplex.quasiIso (Modules X) (ComplexShape.up ℤ)) :=
      Sheaf.ringedToposTotalLeftPullback_onCochains R_X R_V η
    have : (Sheaf.modulePullback R_X R_V η).mapDerivedCategory.IsLeftDerivedFunctor
        (Sheaf.modulePullback R_X R_V η).mapDerivedCategoryFactors.hom
        (HomologicalComplex.quasiIso (Modules X) (ComplexShape.up ℤ)) :=
      Functor.isLeftDerivedFunctor_of_inverts
        (HomologicalComplex.quasiIso (Modules X) (ComplexShape.up ℤ))
        (Sheaf.modulePullback R_X R_V η).mapDerivedCategory
        (Sheaf.modulePullback R_X R_V η).mapDerivedCategoryFactors
    have hDerPullIso : dmStackDerivedPullback (v w) hX hVw ≅
        (Sheaf.modulePullback R_X R_V η).mapDerivedCategory :=
      Functor.leftDerivedUnique
        (Sheaf.modulePullback R_X R_V η).mapDerivedCategory
        (dmStackDerivedPullback (v w) hX hVw)
        (Sheaf.ringedToposPullbackCochainComparison R_X R_V η)
        (Sheaf.modulePullback R_X R_V η).mapDerivedCategoryFactors.hom
        (HomologicalComplex.quasiIso (Modules X) (ComplexShape.up ℤ))
    -- Lift `E` to a cochain complex `K`, transfer to `K₀`, compare along `changeUniverse_V`.
    let K : CochainComplex (Modules X) ℤ := smallQ.objPreimage E
    let hK : smallQ.obj K ≅ E := smallQ.objObjPreimageIso E
    let G_eqv := sheafRestrictEquiv (structureSheafComparison X)
    have : G_eqv.functor.Additive :=
      inferInstanceAs ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom).Additive)
    have : G_eqv.inverse.Additive :=
      inferInstanceAs ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).Additive)
    have : G_eqv.functor.PreservesZeroMorphisms := inferInstance
    have : G_eqv.inverse.PreservesZeroMorphisms := inferInstance
    have : Φ₃.PreservesZeroMorphisms := inferInstance
    have : Φ₃.Additive := Functor.additive_of_preserves_binary_products Φ₃
    have : Φ.Additive := inferInstance
    let K₀ : CochainComplex (SheafOfModules.{1} O_X) ℤ :=
      (G_eqv.inverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    let hGK₀ : (G_eqv.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀ ≅ K :=
      (NatIso.mapHomologicalComplex G_eqv.counitIso (ComplexShape.up ℤ)).app K
    let smallQ_V : CochainComplex (Modules (schemeStack (V w))) ℤ ⥤
        @DerivedCategory.{1} (Modules (schemeStack (V w))) _ _ hDerSmallV :=
      @DerivedCategory.Q _ _ _ hDerSmallV
    let largeQ_V : CochainComplex (Modules (schemeStack (V w))) ℤ ⥤
        @DerivedCategory.{2} (Modules (schemeStack (V w))) _ _ (HasDerivedCategory.standard _) :=
      @DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)
    let changeUniverse_V := Localization.uniq smallQ_V largeQ_V
      (HomologicalComplex.quasiIso (Modules (schemeStack (V w))) (ComplexShape.up ℤ))
    -- Compare the two ordinary functors on `K₀` and `K`.
    have hOverComp : SheafOfModules.overFunctor.{1} O_X (U (iw w)) ⋙ Φ₁ ≅
        SheafOfModules.overFunctor.{1} O_X Z :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by cat_disch)
    have hOverRestr : SheafOfModules.overFunctor.{1} O_X Z ⋙ Φ₂ ≅
        G_eqv.functor ⋙ SheafOfModules.overFunctor.{1} (ringCatSheaf R_X) Z :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by cat_disch)
    have hFuncIso : SheafOfModules.overFunctor.{1} O_X (U (iw w)) ⋙ Φ ≅
        G_eqv.functor ⋙ SheafOfModules.overFunctor.{1} (ringCatSheaf R_X) Z ⋙ Φ₃ :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight hOverComp (Φ₂ ⋙ Φ₃) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight hOverRestr Φ₃ ≪≫
        Functor.associator _ _ _
    have hCochainIso :
        ((Sheaf.modulePullback R_X R_V η).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
        ((SheafOfModules.overFunctor.{1} O_X (U (iw w)) ⋙ Φ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K₀ :=
      (NatIso.mapHomologicalComplex hPullIso (ComplexShape.up ℤ)).app K ≪≫
        ((SheafOfModules.overFunctor.{1} (ringCatSheaf R_X) Z ⋙ Φ₃).mapHomologicalComplex
          (ComplexShape.up ℤ)).mapIso hGK₀.symm ≪≫
        ((NatIso.mapHomologicalComplex hFuncIso (ComplexShape.up ℤ)).app K₀).symm
    have hPhiDerived : largeQ_V.obj
        (((SheafOfModules.overFunctor.{1} O_X (U (iw w)) ⋙ Φ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K₀) ≅ largeQ_V.obj Q_V := by
      let : HasDerivedCategory (SheafOfModules.{1} O_X) := HasDerivedCategory.standard _
      let : HasDerivedCategory (SheafOfModules.{1} (O_X.over (U (iw w)))) :=
        HasDerivedCategory.standard _
      let : HasDerivedCategory (Modules X) := HasDerivedCategory.standard _
      let : HasDerivedCategory (Modules (schemeStack (V w))) := HasDerivedCategory.standard _
      let stdQ_X0 : CochainComplex (SheafOfModules.{1} O_X) ℤ ⥤
          @DerivedCategory.{2} (SheafOfModules.{1} O_X) _ _ (HasDerivedCategory.standard _) :=
        @DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)
      let stdQ_Ui : CochainComplex (SheafOfModules.{1} (O_X.over (U (iw w)))) ℤ ⥤
          @DerivedCategory.{2} (SheafOfModules.{1} (O_X.over (U (iw w)))) _ _
            (HasDerivedCategory.standard _) :=
        @DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)
      have hK₀_transfer : stdQ_X0.obj K₀ ≅ transfer.obj E := by
        have hCR : changeRings.functor.obj (stdQ_X0.obj K₀) ≅ largeQ.obj K := by
          refine (eqToIso (congrArg (fun F => F.obj (stdQ_X0.obj K₀)) hChangeRings)) ≪≫ ?_
          exact ((SheafOfModules.restrictScalars.{1}
              (structureSheafComparison X).hom).mapDerivedCategoryFactors.app K₀) ≪≫
            largeQ.mapIso hGK₀
        have hCU : largeQ.obj K ≅ changeUniverse.functor.obj E :=
          ((Localization.compUniqFunctor smallQ largeQ
            (HomologicalComplex.quasiIso (Modules X) (ComplexShape.up ℤ))).app K).symm ≪≫
            changeUniverse.functor.mapIso hK
        exact (changeRings.unitIso.app (stdQ_X0.obj K₀)) ≪≫
          changeRings.inverse.mapIso (hCR ≪≫ hCU)
      let sliceRestr := Localization.lift
        (((SheafOfModules.overFunctor.{1} O_X (U (iw w))).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ stdQ_Ui)
        (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor (U (iw w))) stdQ_X0
      have hSliceIso : stdQ_Ui.obj
          (((SheafOfModules.overFunctor.{1} O_X (U (iw w))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K₀) ≅ stdQ_Ui.obj P_i :=
        ((Localization.fac _ (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor (U (iw w)))
            stdQ_X0).app K₀).symm ≪≫
          sliceRestr.mapIso hK₀_transfer ≪≫ hPiso
      exact (Φ.mapDerivedCategoryFactors.app
          (((SheafOfModules.overFunctor.{1} O_X (U (iw w))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K₀)).symm ≪≫
        Φ.mapDerivedCategory.mapIso hSliceIso ≪≫
        Φ.mapDerivedCategoryFactors.app P_i
    -- Assemble in `DerivedCategory.{2}` and reflect along `changeUniverse_V`.
    have hSmallPull : (dmStackDerivedPullback (v w) hX hVw).obj E ≅
        smallQ_V.obj (((Sheaf.modulePullback R_X R_V η).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) :=
      (dmStackDerivedPullback (v w) hX hVw).mapIso hK.symm ≪≫
        hDerPullIso.app (smallQ.obj K) ≪≫
        (@Functor.mapDerivedCategoryFactors _ _ _ hDerSmallX _ _ _ hDerSmallV
          (Sheaf.modulePullback R_X R_V η) _ _ _).app K
    have hLargeIso : changeUniverse_V.functor.obj ((dmStackDerivedPullback (v w) hX hVw).obj E) ≅
        changeUniverse_V.functor.obj (smallQ_V.obj Q_V) :=
      changeUniverse_V.functor.mapIso hSmallPull ≪≫
        (Localization.compUniqFunctor smallQ_V largeQ_V
          (HomologicalComplex.quasiIso (Modules (schemeStack (V w))) (ComplexShape.up ℤ))).app _ ≪≫
        largeQ_V.mapIso hCochainIso ≪≫
        hPhiDerived ≪≫
        ((Localization.compUniqFunctor smallQ_V largeQ_V
          (HomologicalComplex.quasiIso (Modules (schemeStack (V w))) (ComplexShape.up ℤ))).app Q_V).symm
    exact ⟨changeUniverse_V.fullyFaithfulFunctor.preimageIso hLargeIso⟩

/-- The dual tangent index has chartwise amplitude on the particular realization of
the universal curve determined by the target lift. -/
@[blueprint "stable_map_obstruction_amplitude_of_universal_lift"]
theorem stableMapObstructionAmplitudeOfUniversalLift
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (E : DerivedCategory (Modules (stableMapDMRealization Y n β).X))
    (hE : Nonempty (E ≅ relativeMapObstructionComplex F
      (TauCeti.Stack.twoFiberProduct.fst p q) (SDM Y.scheme) hU hM
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap)
        (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1)) :
    PerfectAmplitudeComplex (stableMapDMRealization Y n β).X hM E := by
  classical
  -- Step 1: Extract the reference universal curve from `stableMapUniversalSquareGeometryData`
  -- and transport `hProper`, `hFlatFP`, `hFibre` to `twoFiberProduct.fst p q`.
  have hGeom :
      IsProperStack (TauCeti.Stack.twoFiberProduct.fst p q) ∧
      IsRepresentableWith (HoldsViaSome (@AlgebraicGeometry.Flat ⊓ @LocallyOfFinitePresentation))
        (TauCeti.Stack.twoFiberProduct.fst p q) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k]
        (x : StackInGroupoids.Hom (schemeStack (Spec (.of k))) (stableMapDMRealization Y n β).X),
        ∃ (R : SpaceRep (TauCeti.Stack.twoFiberProduct.fst p q) x) (D : Scheme.{0})
          (d : D ⟶ Spec (.of k)) (e : R.space ≅ yoneda.obj D),
          e.hom ≫ yoneda.map d = R.toBase ∧ PrestableFamily d ∧ GenusZero d := by
    have hBase := stableMapUniversalSquareGeometryData Y n β
    rw [stableMapUniversalSquareWith_eq] at hBase
    rcases hBase with ⟨_, _, hBG, hBS, hCG, hCS, _, _, _, p₀, q₀, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hGeometry⟩
    rcases hGeometry with ⟨hM₀, hU₀, hY₀, hS₀, h₀, F₀, hLift₀, _, _,
      hProper₀, hFlatFP₀, hFibre₀⟩
    let B₀ := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X
    let C₀ := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
    let p₀' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B₀ := p₀
    let q₀' : StackInGroupoids.Hom C₀ B₀ := q₀
    obtain ⟨Φ, hΦ, ⟨γ⟩⟩ := universalLiftFiberwiseEquiv Y n β p q h F hF p₀' q₀' h₀ F₀ hLift₀
    refine ⟨?_, ?_, ?_⟩
    · exact isRepresentableWith_of_iso γ
        (IsRepresentableWith.precomp_fiberwiseEquiv Φ hΦ _ hProper₀)
    · exact isRepresentableWith_of_iso γ
        (IsRepresentableWith.precomp_fiberwiseEquiv Φ hΦ _ hFlatFP₀)
    · let P_fibre : BaseHomProperty.{0} := fun {X T} f =>
        ∀ (k : Type) [Field k] [IsAlgClosed k], T = Spec (.of k) →
          ∃ (D : Scheme.{0}) (d : D ⟶ T) (e : X ≅ yoneda.obj D),
            e.hom ≫ yoneda.map d = f ∧ PrestableFamily d ∧ GenusZero d
      have hP₀ : IsRepresentableWith P_fibre (TauCeti.Stack.twoFiberProduct.fst p₀' q₀') := by
        refine ⟨hProper₀.1, hProper₀.2.1, fun T t => ?_⟩
        by_cases hT : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k), T = Spec (.of k)
        · rcases hT with ⟨k, hkF, hkA, rfl⟩
          obtain ⟨R, D, d, e, hcomm, hprest, hgen⟩ := hFibre₀ k t
          exact ⟨R, fun k' _ _ _ => ⟨D, d, e, hcomm, hprest, hgen⟩⟩
        · obtain ⟨R, _⟩ := hProper₀.2.2 T t
          exact ⟨R, fun k hkF hkA hEq => (hT ⟨k, hkF, hkA, hEq⟩).elim⟩
      have hPπ : IsRepresentableWith P_fibre (TauCeti.Stack.twoFiberProduct.fst p q) :=
        isRepresentableWith_of_iso γ (IsRepresentableWith.precomp_fiberwiseEquiv Φ hΦ _ hP₀)
      intro k _ _ x
      obtain ⟨R, hR⟩ := hPπ.2.2 (Spec (.of k)) x
      exact ⟨R, hR k rfl⟩
  -- Step 2: Apply `universalStableMapIndexBounds` to get `etaleLocalPerfectPresentation`.
  have hBounds := universalStableMapIndexBounds Y n β p q hM hU
    (SDM Y.scheme) (SDM (Spec (.of ℂ))) hGeom.1 hGeom.2.1 F hGeom.2.2
  have hEtalePres := hBounds.2.1
  -- Step 3: Convert `etaleLocalPerfectPresentation` of `transfer.obj E_rel` to
  -- `PerfectAmplitudeComplex` of `E_rel`.
  let E_rel := relativeMapObstructionComplex F
    (TauCeti.Stack.twoFiberProduct.fst p q) (SDM Y.scheme) hU hM
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap)
      (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1
  have hPerfRel : PerfectAmplitudeComplex (stableMapDMRealization Y n β).X hM E_rel :=
    perfectAmplitudeComplex_of_etaleLocalPerfectPresentation
      (stableMapDMRealization Y n β).X hM E_rel hEtalePres
  -- Step 4: Transport `PerfectAmplitudeComplex` along `hE : Nonempty (E ≅ E_rel)`.
  obtain ⟨isoE⟩ := hE
  obtain ⟨ι, V, v, hvEt, hvSurj, hvLoc⟩ := hPerfRel
  refine ⟨ι, V, v, hvEt, hvSurj, fun i => ?_⟩
  obtain ⟨hVi, hDerVi, P, hPzero, hPfree, ⟨hPiso⟩⟩ := hvLoc i
  exact ⟨hVi, hDerVi, P, hPzero, hPfree,
    ⟨(dmStackDerivedPullback (v i) hM hVi).mapIso isoE ≪≫ hPiso⟩⟩

end HodgeAtoms.Stack

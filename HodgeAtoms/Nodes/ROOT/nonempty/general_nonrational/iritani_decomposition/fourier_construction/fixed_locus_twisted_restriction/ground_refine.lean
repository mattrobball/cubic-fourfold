module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_atlas_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_cell
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- Lift an arbitrary comparison to the source of a presentation after a
surjective étale refinement, preserving its specified cell. -/
theorem bigJFixed_ground_refine {X Y : StackInGroupoids.{0}}
    {τ : StackInGroupoids.Hom Y X} (T : RelativeDmCotangentPresentation τ)
    {T0 : Scheme.{0}} (a : (schemeStack T0).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (b : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack T.base.U).toSchPseudofunctor)
    (e : b ≫ T.base.map ≅ a ≫ τ) :
    ∃ (V : Scheme.{0}) (v : V ⟶ T0) (k : V ⟶ T.source.U),
      Etale v ∧ Surjective v ∧
      ∃ (x : SchemeMap k ≫ T.source.map ≅ SchemeMap v ≫ a)
        (y : SchemeMap k ≫ SchemeMap T.chartMap ≅ SchemeMap v ≫ b),
      (α_ (SchemeMap k) (SchemeMap T.chartMap) T.base.map) ≪≫
        ((SchemeMap k) ◁ᵢ T.chartComm) ≪≫ (α_ (SchemeMap k) T.source.map τ).symm ≪≫ (x ▷ᵢ τ) =
      (y ▷ᵢ T.base.map) ≪≫ (α_ (SchemeMap v) b T.base.map) ≪≫
        ((SchemeMap v) ◁ᵢ e) ≪≫ (α_ (SchemeMap v) a τ).symm := by
  obtain ⟨rA,ex,es,co,hrAEtale,hrASurj⟩ := T.etaleCover
  obtain ⟨s,i,j,h⟩ := (twoFibreProduct_universal τ T.base.map
    (schemeStack T0).toSchPseudofunctor).1 a b e.symm
  have hV : ∃ (V : Scheme.{0}) (v0 : V ⟶ T0) (k1 : V ⟶ T.source.U),
      Etale v0 ∧ Surjective v0 ∧
      Nonempty (SchemeMap k1 ≫ rA ≅ SchemeMap v0 ≫ s) := by
    obtain ⟨R, hREtale⟩ := hrAEtale.2.2 T0 s
    obtain ⟨R', hRSurj'⟩ := hrASurj.2.2 T0 s
    have hRSurj : HoldsViaSome @Surjective R.toBase :=
      (representation_invariance (Or.inr (Or.inl rfl)) R R').2 hRSurj'
    obtain ⟨π, hv0Etale⟩ := hREtale
    have hv0Surj : Surjective (yoneda.preimage (π.a ≫ R.toBase)) :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R.isAlgebraicSpace R.toBase).1
        hRSurj π
    let V : Scheme.{0} := π.U
    let v0 : V ⟶ T0 := yoneda.preimage (π.a ≫ R.toBase)
    let ψ : (schemeStack V).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} rA s :=
      HodgeAtoms.Stack.ofPresheafHom π.a ≫ R.bicategoricalEquivalence.hom
    let ψ1 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T.source.U).toSchPseudofunctor :=
      ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} rA s
    let k1 : V ⟶ T.source.U := yoneda.preimage (homOfStrongTrans ψ1)
    have hk1_map : yoneda.map k1 = homOfStrongTrans ψ1 := yoneda.map_preimage _
    let ek1 : SchemeMap k1 ≅ ψ1 :=
      eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) hk1_map) ≪≫
        mapNatTransHomOfStrongTransIso ψ1
    let ψ2 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor :=
      ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} rA s
    let ev0 : ψ2 ≅ SchemeMap v0 :=
      (α_ (HodgeAtoms.Stack.ofPresheafHom π.a)
          R.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{1, 0} rA s)) ≪≫
        Bicategory.whiskerLeftIso
          (HodgeAtoms.Stack.ofPresheafHom π.a)
          R.bicategoricalEquivalenceToBase ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp π.a R.toBase).symm ≪≫
        eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
          (yoneda.map_preimage (π.a ≫ R.toBase)).symm)
    let γ1 : SchemeMap k1 ≫ rA ≅ SchemeMap v0 ≫ s :=
      Bicategory.whiskerRightIso ek1 rA ≪≫
        (α_ ψ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} rA s) rA) ≪≫
        Bicategory.whiskerLeftIso ψ (twoFibreProductComm.{0,1} rA s) ≪≫
        (α_ ψ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} rA s) s).symm ≪≫
        Bicategory.whiskerRightIso ev0 s
    exact ⟨V, v0, k1, hv0Etale, hv0Surj, ⟨γ1⟩⟩
  obtain ⟨V, v0, k1, hv0Etale, hv0Surj, ⟨γ1⟩⟩ := hV
  refine ⟨V,v0,k1,hv0Etale,hv0Surj,?_⟩
  exact bigJFixed_ground_cell τ T.base.map _ _ (twoFibreProductComm.{0,1} τ T.base.map)
    rA _ _ ex es T.chartComm co s _ _ i j e h _ _ γ1
end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.composite_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.base_transport
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.realization_comparison
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_compare
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.trace_pair_same

public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.projection_iso



public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_square
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.smooth_target_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

-- Do not unfold composition to the model of the localization.
attribute [local irreducible] instCategoryDerivedCategory

-- Allow the two presentations of a represented scheme to compare at
-- instance transparency inside the final diagram.
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme



/-- T3: the descended cotangent map over two equivalences is an isomorphism. -/
theorem isIso_relativeDmCotangentDescent_of_equiv
    {X X' S S' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : St X ⟶ St S) (f' : St X' ⟶ St S')
    (g : StackInGroupoids.Hom X' X) (hg : g.IsFiberwiseEquiv)
    (h : StackInGroupoids.Hom S' S) (hh : h.IsFiberwiseEquiv)
    (e : (g ≫ f : St X' ⟶ St S) ≅ f' ≫ h)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f') :
    IsIso (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val := by
  have hgEtale : IsRepresentableWith (HoldsViaSome @Etale) g :=
    isRepresentableEtale_of_isFiberwiseEquiv g hg
  have hhEtale : IsRepresentableWith (HoldsViaSome @Etale) h :=
    isRepresentableEtale_of_isFiberwiseEquiv h hh
  refine hS.nonempty_smoothAtlas.elim fun a => ?_
  let B : RelativeDmCotangentPresentation (X := X') (S := S) (g.vcomp f) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hX' hS a
  let e₁ :=
    (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S.toSchPseudofunctor)
      (g.vcomp f)).symm
  let e₂ : ((𝟙 X' : StackInGroupoids.Hom X' X') ≫ (g.vcomp f) :
      X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ f' ≫ h :=
    Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S.toSchPseudofunctor)
      (g.vcomp f) ≪≫ e
  let α :=
    Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g
  let β :=
    (Bicategory.rightUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h).symm
  let e_mid : g ≫ f ≅ f' ≫ (h ≫ 𝟙 S.toSchPseudofunctor) :=
    e ≪≫ Bicategory.whiskerLeftIso f' β
  let cell : ((𝟙 X'.toSchPseudofunctor) ≫ g) ≫ f ≅
      f' ≫ (h ≫ 𝟙 S.toSchPseudofunctor) :=
    let X₀ := X.toSchPseudofunctor
    let X₁ := X'.toSchPseudofunctor
    let S₀ := S.toSchPseudofunctor
    let S₁ := S.toSchPseudofunctor
    let S₂ := S'.toSchPseudofunctor
    let a := Bicategory.associator (a := X₁) (b := X₁) (c := X₀) (d := S₀)
      (𝟙 X₁) g f
    let b := Bicategory.whiskerLeftIso (a := X₁) (b := X₁) (c := S₀) (𝟙 X₁) e₁
    let c := Bicategory.associator (a := X₁) (b := X₁) (c := S₁) (d := S₀)
      (𝟙 X₁) (g.vcomp f) (𝟙 S₀)
    let d := Bicategory.whiskerRightIso (a := X₁) (b := S₁) (c := S₀) e₂ (𝟙 S₀)
    let q := Bicategory.associator (a := X₁) (b := S₂) (c := S₁) (d := S₀)
      f' h (𝟙 S₀)
    a.trans (b.trans (c.symm.trans (d.trans q)))
  let u := RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S)
      hX hX' hS hS f (g.vcomp f) g (𝟙 S.toSchPseudofunctor) e₁ A B
  let v := RelativeDmCotangentDescent (X := X') (S := S) (X' := X') (S' := S')
      hX' hX' hS hS' (g.vcomp f) f' (𝟙 X' : StackInGroupoids.Hom X' X') h e₂ B A'
  let w := RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
      hX hX' hS hS' f f' ((𝟙 X'.toSchPseudofunctor) ≫ g)
      (h ≫ 𝟙 S.toSchPseudofunctor) cell A A'
  let dmid := RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
      hX hX' hS hS' f f' g (h ≫ 𝟙 S.toSchPseudofunctor) e_mid A A'
  have h₁ : IsIso u.val := by
    dsimp only [u, e₁]
    exact relativeDmCotangent_etale_isIso (X := X) (Y := X') (S := S)
      hX hX' hS f g hgEtale A B
  have h₂ : IsIso v.val := by
    dsimp only [v]
    exact relativeDmCotangent_etaleBase_isIso (X := X') (S := S) (S' := S')
      hX' hS hS' (g.vcomp f) f' h e₂ hhEtale B A'
  have bicell : ∀ {𝓑 : Type 2} [Bicategory 𝓑] {x0 x1 s1 s0 : 𝓑}
      {g : x1 ⟶ x0} {f : x0 ⟶ s0} {f' : x1 ⟶ s1} {h : s1 ⟶ s0}
      (e : g ≫ f ≅ f' ≫ h),
      let e₁ : g ≫ f ≅ (g ≫ f) ≫ 𝟙 s0 :=
        (Bicategory.rightUnitor (a := x1) (b := s0) (g ≫ f)).symm
      let e₂ : (𝟙 x1) ≫ (g ≫ f) ≅ f' ≫ h :=
        Bicategory.leftUnitor (a := x1) (b := s0) (g ≫ f) ≪≫ e
      let α : (𝟙 x1) ≫ g ≅ g :=
        Bicategory.leftUnitor (a := x1) (b := x0) g
      let β : h ≅ h ≫ 𝟙 s0 :=
        (Bicategory.rightUnitor (a := s1) (b := s0) h).symm
      let e_mid : g ≫ f ≅ f' ≫ (h ≫ 𝟙 s0) :=
        e ≪≫ Bicategory.whiskerLeftIso f' β
      let cell : ((𝟙 x1) ≫ g) ≫ f ≅ f' ≫ (h ≫ 𝟙 s0) :=
        let a := Bicategory.associator (a := x1) (b := x1) (c := x0) (d := s0)
          (𝟙 x1) g f
        let b := Bicategory.whiskerLeftIso (a := x1) (b := x1) (c := s0)
          (𝟙 x1) e₁
        let c := Bicategory.associator (a := x1) (b := x1) (c := s0) (d := s0)
          (𝟙 x1) (g ≫ f) (𝟙 s0)
        let d := Bicategory.whiskerRightIso (a := x1) (b := s0) (c := s0)
          e₂ (𝟙 s0)
        let q := Bicategory.associator (a := x1) (b := s1) (c := s0) (d := s0)
          f' h (𝟙 s0)
        a.trans (b.trans (c.symm.trans (d.trans q)))
      Bicategory.whiskerRightIso α f ≪≫ e_mid = cell := by
    intro 𝓑 _ x0 x1 s1 s0 g f f' h e
    dsimp only
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.comp_whiskerRight, Category.assoc]
    bicategory
  have hcellcompat : Bicategory.whiskerRightIso α f ≪≫ e_mid = cell := by
    exact bicell (𝓑 := SchPseudofunctor.{0})
      (x0 := X.toSchPseudofunctor) (x1 := X'.toSchPseudofunctor)
      (s1 := S'.toSchPseudofunctor) (s0 := S.toSchPseudofunctor)
      (g := g) (f := f) (f' := f') (h := h) e
  have hleft : IsIso (u.val ≫
      (dmDerivedPullbackIdentityIso X' hX').inv.app (B.cotangentObject hX' hS) ≫
      v.val) := by
    infer_instance
  have hcomp := relativeDmCotangentDescent_comp_rightId
    (X := X) (S := S) (X' := X') (S' := S)
    hX hX' hS hS (S'' := S') hS'
    (f := f) (f' := g.vcomp f) (f'' := f')
    (g := g) (h := 𝟙 S.toSchPseudofunctor) (e := e₁)
    (h' := h) (e' := e₂) (A := A) (B := B) (C := A')
  dsimp only [u, v, w, cell] at hcomp
  have hRHS : IsIso ((dmEtaleDerivedTwoMorphism hX hX' α).inv.app
      (A.cotangentObject hX hS) ≫ w.val) := by
    dsimp only [w, α, cell]
    rw [← hcomp]
    exact hleft
  have hcell : IsIso w.val := by
    have : IsIso ((dmEtaleDerivedTwoMorphism hX hX' α).inv.app
        (A.cotangentObject hX hS) ≫ w.val) := hRHS
    exact IsIso.of_isIso_comp_left
      ((dmEtaleDerivedTwoMorphism hX hX' α).inv.app (A.cotangentObject hX hS)) w.val
  have hleftEq := relativeDmCotangentDescent_val_congr_left
    (f := f) (f' := f')
    (g := (𝟙 X'.toSchPseudofunctor) ≫ g)
    (h := h ≫ 𝟙 S.toSchPseudofunctor)
    (e := cell) (A := A) (A' := A')
    (hX := hX) (hX' := hX') (hS := hS) (hS' := hS')
    (g' := g) (e' := e_mid) (α := α) hcellcompat
  have hmid : IsIso dmid.val := by
    have hEq : (dmEtaleDerivedTwoMorphism hX hX' α).hom.app
        (A.cotangentObject hX hS) ≫ dmid.val = w.val := by
      simpa only [dmid, w] using hleftEq
    have : IsIso ((dmEtaleDerivedTwoMorphism hX hX' α).hom.app
        (A.cotangentObject hX hS) ≫ dmid.val) := by
      rw [hEq]
      exact hcell
    exact IsIso.of_isIso_comp_left
      ((dmEtaleDerivedTwoMorphism hX hX' α).hom.app (A.cotangentObject hX hS)) dmid.val
  have hbottom := relativeDmCotangentDescent_val_congr_bottom
    (f := f) (f' := f')
    (g := g) (h := h) (e := e) (A := A) (A' := A')
    (hX := hX) (hX' := hX') (hS := hS) (hS' := hS')
    (h' := h ≫ 𝟙 S.toSchPseudofunctor) (e' := e_mid) (β := β)
    (hcompat := rfl)
  rw [hbottom]
  simpa only [dmid] using hmid

end HodgeAtoms.Stack

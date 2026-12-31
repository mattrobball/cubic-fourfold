module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.api
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_hyperplane_twisting_sheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
public import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.scheme_maps_module
public import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.scheme_maps_module.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
public import HodgeAtoms.Nodes.def.chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_trans_coherence
import HodgeAtoms.Nodes.def.stack_layer.stack_action_mixed_dm.point_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_scheme
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Naturality of the transition isomorphism of a compatible scheme-map family under an
isomorphism of the pulled-back sheaf. -/
theorem schemeMapsTrans_map_natural {B T' T : Scheme.{u}}
    (L L' : FiniteLocallyFreeSheaf B) (e : L ≅ L')
    (f : T' ⟶ T) (g : T ⟶ B) (g' : T' ⟶ B) (h : f ≫ g = g') :
    (schemeMapsTrans L f g g' h).hom ≫ (FiniteLocallyFreeSheaf.pullback g').map e.hom =
      (FiniteLocallyFreeSheaf.pullback f).map ((FiniteLocallyFreeSheaf.pullback g).map e.hom) ≫
        (schemeMapsTrans L' f g g' h).hom := by
  subst h
  rw [schemeMapsTrans_eq, schemeMapsTrans_eq]
  simp only [Iso.trans_hom, Iso.app_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact ((FiniteLocallyFreeSheaf.pullbackComp f g).hom.naturality e.hom).symm

/-- An isomorphism of finite locally free sheaves on `B`, pulled back along the same compatible
family of scheme maps from a stack, gives an isomorphism of the assembled stack modules. -/
theorem stackFiniteLocallyFree_ofSchemeMaps_iso_of_iso {Z : StackInGroupoids.{u}}
    {B : Scheme.{u}}
    (L L' : FiniteLocallyFreeSheaf B) (e : L ≅ L')
    (c : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y')
    (hc' : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y') :
    Nonempty ((stackFiniteLocallyFree_ofSchemeMaps L c hc).carrier ≅
      (stackFiniteLocallyFree_ofSchemeMaps L' c hc').carrier) := by
  classical
  let obj₁ := fun y : Z.toSchPseudofunctor.CoGrothendieck =>
    (FiniteLocallyFreeSheaf.pullback (c y)).obj L
  let obj₂ := fun y : Z.toSchPseudofunctor.CoGrothendieck =>
    (FiniteLocallyFreeSheaf.pullback (c y)).obj L'
  let trans₁ := fun {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) =>
    schemeMapsTrans L f.base (c y) (c y') (hc f)
  let trans₂ := fun {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) =>
    schemeMapsTrans L' f.base (c y) (c y') (hc' f)
  let id₁ := fun y => schemeMapsTrans_id L (c y) (hc (𝟙 y))
  let comp₁ := fun {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck}
      (f : y'' ⟶ y') (g : y' ⟶ y) =>
    schemeMapsTrans_comp L f.base g.base (c y) (c y') (c y'') (hc g) (hc f) (hc (f ≫ g))
  let id₂ := fun y => schemeMapsTrans_id L' (c y) (hc' (𝟙 y))
  let comp₂ := fun {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck}
      (f : y'' ⟶ y') (g : y' ⟶ y) =>
    schemeMapsTrans_comp L' f.base g.base (c y) (c y') (c y'') (hc' g) (hc' f) (hc' (f ≫ g))
  let φ := fun y => (FiniteLocallyFreeSheaf.pullback (c y)).mapIso e
  have hφ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (trans₁ f).hom ≫ (φ y').hom =
        (FiniteLocallyFreeSheaf.pullback f.base).map (φ y).hom ≫ (trans₂ f).hom := by
    intro y' y f
    exact schemeMapsTrans_map_natural L L' e f.base (c y) (c y') (hc f)
  obtain ⟨iso⟩ := ofTrans_carrier_iso obj₁ obj₂ trans₁ trans₂ id₁ comp₁ id₂ comp₂ φ hφ
  refine ⟨?_⟩
  simpa only [stackFiniteLocallyFree_ofSchemeMaps_eq_ofTrans] using iso

/-- Naturality of the pullback composition comparison under changing the compatible family of
scheme maps. -/
theorem schemeMapsTrans_pullback_comp_natural
    {B0 T' T B : Scheme.{u}} (k : B ⟶ B0) (L : FiniteLocallyFreeSheaf B0)
    (f : T' ⟶ T) (c : T ⟶ B) (c' : T' ⟶ B) (hc : f ≫ c = c') :
    let hck : f ≫ (c ≫ k) = c' ≫ k := by rw [← Category.assoc, hc]
    let Ltmp := (FiniteLocallyFreeSheaf.pullback k).obj L
    (schemeMapsTrans Ltmp f c c' hc).hom ≫
        ((FiniteLocallyFreeSheaf.pullbackComp c' k).hom.app L) =
      (FiniteLocallyFreeSheaf.pullback f).map
          ((FiniteLocallyFreeSheaf.pullbackComp c k).hom.app L) ≫
        (schemeMapsTrans L f (c ≫ k) (c' ≫ k) hck).hom := by
  intro hck Ltmp
  rw [schemeMapsTrans_eq, schemeMapsTrans_eq]
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  have hmain := finiteLocallyFree_pullbackComp_congr_assoc
    (f := f) (h := c) (k := k) (c := c') hc
    (d := c ≫ k) (hd := rfl) (e := c' ≫ k) (he := rfl) L
  simp only [Category.assoc] at hmain
  simp only [finiteLocallyFreePullbackCongr_eq_eqToIso, eqToIso_refl, Iso.refl_hom,
    Category.comp_id] at hmain
  exact hmain.symm

/-- Pulling back the scheme-map module along a composite `c ≫ k` agrees with pulling the sheaf
back first along `k` and then along `c`. -/
theorem stackFiniteLocallyFree_ofSchemeMaps_comp_iso {Z : StackInGroupoids.{u}}
    {B0 B : Scheme.{u}} (k : B ⟶ B0) (L : FiniteLocallyFreeSheaf B0)
    (c : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y')
    (hck : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      f.base ≫ (c y ≫ k) = c y' ≫ k) :
    Nonempty
      ((stackFiniteLocallyFree_ofSchemeMaps ((FiniteLocallyFreeSheaf.pullback k).obj L) c hc).carrier ≅
        (stackFiniteLocallyFree_ofSchemeMaps L (fun y => c y ≫ k) hck).carrier) := by
  classical
  let Ltmp := (FiniteLocallyFreeSheaf.pullback k).obj L
  let obj₁ := fun y : Z.toSchPseudofunctor.CoGrothendieck =>
    (FiniteLocallyFreeSheaf.pullback (c y)).obj Ltmp
  let obj₂ := fun y : Z.toSchPseudofunctor.CoGrothendieck =>
    (FiniteLocallyFreeSheaf.pullback (c y ≫ k)).obj L
  let trans₁ := fun {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) =>
    schemeMapsTrans Ltmp f.base (c y) (c y') (hc f)
  let trans₂ := fun {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) =>
    schemeMapsTrans L f.base (c y ≫ k) (c y' ≫ k) (hck f)
  let id₁ := fun y => schemeMapsTrans_id Ltmp (c y) (hc (𝟙 y))
  let comp₁ := fun {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck}
      (f : y'' ⟶ y') (g : y' ⟶ y) =>
    schemeMapsTrans_comp Ltmp f.base g.base (c y) (c y') (c y'') (hc g) (hc f) (hc (f ≫ g))
  let id₂ := fun y => schemeMapsTrans_id L (c y ≫ k) (hck (𝟙 y))
  let comp₂ := fun {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck}
      (f : y'' ⟶ y') (g : y' ⟶ y) =>
    schemeMapsTrans_comp L f.base g.base (c y ≫ k) (c y' ≫ k) (c y'' ≫ k)
      (hck g) (hck f) (hck (f ≫ g))
  let φ := fun y => (FiniteLocallyFreeSheaf.pullbackComp (c y) k).app L
  have hφ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (trans₁ f).hom ≫ (φ y').hom =
        (FiniteLocallyFreeSheaf.pullback f.base).map (φ y).hom ≫ (trans₂ f).hom := by
    intro y' y f
    exact schemeMapsTrans_pullback_comp_natural k L f.base (c y) (c y') (hc f)
  obtain ⟨iso⟩ := ofTrans_carrier_iso obj₁ obj₂ trans₁ trans₂ id₁ comp₁ id₂ comp₂ φ hφ
  refine ⟨?_⟩
  simpa only [stackFiniteLocallyFree_ofSchemeMaps_eq_ofTrans] using iso

end HodgeAtoms.Stack

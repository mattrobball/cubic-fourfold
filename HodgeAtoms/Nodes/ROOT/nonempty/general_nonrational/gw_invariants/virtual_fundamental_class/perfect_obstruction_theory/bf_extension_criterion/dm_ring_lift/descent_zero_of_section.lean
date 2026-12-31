module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.retraction_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa

/-!
# Squares that factor through the target have zero cotangent comparison
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  (show IsDeligneMumford (schemeStack T) from
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Two isomorphisms between the same two morphisms from a stack to a scheme are equal. -/
private theorem iso_to_scheme_unique {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    {f k : X.toSchPseudofunctor ⟶ Rep T} (a b : f ≅ k) : a = b := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro t
  ext x
  exact Discrete.hom_eq (X := ((f.app t).toFunctor.obj x).down)
    (Y := ((k.app t).toFunctor.obj x).down)

/-- The morphism of stacks given by the identity of a scheme is the identity. -/
private theorem schemeStackMap_id (T : Scheme.{u}) :
    (schemeStackMap (𝟙 T) : Rep T ⟶ Rep T) = 𝟙 (Rep T) :=
  strongTrans_eq_of_pt (P := yoneda.obj T) (fun _ _ => rfl)

/-- The cotangent object of the identity of a scheme is zero, for every presentation. -/
theorem isZero_cotangentObject_id (T : Scheme.{u})
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T)
      (schemeStackMap (𝟙 T)))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing (schemeStack T)))] :
    IsZero (B.cotangentObject (SchemeDM T) (SchemeDM T).isAlgebraicStack) := by
  let s : Rep T ⟶ Rep T := schemeStackMap (𝟙 T)
  let hTa := (SchemeDM T).isAlgebraicStack
  let c : 𝟙 (Rep T) ≫ s ≅ s ≫ 𝟙 (Rep T) := (λ_ s).trans (ρ_ s).symm
  let β : 𝟙 (Rep T) ≅ s ≫ 𝟙 (Rep T) := ((ρ_ s) ≪≫ eqToIso (schemeStackMap_id T)).symm
  have h0 := relativeDmCotangentDescent_retraction_val_eq_zero hTa (𝟙 T) (𝟙 T)
    (Category.comp_id _) s (𝟙 (Rep T)) (c ≪≫ Bicategory.whiskerLeftIso s β) B B
  have h1 := (relativeDmCotangent_pasting (SchemeDM T) (SchemeDM T) (SchemeDM T) hTa hTa hTa
    (f := s) (f' := s) (f'' := s) (𝟙 (Rep T)) (𝟙 (Rep T)) (𝟙 (Rep T)) (𝟙 (Rep T)) c c B B B).1
  have h2 := relativeDmCotangentDescent_val_congr_bottom (𝟙 (Rep T)) (𝟙 (Rep T)) c B B
    (SchemeDM T) (SchemeDM T) hTa hTa (β := β) rfl
  have h3 : (dmDerivedPullbackIdentityIso (schemeStack T) (SchemeDM T)).hom.app
      (B.cotangentObject (SchemeDM T) hTa) = 0 := h1.symm.trans (h2.trans h0)
  have h4 := (dmDerivedPullbackIdentityIso (schemeStack T) (SchemeDM T)).inv_hom_id_app
    (B.cotangentObject (SchemeDM T) hTa)
  rw [h3, comp_zero] at h4
  exact (IsZero.iff_id_eq_zero _).2 h4.symm

/-- Let `q : Y ⟶ T'` be a morphism from a Deligne-Mumford stack to a scheme and `i : T ⟶ T'` a
morphism of schemes. If a square from `i` to `q` over the identity of `T'` factors through a section
`y` of `q`, its comparison of relative cotangent complexes is zero. -/
@[blueprint "relative_cotangent_descent_zero_of_section"]
theorem relativeDmCotangentDescent_val_eq_zero_of_section
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y) {T T' : Scheme.{u}} (i : T ⟶ T')
    (q : Y.toSchPseudofunctor ⟶ Rep T') (t : Rep T ⟶ Y.toSchPseudofunctor)
    (e : t ≫ q ≅ schemeStackMap i ≫ 𝟙 (Rep T'))
    (y : Rep T' ⟶ Y.toSchPseudofunctor) (a : t ≅ schemeStackMap i ≫ y) (b : y ≫ q ≅ 𝟙 (Rep T'))
    (C : RelativeDmCotangentPresentation (X := Y) (S := schemeStack T') q)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing Y))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing (schemeStack T)))] :
    (RelativeDmCotangentDescent (X := Y) (S := schemeStack T') (X' := schemeStack T)
      (S' := schemeStack T') hY (SchemeDM T) (SchemeDM T').isAlgebraicStack
      (SchemeDM T').isAlgebraicStack q (schemeStackMap i) t (𝟙 (Rep T')) e C B).val = 0 := by
  let s : Rep T' ⟶ Rep T' := schemeStackMap (𝟙 T')
  let k : Rep T ⟶ Rep T' := schemeStackMap i
  let hTa := (SchemeDM T').isAlgebraicStack
  let I : RelativeDmCotangentPresentation (X := schemeStack T') (S := schemeStack T') s :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM T') hTa hTa.nonempty_smoothAtlas.some
  have hI : IsZero (I.cotangentObject (SchemeDM T') hTa) := isZero_cotangentObject_id T' I
  let eu : y ≫ q ≅ s ≫ 𝟙 (Rep T') :=
    b ≪≫ ((ρ_ s) ≪≫ eqToIso (schemeStackMap_id T')).symm
  let ev : k ≫ s ≅ k ≫ 𝟙 (Rep T') :=
    Bicategory.whiskerLeftIso k (eqToIso (schemeStackMap_id T'))
  have hw := (relativeDmCotangent_pasting hY (SchemeDM T') (SchemeDM T) hTa hTa hTa
    (f := q) (f' := s) (f'' := k) y (𝟙 (Rep T')) k (𝟙 (Rep T')) eu ev C I B).2.1
  dsimp only at hw
  have hu : (RelativeDmCotangentDescent (X := Y) (S := schemeStack T') (X' := schemeStack T')
      (S' := schemeStack T') hY (SchemeDM T') hTa hTa q s y (𝟙 (Rep T')) eu C I).val = 0 :=
    hI.eq_of_tgt _ _
  have : (dmStackDerivedPullback k (SchemeDM T') (SchemeDM T)).PreservesZeroMorphisms := by
    obtain ⟨⟨hc, ht⟩, _⟩ := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
      (structureSheafCommRing (Rep T')) (structureSheafCommRing (Rep T))
      (inducedEtaleRingedToposMorphism k (SchemeDM T') (SchemeDM T))
    rw [dmStackDerivedPullback_eq]
    let : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback
        (structureSheafCommRing (Rep T')) (structureSheafCommRing (Rep T))
        (inducedEtaleRingedToposMorphism k (SchemeDM T') (SchemeDM T))).CommShift ℤ := hc
    have : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback
        (structureSheafCommRing (Rep T')) (structureSheafCommRing (Rep T))
        (inducedEtaleRingedToposMorphism k (SchemeDM T') (SchemeDM T))).IsTriangulated := ht
    infer_instance
  rw [hu, Functor.map_zero, zero_comp, comp_zero] at hw
  have hb := (relativeDmCotangentDescent_val_congr_bottom _ _ _ C B
    hY (SchemeDM T) hTa hTa (β := λ_ (𝟙 (Rep T'))) rfl).symm.trans hw
  have hl := fun e' => relativeDmCotangentDescent_val_congr_left (e' := e') t (𝟙 (Rep T')) e C B
    hY (SchemeDM T) hTa hTa (α := a) (iso_to_scheme_unique (X := schemeStack T) _ _)
  have h5 := (congrArg (fun z => (dmEtaleDerivedTwoMorphism hY (SchemeDM T) a).hom.app _ ≫ z)
    hb).trans comp_zero
  exact (hl _).symm.trans h5

/-- For any compatible presentation of the identity map of a scheme the descended cotangent complex is zero. -/
theorem isZero_identityPresentation (T : Scheme.{u})
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T)
      (schemeStackMap (𝟙 T)))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing (schemeStack T)))] :
    IsZero (B.cotangentObject (SchemeDM T) (SchemeDM T).isAlgebraicStack) :=
  isZero_cotangentObject_id T B

end HodgeAtoms.Stack

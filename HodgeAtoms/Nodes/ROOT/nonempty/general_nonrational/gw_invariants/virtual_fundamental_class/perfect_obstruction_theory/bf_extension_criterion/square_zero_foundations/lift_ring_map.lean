module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_cell_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.section_square_ring_map

/-!
# The ring map of a lift

A lift of a point `t` of a stack `W` over `T` to a thickening `T'` gives a map from the pullback of the
structure sheaf of `W` to that of `T'`. For a square from `T ⟶ T'` to a morphism `δ` with a retraction `a`
which gives this lift, it is the base ring map of the square on the section given by `a`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option hygiene false in
set_option quotPrecheck false in
local notation "SetSheaf" X:max =>
  sheafCompose (etaleTopology (StackInGroupoids.toSchPseudofunctor X)) (forget CommRingCat.{u + 1})

/-- For a square of Deligne-Mumford stacks and a retraction `a` of `δ`, the base ring map of the square on
the section given by `a` is determined by the composite of the square with `a`. -/
private theorem squareRingMap_of_retraction
    {W D T T' : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (hD : IsDeligneMumford D)
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
    (t : T.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (i : T.toSchPseudofunctor ⟶ T'.toSchPseudofunctor)
    (s : T'.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (θ : t ≫ δ ≅ i ≫ s)
    (M : T'.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (m : s ≫ a ≅ M) (ρ : t ≅ i ≫ M)
    (H : Pseudofunctor.StrongTrans.associator t δ a ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
          Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
        Pseudofunctor.StrongTrans.associator i s a ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i m) :
    (SetSheaf T).map ((ringedInverseImage (inducedEtaleRingedToposMorphism t hW hT).geometric).map
          (dmEtaleStructureSection hW hD δ a w) ≫
        (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism δ hD hW)
          (inducedEtaleRingedToposMorphism i hT' hT) (inducedEtaleRingedToposMorphism s hD hT')
          (inducedEtaleRingedToposMorphism t hW hT)
          (RingedToposMorphism.Iso.trans
            (ringedToposIsoSymm (etaleRingedToposCompositionIso δ t hD hW hT))
            (RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso hD hT θ)
              (etaleRingedToposCompositionIso s i hD hT' hT)))).1) =
      ((etaleRingedToposTwoCellIso hW hT ρ).toGeometricIso.alpha ≪≫
          (etaleRingedToposCompositionIso M i hW hT' hT).toGeometricIso.alpha).hom.app
        ((SetSheaf W).obj (structureSheafCommRing W.toSchPseudofunctor)) ≫
        (inducedEtaleRingedToposMorphism i hT' hT).geometric.L.map
          ((SetSheaf T').map (inducedEtaleRingedToposMorphism M hW hT').structureMap) := by
  rw [dmEtaleStructureSection_eq,
    etaleCell_of_retraction_of_square hW hD hT hT' δ a w t i s θ M m ρ H]
  exact squareBaseRingMap_of_section (inducedEtaleRingedToposMorphism a hW hD)
    (inducedEtaleRingedToposMorphism δ hD hW) _ (inducedEtaleRingedToposMorphism t hW hT)
    (inducedEtaleRingedToposMorphism i hT' hT) (inducedEtaleRingedToposMorphism s hD hT') _
    (inducedEtaleRingedToposMorphism M hW hT')
    ((ringedToposIsoSymm (etaleRingedToposCompositionIso a s hW hD hT')).trans
      (etaleRingedToposTwoCellIso hW hT' m))

/-- Let `(m, n)` be a square between two morphisms `δ₁`, `δ₂` with retractions `a₁`, `a₂` which
commutes with the retractions. Then the ring maps of the square carry the section given by `a₁` to the
section given by `a₂`. -/
theorem squareRingMap_comp_section
    {W₁ D₁ W₂ D₂ : StackInGroupoids.{u}} (hW₁ : IsDeligneMumford W₁) (hD₁ : IsDeligneMumford D₁)
    (hW₂ : IsDeligneMumford W₂) (hD₂ : IsDeligneMumford D₂)
    (δ₁ : W₁.toSchPseudofunctor ⟶ D₁.toSchPseudofunctor)
    (a₁ : D₁.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor) (w₁ : δ₁ ≫ a₁ ≅ 𝟙 W₁.toSchPseudofunctor)
    (δ₂ : W₂.toSchPseudofunctor ⟶ D₂.toSchPseudofunctor)
    (a₂ : D₂.toSchPseudofunctor ⟶ W₂.toSchPseudofunctor) (w₂ : δ₂ ≫ a₂ ≅ 𝟙 W₂.toSchPseudofunctor)
    (m : W₂.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor)
    (n : D₂.toSchPseudofunctor ⟶ D₁.toSchPseudofunctor) (θ : m ≫ δ₁ ≅ δ₂ ≫ n)
    (c : n ≫ a₁ ≅ a₂ ≫ m)
    (H : Pseudofunctor.StrongTrans.associator m δ₁ a₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) m w₁ ≪≫
          Pseudofunctor.StrongTrans.rightUnitor m ≪≫
            ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) w₂.symm m ≪≫
                Pseudofunctor.StrongTrans.associator δ₂ a₂ m) =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a₁ ≪≫
        Pseudofunctor.StrongTrans.associator δ₂ n a₁ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) δ₂ c) :
    (ringedInverseImage (inducedEtaleRingedToposMorphism m hW₁ hW₂).geometric).map
          (dmEtaleStructureSection hW₁ hD₁ δ₁ a₁ w₁) ≫
        (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism δ₁ hD₁ hW₁)
          (inducedEtaleRingedToposMorphism δ₂ hD₂ hW₂) (inducedEtaleRingedToposMorphism n hD₁ hD₂)
          (inducedEtaleRingedToposMorphism m hW₁ hW₂)
          (RingedToposMorphism.Iso.trans
            (ringedToposIsoSymm (etaleRingedToposCompositionIso δ₁ m hD₁ hW₁ hW₂))
            (RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso hD₁ hW₂ θ)
              (etaleRingedToposCompositionIso n δ₂ hD₁ hD₂ hW₂)))).1 =
      (inducedEtaleRingedToposMorphism m hW₁ hW₂).structureMap ≫
        dmEtaleStructureSection hW₂ hD₂ δ₂ a₂ w₂ := by
  apply (SetSheaf W₂).map_injective
  refine (squareRingMap_of_retraction hW₁ hD₁ hW₂ hD₂ δ₁ a₁ w₁ m δ₂ n θ (a₂ ≫ m) c _ H).trans ?_
  rw [dmEtaleStructureSection_eq, etaleCell_of_retraction_comp hW₁ hW₂ hD₂ δ₂ a₂ w₂ m]
  exact (comp_structureSheafSection_underlying (inducedEtaleRingedToposMorphism m hW₁ hW₂)
    (inducedEtaleRingedToposMorphism a₂ hW₂ hD₂) (inducedEtaleRingedToposMorphism δ₂ hD₂ hW₂) _
    (inducedEtaleRingedToposMorphism (a₂ ≫ m) hW₁ hD₂)
    (ringedToposIsoSymm (etaleRingedToposCompositionIso m a₂ hW₁ hW₂ hD₂))).symm

/-- Let the value of `t` at the universal point of `T` be identified by `r` with the restriction of an
object `P` over `T'`. There is one map of sheaves from the pullback of the structure sheaf of `W` to that
of `T'` which, for every square from `T ⟶ T'` to a morphism `δ` and every retraction `a` of `δ` whose value
on the square is `P`, is the base ring map of the square on the section given by `a`. -/
@[blueprint "square_zero_lift_ring_map"]
theorem exists_liftRingMap {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W)
    {T T' : Scheme.{u}} (i : T ⟶ T') (t : Rep T ⟶ W.toSchPseudofunctor) (P : Fibre W T')
    (r : (restrict W i).obj P ≅ TestPoint t T) :
    ∃ R : (SetSheaf (schemeStack T)).obj
          ((ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).obj
            (structureSheafCommRing W.toSchPseudofunctor)) ⟶
        (SetSheaf (schemeStack T)).obj ((ringedInverseImage (inducedEtaleRingedToposMorphism
          (schemeStackMap i) (SchemeDM T') (SchemeDM T)).geometric).obj
            (structureSheafCommRing (Rep T'))),
      ∀ {D : StackInGroupoids.{u}} (hD : IsDeligneMumford D)
        (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
        (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
        (m₀ : (component a T').obj (TestPoint s T') ≅ P),
        (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
            (a.naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict W i).map m₀.hom ≫ r.hom =
          (w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) →
        (SetSheaf (schemeStack T)).map
            ((ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).map
                (dmEtaleStructureSection hW hD δ a w) ≫
              (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism δ hD hW)
                (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T))
                (inducedEtaleRingedToposMorphism s hD (SchemeDM T'))
                (inducedEtaleRingedToposMorphism t hW (SchemeDM T))
                (RingedToposMorphism.Iso.trans
                  (ringedToposIsoSymm (etaleRingedToposCompositionIso δ t hD hW (SchemeDM T)))
                  (RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso hD (SchemeDM T) θ)
                    (etaleRingedToposCompositionIso s (schemeStackMap i) hD (SchemeDM T')
                      (SchemeDM T))))).1) = R := by
  obtain ⟨M, ρ, h⟩ := exists_liftCell i t P r
  refine ⟨((etaleRingedToposTwoCellIso hW (SchemeDM T) ρ).toGeometricIso.alpha ≪≫
          (etaleRingedToposCompositionIso M (schemeStackMap i) hW (SchemeDM T')
            (SchemeDM T)).toGeometricIso.alpha).hom.app
        ((SetSheaf W).obj (structureSheafCommRing W.toSchPseudofunctor)) ≫
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).geometric.L.map
          ((SetSheaf (schemeStack T')).map
            (inducedEtaleRingedToposMorphism M hW (SchemeDM T')).structureMap),
    fun {D} hD δ a w s θ m₀ hc => ?_⟩
  obtain ⟨m, H⟩ := h δ a w s θ m₀ hc
  exact squareRingMap_of_retraction hW hD (SchemeDM T) (SchemeDM T') δ a w t (schemeStackMap i) s θ
    M m ρ H

/-- Let `M` be a morphism from `T'` and `ρ : t ≅ i ≫ M` a 2-cell. For the value of `M` on the universal point
of `T'`, with an identification `r` of its restriction with the value of `t`, the map of `exists_liftRingMap` is
the one given by `ρ` and the pullback of functions along `M`. -/
theorem exists_liftRingMap_of_cell {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W)
    {T T' : Scheme.{u}} (i : T ⟶ T') (t : Rep T ⟶ W.toSchPseudofunctor)
    (M : Rep T' ⟶ W.toSchPseudofunctor) (ρ : t ≅ schemeStackMap i ≫ M) :
    ∃ r : (restrict W i).obj (TestPoint M T') ≅ TestPoint t T,
      ∀ {D : StackInGroupoids.{u}} (hD : IsDeligneMumford D)
        (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
        (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
        (m₀ : (component a T').obj (TestPoint s T') ≅ TestPoint M T'),
        (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
            (a.naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict W i).map m₀.hom ≫ r.hom =
          (w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) →
        (SetSheaf (schemeStack T)).map
            ((ringedInverseImage (inducedEtaleRingedToposMorphism t hW (SchemeDM T)).geometric).map
                (dmEtaleStructureSection hW hD δ a w) ≫
              (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism δ hD hW)
                (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T))
                (inducedEtaleRingedToposMorphism s hD (SchemeDM T'))
                (inducedEtaleRingedToposMorphism t hW (SchemeDM T))
                (RingedToposMorphism.Iso.trans
                  (ringedToposIsoSymm (etaleRingedToposCompositionIso δ t hD hW (SchemeDM T)))
                  (RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso hD (SchemeDM T) θ)
                    (etaleRingedToposCompositionIso s (schemeStackMap i) hD (SchemeDM T')
                      (SchemeDM T))))).1) =
        ((etaleRingedToposTwoCellIso hW (SchemeDM T) ρ).toGeometricIso.alpha ≪≫
            (etaleRingedToposCompositionIso M (schemeStackMap i) hW (SchemeDM T')
              (SchemeDM T)).toGeometricIso.alpha).hom.app
          ((SetSheaf W).obj (structureSheafCommRing W.toSchPseudofunctor)) ≫
          (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).geometric.L.map
            ((SetSheaf (schemeStack T')).map
              (inducedEtaleRingedToposMorphism M hW (SchemeDM T')).structureMap) := by
  obtain ⟨r, h⟩ := exists_liftPoint_of_cell i t M ρ
  refine ⟨r, fun {D} hD δ a w s θ m₀ hc => ?_⟩
  obtain ⟨m, H⟩ := h δ a w s θ m₀ hc
  exact squareRingMap_of_retraction hW hD (SchemeDM T) (SchemeDM T') δ a w t (schemeStackMap i) s θ
    M m ρ H

end HodgeAtoms.Stack

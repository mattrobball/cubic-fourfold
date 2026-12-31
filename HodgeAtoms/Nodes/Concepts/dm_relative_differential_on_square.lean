module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_differential_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u w

/-- For a commuting square of sheaves of rings over a morphism of ringed topoi there is exactly one
map from the relative differentials to the direct image of the relative differentials which takes
the differential of a function to the differential of its pullback. -/
private theorem existsUnique_differential_of_square {C D : Type w} [SmallCategory C]
    [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ') :
    ∃! t : (sheafDifferentialPair φ).1 ⟶
        (Sheaf.moduleDirectImage g).obj (sheafDifferentialPair φ').1,
      ∀ (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (b : B.obj.obj (op V)),
        evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj (sheafDifferentialPair φ').1)
            g.geometric p (t.val.app (op V) ((sheafDifferentialPair φ).2.d b)) =
          (sheafDifferentialPair φ').2.d
            (cotangentPulledBackRingSections g.geometric g.structureMap p b) := by
  obtain ⟨t, -, ht⟩ := exists_ringedToposCotangentDifferential φ φ' g a comm
  refine ⟨t, ht, fun t' ht' => ?_⟩
  apply (sheafDifferentialPair_universal φ _).injective
  apply PresheafOfModulesOfCommRing.Derivation.ext
  funext V
  apply AddMonoidHom.ext
  intro b
  simp only [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
  exact evaluateDirectImageSection_ext g.geometric
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj (sheafDifferentialPair φ').1)
    fun U p => (ht' V.unop U p b).trans (ht V.unop U p b).symm

/-- Every commuting square induces one map on relative Kähler sheaves with the
universal-derivation equation. The map need not be invertible. -/
@[blueprint "dm_relative_differential_on_square"]
theorem dmRelativeDifferentialOnSquare {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y) (f : StackInGroupoids.Hom X' X)
    (_cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y'.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (g.vcomp p) (p'.vcomp f)) :
    ∃! d, DmRelativeDifferentialOnSections hX hY hX' hY' p p' g d := by
  have e := (ringedToposIsoSymm
      (etaleRingedToposCompositionIso p g hX hY hY')).trans
    ((etaleRingedToposTwoCellIso hX hY' _cell).trans
      (etaleRingedToposCompositionIso f p' hX hX' hY'))
  have b := Sheaf.RingedToposMorphism.squareBaseRingMap _ _ _ _ e
  refine (existsUnique_differential_of_square _ _ (inducedEtaleRingedToposMorphism g hY hY')
    b.1 b.2).elim fun t ht hu => ?_
  refine ⟨((dmModulePullbackAdj g hY hY').homEquiv _ _).symm t, ?_, fun d hd => ?_⟩
  · refine (dmRelativeDifferentialOnSections_iff hX hY hX' hY' p p' g _).2 ?_
    rw [Equiv.apply_symm_apply]
    exact ht
  · exact (Equiv.eq_symm_apply _).2
      (hu _ ((dmRelativeDifferentialOnSections_iff hX hY hX' hY' p p' g d).1 hd))

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ringed_topos_cotangent_augmentation_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.factorization.api
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_compatibility

public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
set_option quotPrecheck false
local notation "EtR" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "EtD" X:arg => DerivedCategory (SheafOfModules.{1} (ringCatSheaf (EtR X)))
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The derived pullback square for the two unitors compares the two identity pullbacks. -/
theorem smoothIdentity_square {X U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtR X)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtR U)))]
    (i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (L : EtD X) :
    let f := inducedEtaleRingedToposMorphism i hX hU
    let g := inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU
    let h := inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX
    let top : RingedToposMorphism.Iso (f.comp g) (h.comp f) := (ringedToposIsoSymm (etaleRingedToposCompositionIso i (𝟙 U.toSchPseudofunctor) hX hU hU)).trans
      ((etaleRingedToposTwoCellIso (f := 𝟙 U.toSchPseudofunctor ≫ i) (g := i ≫ 𝟙 X.toSchPseudofunctor) hX hU ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i).trans (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) i).symm)).trans
        (etaleRingedToposCompositionIso (𝟙 X.toSchPseudofunctor) i hX hX hU))
    (ringedToposDerivedPullbackSquareIso f f h g top).hom.app L =
      (dmStackDerivedPullback i hX hU).map ((dmDerivedPullbackIdentityIso X hX).hom.app L) ≫
      (dmDerivedPullbackIdentityIso U hU).inv.app ((dmStackDerivedPullback i hX hU).obj L) := by
  dsimp only
  rw [← dmDerivedPullback_rightLeftUnit_app hX hU i L]
  let a := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i).trans
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) i).symm
  have he : (dmEtaleDerivedTwoMorphism hX hU (ρ_ i ≪≫ (λ_ i).symm)).hom.app L =
      (dmEtaleDerivedTwoMorphism hX hU a).inv.app L := by
    apply (cancel_epi ((dmEtaleDerivedTwoMorphism hX hU a).hom.app L)).mp
    rw [Iso.hom_inv_id_app, ← dmEtaleDerivedTwoMorphism_trans_app]
    change (dmEtaleDerivedTwoMorphism hX hU (a ≪≫ a.symm)).hom.app L = _
    rw [Iso.self_symm_id, dmEtaleDerivedTwoMorphism_refl_app]
  rw [he]
  dsimp only [a]
  have h0 := modulePullback_preserves_kflat_and_quasi_iso (EtR X) (EtR U)
    (inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor ≫ i) hX hU)
  let := h0.choose
  let := h0.choose_spec.2
  have h1 := modulePullback_preserves_kflat_and_quasi_iso (EtR X) (EtR U)
    (inducedEtaleRingedToposMorphism (i ≫ 𝟙 X.toSchPseudofunctor) hX hU)
  let := h1.choose
  let := h1.choose_spec.2
  simp only [ringedToposDerivedPullbackSquareIso_eq_factorization, dmDerivedPullbackCompIso_eq,
    dmEtaleDerivedTwoMorphism_eq, totalPullbackTwoMorphismComparison_trans, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, NatTrans.comp_app, Category.assoc]

  let f := inducedEtaleRingedToposMorphism i hX hU
  let g := inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU
  have hf := modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)
  let := hf.choose
  let := hf.choose_spec.2
  let e := etaleRingedToposCompositionIso i (𝟙 U.toSchPseudofunctor) hX hU hU
  have hh : totalPullbackTwoMorphismComparison (ringedToposIsoSymm e) =
      (totalPullbackTwoMorphismComparison e).symm :=
    Iso.ext (totalPullbackTwoMorphismComparison_symm e)
  rw [hh, Iso.symm_inv]

end HodgeAtoms.Stack.CotangentLocal

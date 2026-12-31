module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1.api
import TauCeti.CategoryTheory.Adjunction.Mates

public noncomputable section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- The standard slice projection has the normalized module comparison. -/
theorem sliceProjectionStd_normalized
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    : isNormalizedSliceRestriction R U (sliceProjectionStd R U)
      (eqToIso (sliceProjectionStd_geometric_L R U)) (sliceProjectionStd_modulePullbackIso R U) := by
  apply (isNormalizedSliceRestriction_iff R U _ _ _).mpr
  intro UR M
  have hm := sliceProjectionStd_modulePullbackIso_mate R U M
  let X := UR.obj M
  have gen : ∀ {A B C : Sheaf J (Type w)} (h : A = C) (k : B = C)
      (x : X ⟶ A) (y : X ⟶ B), HEq x y → x ≫ eqToHom h = y ≫ eqToHom k := by
    rintro _ _ _ rfl rfl x y h
    rw [eq_of_heq h]
  rw [Adjunction.homEquiv_unit (sliceProjectionStd R U).geometric.adj, eqToIso.hom, eqToHom_app, eqToIso.hom, eqToHom_app, eqToHom_map]
  exact gen _ _ _ _ hm

/-- Transport of normalized module comparisons by a ringed topos isomorphism. -/
theorem isNormalizedSliceRestriction_of_iso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (s : Sheaf.RingedToposMorphism R (R.over U))
    (t : Sheaf.RingedToposMorphism.Iso r s)
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (e' : s.geometric.L ≅ J.overPullback (Type w) U)
    (he : ∀ X, t.toGeometricIso.alpha.hom.app X ≫ e'.hom.app X = e.hom.app X)
    (ρ : Sheaf.modulePullback R (R.over U) s ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (hρ : isNormalizedSliceRestriction R U s e' ρ) :
    isNormalizedSliceRestriction R U r e (Sheaf.modulePullbackTwoIso t ≪≫ ρ) := by
  apply (isNormalizedSliceRestriction_iff R U r e _).mpr
  intro UR M
  let g := t.toGeometricIso
  let US := SheafOfModules.toSheaf (ringCatSheaf (R.over U)) ⋙
    sheafCompose (J.over U) (forget AddCommGrpCat.{w})
  let N : SheafOfModules.{w} (ringCatSheaf (R.over U)) := (SheafOfModules.overFunctor (ringCatSheaf R) U).obj M
  let X := UR.obj M
  let b : (Sheaf.modulePullback R (R.over U) s).obj M ⟶ N := ρ.hom.app M
  let m := (Sheaf.modulePullbackDirectImageAdjunction R (R.over U) s).homEquiv M N b
  have hmate : (Sheaf.modulePullbackDirectImageAdjunction R (R.over U) r).homEquiv M N
      ((Sheaf.modulePullbackTwoIso t).hom.app M ≫ b) =
      m ≫ (Sheaf.moduleDirectImageTwoIso t).hom.app N := by
    rw [Sheaf.modulePullbackTwoIso_def]
    let a₁ := Sheaf.modulePullbackDirectImageAdjunction R (R.over U) s
    let a₂ := Sheaf.modulePullbackDirectImageAdjunction R (R.over U) r
    have hh := Adjunction.homEquiv_conjugateEquiv a₁ a₂
      ((conjugateEquiv a₁ a₂).symm (Sheaf.moduleDirectImageTwoIso t).hom) b
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm
  have htwo : UR.map ((Sheaf.moduleDirectImageTwoIso t).hom.app N) =
      (eqToIso (Sheaf.moduleDirectImage_comp_underlying s)).hom.app N ≫
        g.beta.inv.app (US.obj N) ≫
        (eqToIso (Sheaf.moduleDirectImage_comp_underlying r)).inv.app N := by
    ext V x
    rfl
  let a := e'.hom.app X
  have ha : g.alpha.hom.app X ≫ a = e.hom.app X := he X
  have hs : UR.map m ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying s)).hom.app N =
      s.geometric.adj.unit.app X ≫ s.geometric.R.map a := by
    exact (isNormalizedSliceRestriction_iff R U _ _ _ |>.mp
      hρ) M
  have hu := congrArg (fun η => η.app X) g.unit_compat
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj] at hu
  rw [Iso.trans_hom, NatTrans.comp_app, hmate,
    UR.map_comp, htwo, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app]
  change UR.map m ≫ _ ≫ g.beta.inv.app ((J.overPullback (Type w) U).obj X) ≫
      𝟙 (r.geometric.R.obj ((J.overPullback (Type w) U).obj X)) = _
  rw [Category.comp_id, ← Category.assoc, hs]
  rw [Category.assoc, g.beta.inv.naturality, ← hu, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp, ha]
  rfl

/-- The comparison induced by the standard projection is normalized by
the given identification of inverse images on sheaves of sets. -/
theorem sliceProj_modulePullbackIso_normalized
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (e : r.geometric.L ≅ J.overPullback (Type w) U)
    (hStruct : (underlyingInverseImageIdentification r.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map r.structureMap =
      e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) :
    isNormalizedSliceRestriction R U r e (sliceProj_modulePullbackIso R U r e hStruct) := by
  rw [sliceProj_modulePullbackIso_def]
  refine isNormalizedSliceRestriction_of_iso R U r _ _ e _ ?_ _ (sliceProjectionStd_normalized R U)
  intro X
  let hL := sliceProjectionStd_geometric_L R U
  change (e.hom.app X ≫ (eqToIso hL).inv.app X) ≫ (eqToIso hL).hom.app X = _
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end HodgeAtoms.Stack

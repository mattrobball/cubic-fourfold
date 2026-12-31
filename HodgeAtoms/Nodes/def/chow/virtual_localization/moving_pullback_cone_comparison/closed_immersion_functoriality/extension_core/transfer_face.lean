module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cotangentIdentityBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringMapTransfers
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CotangentLocal
universe w

attribute [local irreducible] ringedInverseImage
attribute [local implicit_reducible] RingedToposMorphism.id
set_option cleanup.letToHave false in
/-- The derived cotangent map commutes with isomorphisms of the base rings
on both sites. This applies to the middle and last faces of the transfer cube. -/
theorem coneSpecialization_transferFace
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} {A' P' S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (s : A ⟶ R) (s' : A' ⟶ S) (r : P ⟶ R) (r' : P' ⟶ S)
    (k : A ≅ P) (k' : A' ≅ P') (hk : k.hom ≫ r = s) (hk' : k'.hom ≫ r' = s')
    (p : RingedToposMorphism R S)
    (a : (ringedInverseImage p.geometric).obj A ⟶ A')
    (b : (ringedInverseImage p.geometric).obj P ⟶ P')
    (ha : (ringedInverseImage p.geometric).map s ≫ p.structureMap = a ≫ s')
    (hb : (ringedInverseImage p.geometric).map r ≫ p.structureMap = b ≫ r')
    (e : (ringedInverseImage p.geometric).map k.hom ≫ b = a ≫ k'.hom) :
    letI := (modulePullback_preserves_kflat_and_quasi_iso R S p).choose
    (ringedToposTotalLeftPullback R S p).map (cotangentTowerBaseChangeIso s r k hk).hom ≫
        ringedToposCotangentMap r r' p b hb =
      (ringedToposPullbackCochainComparison R S p).app (cotangentCochainComplexOfSheafMap s) ≫
        DerivedCategory.Q.map (cotangentTransferComplexMap s s' p a ha) ≫
          (cotangentTowerBaseChangeIso s' r' k' hk').hom := by
  let i := RingedToposMorphism.id R
  let σ : RingedToposMorphism.Iso p (i.comp p) :=
    ⟨RingedToposMorphism.geometricIsoFromInverseImage (f := p.geometric)
      (g := GeometricMorphism.comp (GeometricMorphism.id J) p.geometric)
      (Functor.leftUnitor p.geometric.L).symm, (ringMapSquareUnit p.geometric p.structureMap).1.symm⟩
  let T := ringedToposTotalLeftPullback R S p
  let j := RingedToposMorphism.inverseImageIdentityComparison J
  let u := j.hom.app A ≫ k.hom
  let v := j.hom.app A ≫ 𝟙 A
  let c := (ringedInverseImage p.geometric).map k.hom ≫ b
  have hc : (ringedInverseImage p.geometric).map s ≫ p.structureMap = c ≫ r' := by
    unfold c
    rw [ha,e,Category.assoc,hk']
  have hu : (ringedInverseImage i.geometric).map s ≫ i.structureMap = u ≫ r := by
    unfold u
    rw [Category.assoc,hk]
    exact j.hom.naturality s
  have hv : (ringedInverseImage i.geometric).map s ≫ i.structureMap = v ≫ s := by
    unfold v
    erw [Category.comp_id]
    exact j.hom.naturality s
  have h₁ := ringedToposCotangentMap_paste (σP := σ) (a₁ := u) (a₂ := b)
    (aComp := c) (by
      dsimp only [u,c,j]
      rw [Functor.map_comp,Category.assoc]
      exact (ringMapSquareUnit p.geometric ((ringedInverseImage p.geometric).map k.hom ≫ b)).1)
    hu hb hc
  have h₂ := ringedToposCotangentMap_paste (σP := σ) (a₁ := v) (a₂ := c)
    (aComp := c) (by
      unfold v
      erw [Category.comp_id]
      exact (ringMapSquareUnit p.geometric c).1) hv hc hc
  have h := (cancel_epi _).mp (h₁.symm.trans h₂)
  have hpost := ringedToposCotangentMap_postcomp s s' r' p a k'.hom c ha hk' hc e.symm
  have hk₁ := towerIdentityChange_realization s r k.hom hk hu
  have hk₂ := towerIdentityChange_realization s s (𝟙 A) (Category.id_comp s) hv
  dsimp only at hk₁ hk₂
  rw [cotangentIdentityChange_self] at hk₂
  erw [towerBaseChangeIso_hom,towerBaseChangeIso_hom,← Category.assoc,
    ← ringedToposCotangentMap_eq_transferMap,hpost,hk₁,T.map_comp,Category.assoc,h,
    ← Category.assoc,← T.map_comp,← hk₂,T.map_id,Category.id_comp]
end HodgeAtoms.Stack

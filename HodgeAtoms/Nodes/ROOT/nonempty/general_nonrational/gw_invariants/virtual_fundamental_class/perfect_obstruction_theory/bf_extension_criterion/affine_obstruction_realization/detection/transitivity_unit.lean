module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_comparison_iso
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangleGeneral
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NaiveCotangentConeMapInvertible

public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf
open scoped CategoryTheory.Triangulated
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Transitivity with the given project map as first arrow, for an invertible
comparison of base rings. -/
theorem affineObstruction_transitivity_unit
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [IsIso a]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] :
    ∃ (y : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ') ⟶
            (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentComplex.{w,w,w} K g.structureMap))
      (z : (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf B'))).obj (cotangentComplex.{w,w,w} K g.structureMap) ⟶
        ((ringedToposTotalLeftPullback B B' g).obj
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} φ)))⟦(1 : ℤ)⟧),
      Triangle.mk (ringedToposCotangentMap φ φ' g a comm) y z ∈ distTriang _ := by
  let : HasDerivedCategory.{w} (targetModules.{w,w,w} K B') :=
    inferInstanceAs (HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B')))
  let t := inv a ≫ (ringedInverseImage g.geometric).map φ
  have ht : (ringedInverseImage g.geometric).map φ ≫ 𝟙 _ = a ≫ t := by
    simp only [t, Category.comp_id, IsIso.hom_inv_id_assoc]
  have he : φ' = t ≫ g.structureMap := by
    simp only [t, Category.assoc, comm, IsIso.inv_hom_id_assoc]
  subst φ'
  obtain ⟨j, v, hv⟩ := affineObstruction_transfer_triangle φ g a t ht
  let Q := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf B'))
  let k := (ringedToposPullbackCochainComparison B B' g).app
    (cotangentCochainComplexOfSheafMap.{w} φ)
  have hk : IsIso k := isIso_pullbackCochainComparison_cotangent φ g
  let i := asIso k ≪≫ Q.mapIso j
  let b := towerCotangentBaseChange.{w,w,w} K t g.structureMap
  have hm : ringedToposCotangentMap φ (t ≫ g.structureMap) g a comm =
      i.hom ≫ Q.map b ≫ (Q.mapIso v).inv := by
    rw [ringedToposCotangentMap_eq_transferMap]
    change k ≫ Q.map _ = (k ≫ Q.map j.hom) ≫ Q.map b ≫ Q.map v.inv
    have hh : Q.map (cotangentTransferComplexMap φ (t ≫ g.structureMap) g a comm) ≫ Q.map v.hom =
        Q.map j.hom ≫ Q.map b := by
      rw [← Q.map_comp, ← Q.map_comp]
      exact congrArg Q.map hv
    apply (cancel_mono (Q.map v.hom)).mp
    simp only [Category.assoc, hh, ← Q.map_comp v.inv, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  obtain ⟨δ, hδ⟩ := exists_distTriang_towerCotangent.{w,w,w,w} K t g.structureMap
  rw [hm]
  exact ⟨_, _, Stacks.NaiveCotangentConeInvertible.distTriang_mk_of_iso _ hδ i
    (Q.mapIso v) (Iso.refl _)⟩

end HodgeAtoms.Stack

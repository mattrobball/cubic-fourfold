module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_expand
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_face
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_translation
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- On the test stack, the differential evaluated at the fixed point
is a right inverse of the linearization at the same point. -/
theorem bigJFixed_translation_inverse {M U Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hQ : IsDeligneMumford Q)
    {p a : St U ⟶ St M} {j : St M ⟶ St U} {k : St M ⟶ St M}
    {r : St Q ⟶ St M}
    (ep : j ≫ p ≅ 𝟙 _) (ea : j ≫ a ≅ k) (b : r ≫ k ≅ r)
    (K : DerivedCategory (DifferentialStackModules M))
    (d : (dmStackDerivedPullback p hM hU).obj K ⟶ (dmStackDerivedPullback a hM hU).obj K)
    (D : (dmStackDerivedPullback k hM hM).obj K ⟶ K)
    (hd : (dmStackDerivedPullback j hU hM).map d ≫
      (dmEtaleDerivedTriangleComparison a j k ea hU hM hM).hom.app K ≫ D =
      (dmEtaleDerivedTriangleComparison p j (Pseudofunctor.StrongTrans.id (St M)) ep hU hM hM).hom.app K ≫
      (dmDerivedPullbackIdentityIso M hM).hom.app K) :
    let s := r.vcomp j
    let c := (α_ r j p) ≪≫ whiskerLeftIso r ep ≪≫ (ρ_ r)
    let e := (α_ r j a) ≪≫ whiskerLeftIso r ea ≪≫ b
    let u := (dmEtaleDerivedTriangleComparison p s r c hU hM hQ).inv.app K ≫
      (dmStackDerivedPullback s hU hQ).map d ≫
      (dmEtaleDerivedTriangleComparison a s r e hU hM hQ).hom.app K
    let v := (dmEtaleDerivedTriangleComparison k r r b hM hM hQ).inv.app K ≫
      (dmStackDerivedPullback r hM hQ).map D
    u ≫ v = 𝟙 _ := by
  intro s c e u v
  let H := dmStackDerivedPullback r hM hQ
  let I := Pseudofunctor.StrongTrans.id (St M)
  have hi : (dmEtaleDerivedTriangleComparison I r r (ρ_ r) hM hM hQ).hom.app K =
      H.map ((dmDerivedPullbackIdentityIso M hM).hom.app K) := by
    unfold I
    rw [dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    erw [dmEtaleDerivedPullbackRightUnit hM hQ r]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
    erw [Iso.inv_hom_id_app_assoc,Category.comp_id]
  have hp := bigJFixed_triangle_expand hM hU hM hQ p j r I r ep (ρ_ r) K
  have ha := bigJFixed_triangle_expand hM hU hM hQ a j r k r ea b K
  rw [hi] at hp
  unfold u v
  apply (cancel_epi ((dmEtaleDerivedTriangleComparison p s r c hU hM hQ).hom.app K)).mp
  rw [← Category.assoc,Iso.hom_inv_id_app_assoc,Category.comp_id]
  unfold s e c
  rw [hp,ha]
  simp only [Category.assoc,Iso.hom_inv_id_app_assoc]
  have hn := (dmDerivedPullbackCompIso j r hU hM hQ).hom.naturality d
  simp only [Functor.comp_map] at hn
  erw [← Category.assoc, hn, Category.assoc, ← H.map_comp _ D, ← H.map_comp, hd, H.map_comp]

end HodgeAtoms.Stack

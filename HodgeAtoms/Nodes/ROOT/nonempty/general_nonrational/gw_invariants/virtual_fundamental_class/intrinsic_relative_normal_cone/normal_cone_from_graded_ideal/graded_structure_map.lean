module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.graded_presheaf
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

open AlgebraicGeometry CategoryTheory Limits Polynomial

section
variable {P : Scheme.{u}}

/-- The functor from the affine Zariski site of `P` to the induced category of affine opens,
lifting the inclusion of affine opens into all opens. The graded structure map and the
coequifibered assertion about it are both naturally transformations over this site. -/
noncomputable def affineZariskiSiteToInducedOpens :
    P.AffineZariskiSite ⥤ CategoryTheory.InducedCategory P.Opens
      (fun W : P.affineOpens => (W : P.Opens)) where
  obj W := W
  map f := CategoryTheory.InducedCategory.homMk
    ((Scheme.AffineZariskiSite.toOpensFunctor P).map f)
  map_id := by
    intro W
    apply CategoryTheory.InducedCategory.hom_ext
    apply Subsingleton.elim
  map_comp := by
    intro W V Z f g
    apply CategoryTheory.InducedCategory.hom_ext
    apply Subsingleton.elim

/-- The structure map `𝒪_P(W) → gr_{I(W)}(𝒪_P(W))`, sending a section to its degree zero class. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.graded_structure_map"]
noncomputable def gradedStructureMap (I : P.IdealSheafData) :
  (inducedFunctor (fun W : P.affineOpens => (W : P.Opens))).op ⋙
    P.presheaf ⟶ gradedPresheaf I where
  app W := CommRingCat.ofHom
    (algebraMap Γ(P, (⟨W.unop.1, W.unop.2⟩ : P.affineOpens).1)
      (I.ideal ⟨W.unop.1, W.unop.2⟩).AssociatedGraded)
  naturality {W V} f := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact (Ideal.AssociatedGraded.map_algebraMap _ _ x).symm


end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
public section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

set_option backward.isDefEq.respectTransparency false in
/-- Cancel a common first ringed factor with invertible structure map: an
invertible ringed 2-morphism between the composites, agreeing on inverse
images with a given invertible geometric 2-morphism of the second factors,
descends to an invertible ringed 2-morphism of the second factors. -/
theorem markedRingedCancel {D E : Type (u+1)} [SmallCategory D] [SmallCategory E]
    {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}} {T : Sheaf H CommRingCat.{u+1}}
    (r : RingedToposMorphism R S) [IsIso r.structureMap]
    (f g : RingedToposMorphism S T) (a : RingedToposMorphism.Iso (r.comp f) (r.comp g))
    (e : GeometricMorphism.Iso f.geometric g.geometric)
    (he : ∀ X, e.alpha.hom.app (r.geometric.L.obj X) = a.toGeometricIso.alpha.hom.app X) :
    ∃ b : RingedToposMorphism.Iso f g, b.toGeometricIso = e := by
  have hgeo : ∀ t : GeometricMorphism.Iso (r.comp f).geometric (r.comp g).geometric,
      t = RingedToposMorphism.geometricIsoFromInverseImage t.alpha := by
    intro t
    cases t with
    | mk a₁ b₁ hu hc =>
      have hb : b₁ = conjugateIsoEquiv (r.comp f).geometric.adj (r.comp g).geometric.adj
          a₁.symm :=
        Sheaf.geometricIso_beta_eq_conjugate (GeometricMorphism.Iso.mk a₁ b₁ hu hc)
      subst hb
      rfl
  have halpha : a.toGeometricIso.alpha =
      Functor.isoWhiskerLeft r.geometric.L e.alpha := by
    apply CategoryTheory.Iso.ext
    apply NatTrans.ext
    funext X
    simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
    exact (he X).symm
  have ha : a.toGeometricIso = RingedToposMorphism.geometricIsoFromInverseImage
      (Functor.isoWhiskerLeft r.geometric.L e.alpha) := by
    rw [hgeo a.toGeometricIso, halpha]
  have hac := a.structureMap_compat
  rw [ha, RingedToposMorphism.comp_structureMap r f,
    RingedToposMorphism.comp_structureMap r g] at hac
  have hw := RingedToposMorphism.inverseImageCompositionComparison_whiskerLeft
    (f := r.geometric) e R
  have hnat := (RingedToposMorphism.inverseImageTwoMorphismComparison e).hom.naturality
    r.structureMap
  refine ⟨⟨e, ?_⟩, rfl⟩
  apply (cancel_epi ((RingedToposMorphism.inverseImageCompositionComparison
    r.geometric f.geometric).hom.app R ≫
    (ringedInverseImage f.geometric).map r.structureMap)).mp
  simp only [Category.assoc]
  calc (RingedToposMorphism.inverseImageCompositionComparison r.geometric
        f.geometric).hom.app R ≫
        (ringedInverseImage f.geometric).map r.structureMap ≫
        (RingedToposMorphism.inverseImageTwoMorphismComparison e).hom.app S ≫
        g.structureMap
      = (RingedToposMorphism.inverseImageCompositionComparison r.geometric
          f.geometric).hom.app R ≫
          (RingedToposMorphism.inverseImageTwoMorphismComparison e).hom.app
            ((ringedInverseImage r.geometric).obj R) ≫
          (ringedInverseImage g.geometric).map r.structureMap ≫
          g.structureMap := by
        rw [← Category.assoc ((ringedInverseImage f.geometric).map r.structureMap)
          ((RingedToposMorphism.inverseImageTwoMorphismComparison e).hom.app S)
          g.structureMap, hnat,
          Category.assoc
            ((RingedToposMorphism.inverseImageTwoMorphismComparison e).hom.app
              ((ringedInverseImage r.geometric).obj R))
            ((ringedInverseImage g.geometric).map r.structureMap) g.structureMap]
    _ = (RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            (f := GeometricMorphism.comp r.geometric f.geometric)
            (g := GeometricMorphism.comp r.geometric g.geometric)
            (Functor.isoWhiskerLeft r.geometric.L e.alpha))).hom.app R ≫
          (RingedToposMorphism.inverseImageCompositionComparison r.geometric
            g.geometric).hom.app R ≫
          (ringedInverseImage g.geometric).map r.structureMap ≫
          g.structureMap := by
        rw [← Category.assoc
          ((RingedToposMorphism.inverseImageCompositionComparison r.geometric
            f.geometric).hom.app R)
          ((RingedToposMorphism.inverseImageTwoMorphismComparison e).hom.app
            ((ringedInverseImage r.geometric).obj R))
          ((ringedInverseImage g.geometric).map r.structureMap ≫ g.structureMap),
          ← hw,
          Category.assoc
            ((RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                (f := GeometricMorphism.comp r.geometric f.geometric)
                (g := GeometricMorphism.comp r.geometric g.geometric)
                (Functor.isoWhiskerLeft r.geometric.L e.alpha))).hom.app R)
            ((RingedToposMorphism.inverseImageCompositionComparison r.geometric
              g.geometric).hom.app R)
            ((ringedInverseImage g.geometric).map r.structureMap ≫ g.structureMap)]
    _ = (RingedToposMorphism.inverseImageCompositionComparison r.geometric
          f.geometric).hom.app R ≫
          (ringedInverseImage f.geometric).map r.structureMap ≫
          f.structureMap := hac

end HodgeAtoms.Stack

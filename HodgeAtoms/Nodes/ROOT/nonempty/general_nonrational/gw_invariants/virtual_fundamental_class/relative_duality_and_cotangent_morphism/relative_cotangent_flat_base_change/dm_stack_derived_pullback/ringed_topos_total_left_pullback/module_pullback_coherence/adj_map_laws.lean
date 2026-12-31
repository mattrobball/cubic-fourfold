module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_identity_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

section DirectImageCoherence

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- Underlying sheaf-of-sets laws for the adjoint structure maps of the identity,
composite, and 2-isomorphic ringed-topos morphisms. -/
theorem ringedDirectImage_adjMap_laws :
    (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        (R : Sheaf J CommRingCat.{w}),
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction (GeometricMorphism.id J)).homEquiv
          R R (RingedToposMorphism.id R).structureMap) =
        𝟙 ((sheafCompose J (forget CommRingCat.{w})).obj R)) ∧
    (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {T : Sheaf H CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T),
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction
          (RingedToposMorphism.comp f g).geometric).homEquiv R T
          (RingedToposMorphism.comp f g).structureMap) =
        (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
            f.structureMap) ≫
          f.geometric.R.map ((sheafCompose K (forget CommRingCat.{w})).map
            ((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv S T
              g.structureMap))) ∧
    (∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
        {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        {f f' : RingedToposMorphism R S} (t : RingedToposMorphism.Iso f f'),
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap) ≫
          t.toGeometricIso.beta.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj S) =
        (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
            f'.structureMap)) := by
  have hUnderInvId : ∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w}),
      (RingedToposMorphism.underlyingInverseImageIdentification f).hom.app R =
        𝟙 (f.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R)) := by
    intro _ _ _ _ J K f R
    apply InducedCategory.hom_ext; ext V x
    dsimp [RingedToposMorphism.underlyingInverseImageIdentification,
      sheafCommRingEquivCommRingObj]
    rfl
  have hUnderDirId : ∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      (f : GeometricMorphism J K) (S : Sheaf K CommRingCat.{w}),
      (RingedToposMorphism.underlyingDirectImageIdentification f).inv.app S =
        𝟙 (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) := by
    intro _ _ _ _ J K f S
    apply InducedCategory.hom_ext; ext V x
    dsimp [RingedToposMorphism.underlyingDirectImageIdentification,
      sheafCommRingEquivCommRingObj]
    rfl
  have hRingAdjUnder : ∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
      (f : GeometricMorphism J K) (h : (ringedInverseImage f).obj R ⟶ S),
      (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv R S h) =
        f.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R)
          ((sheafCompose K (forget CommRingCat.{w})).obj S)
          ((sheafCompose K (forget CommRingCat.{w})).map h) := by
    intro _ _ _ _ J K R S f h
    have hag := (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement f R S).1 h
    rw [hUnderDirId f S, hUnderInvId f R] at hag
    erw [Category.comp_id, Category.id_comp] at hag
    exact hag
  have hInvIdUnder : ∀ {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
      (R : Sheaf J CommRingCat.{w}),
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.inverseImageIdentityComparison J).hom.app R) =
        𝟙 ((sheafCompose J (forget CommRingCat.{w})).obj R) := by
    intro _ _ J R
    apply InducedCategory.hom_ext; ext V x
    rw [RingedToposMorphism.inverseImageIdentityComparison_def]
    dsimp [sheafCommRingEquivCommRingObj, finiteProductCommRingObjectTransport]
    rfl
  have hInvCompUnder : ∀ {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
      (f : GeometricMorphism J K) (g : GeometricMorphism K H)
      (R : Sheaf J CommRingCat.{w}),
      (sheafCompose H (forget CommRingCat.{w})).map
        ((RingedToposMorphism.inverseImageCompositionComparison f g).hom.app R) =
        𝟙 (g.L.obj (f.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R))) := by
    intro _ _ _ _ _ _ J K H f g R
    have hmapid : g.L.map (𝟙 (f.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R))) =
        𝟙 (g.L.obj (f.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R))) :=
      g.L.map_id _
    apply InducedCategory.hom_ext; ext V x
    change (g.L.map (𝟙 (f.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R)))).hom.app V x = x
    rw [hmapid]; rfl
  have hInvTwoUnder : ∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D}
      {f f' : GeometricMorphism J K} (t : GeometricMorphism.Iso f f')
      (R : Sheaf J CommRingCat.{w}),
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app R) =
        t.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) := by
    intro _ _ _ _ J K f f' t R
    apply InducedCategory.hom_ext; ext V x
    dsimp [RingedToposMorphism.inverseImageTwoMorphismComparison,
      sheafCommRingEquivCommRingObj, finiteProductCommRingObjectTransport]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro C _ J R
    rw [hRingAdjUnder (GeometricMorphism.id J) (RingedToposMorphism.id R).structureMap]
    change (GeometricMorphism.id J).adj.homEquiv _ _
      ((sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.inverseImageIdentityComparison J).hom.app R)) = _
    rw [hInvIdUnder R]
    rfl
  · intro C _ J D _ K B _ H R S T f g
    dsimp only [RingedToposMorphism.comp]
    erw [hRingAdjUnder (GeometricMorphism.comp f.geometric g.geometric)
      ((RingedToposMorphism.inverseImageCompositionComparison f.geometric g.geometric).hom.app R ≫
        (ringedInverseImage g.geometric).map f.structureMap ≫ g.structureMap)]
    rw [hRingAdjUnder f.geometric f.structureMap, hRingAdjUnder g.geometric g.structureMap]
    change (f.geometric.adj.comp g.geometric.adj).homEquiv _ _
      ((sheafCompose H (forget CommRingCat.{w})).map
        ((RingedToposMorphism.inverseImageCompositionComparison f.geometric g.geometric).hom.app R ≫
          (ringedInverseImage g.geometric).map f.structureMap ≫ g.structureMap)) = _
    rw [(sheafCompose H (forget CommRingCat.{w})).map_comp,
      (sheafCompose H (forget CommRingCat.{w})).map_comp,
      hInvCompUnder f.geometric g.geometric R]
    erw [Category.id_comp]
    have hnat : (sheafCompose H (forget CommRingCat.{w})).map
          ((ringedInverseImage g.geometric).map f.structureMap) =
        g.geometric.L.map ((sheafCompose K (forget CommRingCat.{w})).map f.structureMap) := by
      apply InducedCategory.hom_ext; ext V x; rfl
    rw [hnat, Adjunction.comp_homEquiv]
    change (f.geometric.adj.homEquiv _ _) ((g.geometric.adj.homEquiv _ _)
        (g.geometric.L.map ((sheafCompose K (forget CommRingCat.{w})).map f.structureMap) ≫
          (sheafCompose H (forget CommRingCat.{w})).map g.structureMap)) = _
    erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    rfl
  · intro C _ J D _ K R S f f' t
    rw [hRingAdjUnder f.geometric f.structureMap, hRingAdjUnder f'.geometric f'.structureMap]
    let RR := (sheafCompose J (forget CommRingCat.{w})).obj R
    let SS := (sheafCompose K (forget CommRingCat.{w})).obj S
    have hstr : t.toGeometricIso.alpha.hom.app RR ≫
          (sheafCompose K (forget CommRingCat.{w})).map f'.structureMap =
        (sheafCompose K (forget CommRingCat.{w})).map f.structureMap := by
      have hm := congrArg (sheafCompose K (forget CommRingCat.{w})).map t.structureMap_compat
      rw [(sheafCompose K (forget CommRingCat.{w})).map_comp, hInvTwoUnder t.toGeometricIso R] at hm
      exact hm
    have hmap : f.geometric.R.map (t.toGeometricIso.alpha.hom.app RR ≫
          (sheafCompose K (forget CommRingCat.{w})).map f'.structureMap) =
        f.geometric.R.map (t.toGeometricIso.alpha.hom.app RR) ≫
          f.geometric.R.map ((sheafCompose K (forget CommRingCat.{w})).map f'.structureMap) :=
      f.geometric.R.map_comp _ _
    have hu : f.geometric.adj.unit.app RR ≫
          f.geometric.R.map (t.toGeometricIso.alpha.hom.app RR) ≫
            t.toGeometricIso.beta.hom.app (f'.geometric.L.obj RR) =
        f'.geometric.adj.unit.app RR :=
      congr_arg (fun η => η.app RR) t.toGeometricIso.unit_compat
    have hbn : f.geometric.R.map ((sheafCompose K (forget CommRingCat.{w})).map f'.structureMap) ≫
          t.toGeometricIso.beta.hom.app SS =
        t.toGeometricIso.beta.hom.app (f'.geometric.L.obj RR) ≫
          f'.geometric.R.map ((sheafCompose K (forget CommRingCat.{w})).map f'.structureMap) :=
      t.toGeometricIso.beta.hom.naturality ((sheafCompose K (forget CommRingCat.{w})).map f'.structureMap)
    calc f.geometric.adj.homEquiv RR SS
            ((sheafCompose K (forget CommRingCat.{w})).map f.structureMap) ≫
          t.toGeometricIso.beta.hom.app SS
        = (f.geometric.adj.unit.app RR ≫
            f.geometric.R.map (t.toGeometricIso.alpha.hom.app RR ≫
              (sheafCompose K (forget CommRingCat.{w})).map f'.structureMap)) ≫
          t.toGeometricIso.beta.hom.app SS := by
          rw [← hstr, Adjunction.homEquiv_unit]
      _ = (f.geometric.adj.unit.app RR ≫
            f.geometric.R.map (t.toGeometricIso.alpha.hom.app RR) ≫
              t.toGeometricIso.beta.hom.app (f'.geometric.L.obj RR)) ≫
          f'.geometric.R.map ((sheafCompose K (forget CommRingCat.{w})).map f'.structureMap) := by
          rw [hmap, Category.assoc, Category.assoc]
          erw [hbn]
          rw [← Category.assoc, ← Category.assoc, Category.assoc (f.geometric.adj.unit.app RR)]
      _ = f'.geometric.adj.unit.app RR ≫
          f'.geometric.R.map ((sheafCompose K (forget CommRingCat.{w})).map f'.structureMap) := by
          rw [hu]
      _ = f'.geometric.adj.homEquiv RR SS
            ((sheafCompose K (forget CommRingCat.{w})).map f'.structureMap) :=
          (Adjunction.homEquiv_unit ..).symm

end DirectImageCoherence

end CategoryTheory.Sheaf

end

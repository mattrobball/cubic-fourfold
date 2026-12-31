module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_mem_range
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u w

namespace HodgeAtoms.Stack

/-- The ring map attached to a point of an inverse image commutes with restriction of the point. -/
theorem dmPulledRing_restrict {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (a : (Sheaf.ringedInverseImage g).obj A ⟶ A') {V : C} {U U' : D} (k : U' ⟶ U)
    (q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (x : A.obj.obj (op V)) :
    A'.obj.map k.op (cotangentPulledBackRingSections g a q x) =
      cotangentPulledBackRingSections g a
        ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map k.op q) x := by
  rw [← evaluateDirectImageSection_ring g a, ← evaluateDirectImageSection_ring g a]
  exact (evaluateDirectImageSection_point_map g
    ((sheafCompose K (forget CommRingCat.{w})).obj A') k q _).symm

/-- The ring map attached to a point of an inverse image is compatible with a morphism of the
representing objects. -/
theorem dmPulledRing_map {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (a : (Sheaf.ringedInverseImage g).obj A ⟶ A') {V V' : C} (v : V' ⟶ V) {U : D}
    (q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U))
    (x : A.obj.obj (op V)) :
    cotangentPulledBackRingSections g a
        ((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U) q) x =
      cotangentPulledBackRingSections g a q (A.obj.map v.op x) := by
  rw [← evaluateDirectImageSection_ring g a, ← evaluateDirectImageSection_ring g a]
  refine (evaluateDirectImageSection_section_map g
    ((sheafCompose K (forget CommRingCat.{w})).obj A') v q _).symm.trans ?_
  exact congrArg (evaluateDirectImageSection
    (F := (sheafCompose K (forget CommRingCat.{w})).obj A') g q)
    (ConcreteCategory.congr_hom
      (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ a).hom.naturality
        v.op) x).symm

variable {X Y Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Y' Y)

/-- The pulled-back universal differential `a^*(d b)` of a function `b` on an étale object
`V` of `Y`, at a point `a` of the inverse image of `V`. -/
def dmPulledDifferential (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
    (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
      ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U))
    (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)) :
    ((dmModulePullback g hY hY').obj
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.obj (op U) :=
  evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf _ ⋙
      sheafCompose (etaleTopology Y'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
      ((dmModulePullback g hY hY').obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))
    (inducedEtaleRingedToposMorphism g hY hY').geometric a
    (((dmModulePullbackAdj g hY hY').unit.app
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.app
      (op V)
      ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b))

theorem dmPulledDifferential_def (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (a) (b) :
    dmPulledDifferential hX hY hY' p g V U a b =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf _ ⋙
          sheafCompose (etaleTopology Y'.toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback g hY hY').obj
            (sheafDifferentialPair
              (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))
        (inducedEtaleRingedToposMorphism g hY hY').geometric a
        (((dmModulePullbackAdj g hY hY').unit.app
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.app
          (op V)
          ((sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b)) := by
  rfl

theorem dmPulledDifferential_add (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (a) (b c) :
    dmPulledDifferential hX hY hY' p g V U a (b + c) =
      dmPulledDifferential hX hY hY' p g V U a b +
        dmPulledDifferential hX hY hY' p g V U a c := by
  rw [dmPulledDifferential_def, dmPulledDifferential_def, dmPulledDifferential_def,
    map_add, map_add]
  exact (evaluateDirectImageSection_linear (inducedEtaleRingedToposMorphism g hY hY')
    ((dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1) a).1 _ _

theorem dmPulledDifferential_mul (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (a)
    (b c : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)) :
    dmPulledDifferential hX hY hY' p g V U a (b * c) =
      (show (ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)).obj.obj (op U) from
        cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hY hY').geometric
          (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) •
        dmPulledDifferential hX hY hY' p g V U a c +
      (show (ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)).obj.obj (op U) from
        cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism g hY hY').geometric
          (inducedEtaleRingedToposMorphism g hY hY').structureMap a c) •
        dmPulledDifferential hX hY hY' p g V U a b := by
  rw [dmPulledDifferential_def, dmPulledDifferential_def, dmPulledDifferential_def]
  erw [(sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d_mul,
    map_add, map_smul, map_smul]
  have h := evaluateDirectImageSection_linear (inducedEtaleRingedToposMorphism g hY hY')
    ((dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1) a
  refine (h.1 _ _).trans ?_
  exact congrArg₂ (· + ·) (h.2 _ _) (h.2 _ _)

theorem dmPulledDifferential_restrict (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {U U' : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor} (k : U' ⟶ U) (a) (b) :
    ((dmModulePullback g hY hY').obj
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.map k.op
        (dmPulledDifferential hX hY hY' p g V U a b) =
      dmPulledDifferential hX hY hY' p g V U'
        (((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V))).obj.map k.op a) b := by
  rw [dmPulledDifferential_def, dmPulledDifferential_def]
  exact (evaluateDirectImageSection_point_map
    (inducedEtaleRingedToposMorphism g hY hY').geometric
    ((SheafOfModules.toSheaf _ ⋙
      sheafCompose (etaleTopology Y'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
      ((dmModulePullback g hY hY').obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))
    k a _).symm

theorem dmPulledDifferential_map {V V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (v : V' ⟶ V) (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (a) (b) :
    dmPulledDifferential hX hY hY' p g V U
        (((inducedEtaleRingedToposMorphism g hY hY').geometric.L.map
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
            (yoneda.map v))).hom.app (op U) a) b =
      dmPulledDifferential hX hY hY' p g V' U a
        ((structureSheafCommRing Y.toSchPseudofunctor).obj.map v.op b) := by
  rw [dmPulledDifferential_def, dmPulledDifferential_def]
  refine (evaluateDirectImageSection_section_map
    (inducedEtaleRingedToposMorphism g hY hY').geometric _ v a _).symm.trans ?_
  have h := (congrArg
    (((dmModulePullbackAdj g hY hY').unit.app
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.app
        (op V'))
    ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d_map
      v.op b)).trans
    (PresheafOfModules.naturality_apply
      ((dmModulePullbackAdj g hY hY').unit.app
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val
      v.op _)
  exact congrArg (evaluateDirectImageSection
    (inducedEtaleRingedToposMorphism g hY hY').geometric a) h.symm

theorem dmPulledDifferential_vanish (R : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (a)
    (sp : ((sectionPairFunctor p hX hY).obj R).obj.obj (op V))
    (s : globalFunctions R.V.obj) :
    dmPulledDifferential hX hY hY' p g V U a
      (((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op V)).hom
          (globalFunctionsMap sp.1.hom s)) = 0 := by
  have hd : (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d (X := op V)
      (((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op V)).hom
          (globalFunctionsMap sp.1.hom s)) = 0 := by
    obtain ⟨r, hr⟩ := structureSheafRingMap_mem_range_structureMap p hX hY R V
      (((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op R)).hom s) sp
    have h₁ := congrArg (fun m => m.hom.app (op V) sp)
      (structureSheafRingMap_toSheafify_app p hX hY R s)
    have h₂ := sectionwiseValue_hom_app_apply p hX hY R s (op V) sp
    have h₃ := hr.trans (h₁.trans h₂)
    erw [← h₃]
    exact (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d_app r
  have h0 : dmPulledDifferential hX hY hY' p g V U a 0 = 0 := by
    have h := dmPulledDifferential_add hX hY hY' p g V U a 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  have key : ∀ t : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V),
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d (X := op V) t = 0 →
        dmPulledDifferential hX hY hY' p g V U a t = 0 := by
    intro t ht
    rw [← map_zero ((sheafDifferentialPair
      (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d (X := op V))] at ht
    rw [dmPulledDifferential_def, ht, ← dmPulledDifferential_def]
    exact h0
  exact key _ hd

end HodgeAtoms.Stack

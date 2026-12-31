module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_pullback_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import StacksFrontier.AlgebraicGeometry.Spaces.ProperChartVanishingIdealBound

public section

open CategoryTheory CategoryTheory.Sheaf Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}

set_option backward.isDefEq.respectTransparency false

/-- The underlying mate of a morphism out of a pullback detects equality. -/
theorem modulePullbackMateOnTypes_injective (g : RingedToposMorphism R S)
    (M : SheafOfModules.{u+1} (ringCatSheaf R)) (N : SheafOfModules.{u+1} (ringCatSheaf S)) :
    Function.Injective (modulePullbackMateOnTypes g M N) := by
  intro a b h
  apply ((modulePullbackDirectImageAdjunction R S g).homEquiv M N).injective
  ext V m
  obtain ⟨V⟩ := V
  exact (modulePullbackMateOnTypes_homEquiv_section g M N a V m).symm.trans
    ((congrArg (fun z => z.hom.app (op V) m) h).trans
      (modulePullbackMateOnTypes_homEquiv_section g M N b V m))

/-- Morphisms from module pullback agree if they agree on all generalized point values. -/
theorem modulePullbackPointValue_ext (g : RingedToposMorphism R S)
    {M : SheafOfModules.{u+1} (ringCatSheaf R)} {N : SheafOfModules.{u+1} (ringCatSheaf S)}
    (a b : (modulePullback R S g).obj M ⟶ N)
    (h : ∀ (V : C) (W : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W))
      (m : M.val.obj (op V)), (a.val.app (op W)).hom (modulePullbackPointValue g M p m) =
        (b.val.app (op W)).hom (modulePullbackPointValue g M p m)) : a = b := by
  apply modulePullbackMateOnTypes_injective g M N
  ext V m
  apply evaluateDirectImageSection_ext g.geometric
  intro W p
  exact (modulePullbackPointValue_app g M N a p m).symm.trans
    ((h V.unop W p m).trans (modulePullbackPointValue_app g M N b p m))

/-- The range of a submodule of the inverse image ring is the structure kernel if
it vanishes on pulled-back generators and contains each vanishing ring point value. -/
theorem inverseImageIdeal_range_of_points (g : RingedToposMorphism R S)
    (I : SheafOfModules.{u+1} (ringCatSheaf R)) :
    let A := (ringedInverseImage g.geometric).obj R
    let v : RingedToposMorphism R A := ⟨g.geometric, 𝟙 A⟩
    ∀ (m : (modulePullback R A v).obj I ⟶ SheafOfModules.unit (ringCatSheaf A)), Mono m →
    (∀ (V : C) (W : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W))
      (x : I.val.obj (op V)), g.structureMap.hom.app (op W)
        (m.val.app (op W) (modulePullbackPointValue v I p x)) = 0) →
    (∀ (V : C) (W : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W))
      (x : R.obj.obj (op V)), cotangentPulledBackRingSections g.geometric g.structureMap p x = 0 →
        cotangentPulledBackRingSections g.geometric (𝟙 A) p x ∈ Set.range (m.val.app (op W))) →
    ∀ W, ∀ y : A.obj.obj (op W),
      g.structureMap.hom.app (op W) y = 0 ↔ y ∈ Set.range (m.val.app (op W)) := by
  intro A v m hm hzero hlift W y
  constructor
  · intro hy
    obtain ⟨T, hT, ht⟩ := (ringedInverseImage_sections_locally_pulledBack g.geometric R).1 W y
    refine Stacks.SheafOfModules.mem_range_of_locally m y T hT ?_
    intro W' f hf
    obtain ⟨V, p, x, hx⟩ := ht f hf
    change A.obj.map f.op y ∈ Set.range (m.val.app (op W'))
    rw [← hx]
    apply hlift V W' p x
    rw [(ringedInverseImage_sections_locally_pulledBack g.geometric R).2 g.structureMap p x, hx]
    change g.structureMap.hom.app (op W') (A.obj.map f.op y) = 0
    have hn := congrArg (fun t => t y) (g.structureMap.hom.naturality f.op)
    change g.structureMap.hom.app (op W') (A.obj.map f.op y) =
      S.obj.map f.op (g.structureMap.hom.app (op W) y) at hn
    rw [hn, hy, map_zero]
  · rintro ⟨s, rfl⟩
    let ψ := (sheafCompose K (forget₂ CommRingCat RingCat.{u+1})).map g.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u+1} K).inv.app (ringCatSheaf S)
    let t := SheafOfModules.unitToPushforwardObjUnit.{u+1} (F := 𝟭 D) ψ
    have ht : m ≫ t = 0 := by
      apply modulePullbackPointValue_ext v
      intro V U p x
      exact hzero V U p x
    exact congrArg (fun a => a.val.app (op W) s) ht

end HodgeAtoms.Stack

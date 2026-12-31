module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.point_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection.api
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- Compute the mate of a flat module comparison on represented opens.
Agreement on the flat tests determines the direct image section. -/
theorem markedMateEvaluation (M : SheafOfModules.{u+1} (ringCatSheaf S))
    (N : SheafOfModules.{u+1} (ringCatSheaf S'))
    (b : (modulePullback S S' g).obj M ⟶ N) :
    let T := (moduleDirectImage f).obj M
    let a := (modulePullbackCompIso f g).inv.app T ≫ (modulePullbackTwoIso e).hom.app T ≫
      (modulePullbackCompIso h f').hom.app T
    let ε := (modulePullbackDirectImageAdjunction R S f).counit.app M
    let ε' := (modulePullbackDirectImageAdjunction R' S' f').counit.app N
    ∀ (c : (modulePullback R R' h).obj T ⟶ (moduleDirectImage f').obj N),
      a ≫ (modulePullback R' S' f').map c ≫ ε' = (modulePullback S S' g).map ε ≫ b →
      ∀ {V : C} {W W₀ : D} {Y : C'} {Z : D'} (k : W₀ ⟶ W)
        (r : f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)) ≅
          (presheafToSheaf K (Type (u+1))).obj (yoneda.obj W))
        (s : f'.geometric.L.obj ((presheafToSheaf J' (Type (u+1))).obj (yoneda.obj Y)) ≅
          (presheafToSheaf K' (Type (u+1))).obj (yoneda.obj Z))
        (p : (g.geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj W₀))).obj.obj (op Z))
        (q : (h.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op Y))
        (_hu : Subsingleton (((h.comp f').geometric.L.obj
          ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op Z)))
        (x : T.val.obj (op V)) (y : ((moduleDirectImage f').obj N).val.obj (op Y)),
        b.val.app (op Z) (modulePullbackPointValue g M p
          (M.val.map k.op (chartFlatModuleSection R S f V W r M x))) =
          chartFlatModuleSection R' S' f' Y Z s N y →
        c.val.app (op Y) (modulePullbackPointValue h T q x) = y := by
  intro T a ε ε' c hc V W W₀ Y Z k r s p q hu x y hx
  let z := (f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.map k.op
    (r.inv.hom.app (op W) ((toSheafify K (yoneda.obj W)).app (op W) (𝟙 W)))
  let z' := s.inv.hom.app (op Z) ((toSheafify K' (yoneda.obj Z)).app (op Z) (𝟙 Z))
  let m := modulePullbackPointValue f T z x
  let n := modulePullbackPointValue h T q x
  let u := modulePullbackPointValue g _ p m
  have hh := markedPointPasting f f' h g e T z p q z' hu x
  have hf : ε.val.app (op W₀) m = M.val.map k.op (chartFlatModuleSection R S f V W r M x) :=
    markedCounitPoint f V W k r M x
  have hg : ε'.val.app (op Z) (modulePullbackPointValue f' _ z' (c.val.app (op Y) n)) =
      chartFlatModuleSection R' S' f' Y Z s N (c.val.app (op Y) n) := by
    have hz := markedCounitPoint f' Y Z (𝟙 Z) s N (c.val.app (op Y) n)
    dsimp only at hz
    rw [op_id, CategoryTheory.Functor.map_id, PresheafOfModules.map_id] at hz
    exact hz
  apply (chartFlatModuleSection_bijective R' S' f' Y Z s N).1
  refine hg.symm.trans (Eq.trans ?_ hx)
  refine Eq.trans ?_ (congrArg (fun t => b.val.app (op Z) (modulePullbackPointValue g M p t)) hf)
  refine Eq.trans ?_ (congrArg (b.val.app (op Z)) (modulePullbackPointValue_naturality g ε p m))
  refine Eq.trans ?_ (congrArg (fun t => t.val.app (op Z) u) hc)
  refine congrArg (ε'.val.app (op Z)) ?_
  refine (modulePullbackPointValue_naturality f' c z' n).symm.trans ?_
  exact congrArg (((modulePullback R' S' f').map c).val.app (op Z)) hh.symm

end HodgeAtoms.Stack

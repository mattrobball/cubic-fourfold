module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.extendChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.torsorTranslatedSlice
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack.CotangentLocal

variable {U V : Scheme.{0}} (h : V ⟶ U)

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_change_functor {A' C' : Over V} {A C : Over U}
    [GrpObj A'] [ModObj A' C'] [GrpObj A] [ModObj A C]
    [Smooth A.hom] [IsAffineHom A.hom] [IsAffineHom A'.hom]
    (a : (Over.map h).obj A' ⟶ A) (c : (Over.map h).obj C' ⟶ C)
    (hm : ∀ {W : Over V} (v w : W ⟶ A'),
      (Over.map h).map (v * w) ≫ a = ((Over.map h).map v ≫ a) * ((Over.map h).map w ≫ a))
    (he : ∀ {W : Over V} (v : W ⟶ A') (u : W ⟶ C'),
      (Over.map h).map (v • u) ≫ c = ((Over.map h).map v ≫ a) • ((Over.map h).map u ≫ c)) :
    ∃ P : (quotientSlice A' C').CoGrothendieck ⥤ (quotientSlice A C).CoGrothendieck,
      Nonempty (NormalQuotientPushforward h a.left c.left (𝟭 _) P) := by
  let F := Over.map h
  choose Y u hp hc hu using fun x : (quotientSlice A' C').CoGrothendieck =>
    quotientSlice_extend_change h x.fiber a c hm he
  let P (x : (quotientSlice A' C').CoGrothendieck) : (quotientSlice A C).CoGrothendieck :=
    ⟨F.obj x.base, Y x⟩
  have arrow {x y : (quotientSlice A' C').CoGrothendieck} (f : x ⟶ y) :
      ∃! g : P x ⟶ P y, g.base = F.map f.base ∧
        u x ≫ normalQuotientCarrierMap g = F.map (normalQuotientCarrierMap f) ≫ u y := by
    have : Flat (F.map x.fiber.π).left := x.fiber.isTorsor.isFlat
    have : Surjective (F.map x.fiber.π).left := x.fiber.isTorsor.isSurjective
    have : LocallyOfFinitePresentation (F.map x.fiber.π).left :=
      x.fiber.isTorsor.locallyOfFinitePresentation
    suffices ∃! g : P x ⟶ P y, 𝟙 (F.obj x.base) ≫ g.base = F.map f.base ∧
        u x ≫ normalQuotientCarrierMap g = F.map (normalQuotientCarrierMap f) ≫ u y by
      simpa only [Category.id_comp] using this
    refine coverTranslated_slice (F.map x.fiber.π) (P x) (P y) (𝟙 _) (F.map f.base)
      ⟨rfl, Category.comp_id _⟩ (u x) (F.map (normalQuotientCarrierMap f) ≫ u y) ?_ ?_ ?_ ?_
    · rw [Category.comp_id]
      exact hp x
    · dsimp only [P, F]
      rw [Category.assoc, hp, ← Functor.map_comp, (normalQuotientCarrierMap_laws f).1,
        Functor.map_comp]
    · dsimp only [P, F]
      rw [Category.assoc, hc, hc, ← Category.assoc, ← Functor.map_comp,
        (normalQuotientCarrierMap_laws f).2]
    · intro W i j e
      obtain ⟨Z,rfl,i,j,_,rfl,rfl,-,hij,-⟩ := overMap_three_tests h x.fiber.π W i j j e rfl
      obtain ⟨v,hv,-⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := A') x.fiber.π i j hij
      subst j
      simp only [eqToHom_refl, Category.id_comp]
      refine ⟨F.map v ≫ a, (hu x v i).symm, ?_⟩
      have hs : (v • i) ≫ normalQuotientCarrierMap f = v • (i ≫ normalQuotientCarrierMap f) :=
        quotientSlice_carrier_smul f v i
      dsimp only [F]
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hs]
      exact (hu y v _).symm
  choose m hm using fun {x y} (f : x ⟶ y) => (arrow f).exists
  have mid (x : (quotientSlice A' C').CoGrothendieck) : m (𝟙 x) = 𝟙 (P x) := by
    have hid {S : Scheme.{0}} {G B : Over S} [GrpObj G] [ModObj G B]
        (z : (quotientSlice G B).CoGrothendieck) : normalQuotientCarrierMap (𝟙 z) = 𝟙 _ :=
      congrArg QuotientStackHom.u ((QuotientStack.pullbackIdIso (G := G) (P := B) z.base).inv_hom_id_app z.fiber)
    apply (arrow (𝟙 x)).unique (hm _)
    exact ⟨rfl, by rw [hid, hid, F.map_id, Category.id_comp, Category.comp_id]⟩
  have mcomp {x y z : (quotientSlice A' C').CoGrothendieck} (f : x ⟶ y) (g : y ⟶ z) :
      m (f ≫ g) = m f ≫ m g := by
    apply (arrow (f ≫ g)).unique (hm _)
    constructor
    · change (m f).base ≫ (m g).base = F.map (f.base ≫ g.base)
      rw [(hm f).1, (hm g).1, F.map_comp]
    · rw [normalQuotientCarrierMap_comp, normalQuotientCarrierMap_comp, F.map_comp,
        ← Category.assoc, (hm f).2, Category.assoc, (hm g).2, Category.assoc]
  let R : (quotientSlice A' C').CoGrothendieck ⥤ (quotientSlice A C).CoGrothendieck :=
    { obj := P, map := fun f => m f, map_id := mid, map_comp := mcomp }
  refine ⟨R, ⟨{ unit := fun x => (u x).left
                overTest := fun _ => rfl
                overChart := fun _ => (Category.id_comp _).symm
                overProjection := ?_
                overCone := fun x => congrArg Over.Hom.left (hc x)
                equivariant := ?_
                naturality := ?_ }⟩⟩
  · intro x
    rw [eqToHom_refl, Category.comp_id]
    exact congrArg Over.Hom.left (hp x)
  · intro x T v e
    exact ⟨F.map v ≫ a, F.map e ≫ u x, rfl, rfl, congrArg Over.Hom.left (hu x v e)⟩
  · intro x y f
    exact congrArg Over.Hom.left (hm f).2.symm

end HodgeAtoms.Stack.CotangentLocal

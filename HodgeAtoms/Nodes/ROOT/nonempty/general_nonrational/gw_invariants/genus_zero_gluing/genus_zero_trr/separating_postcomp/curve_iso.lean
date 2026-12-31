module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "Fam(" Y "," n ")" =>
  Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x
/-- The identity of `W`, as an object of the stack of maps to `W`. -/
local notation "idt(" W "," r ")" =>
  (⟨⟨𝟙 W⟩⟩ : (StackOver.X (schemeOverStack (Over.mk r))).toSchPseudofunctor.obj ⟨op W⟩)


/-- An isomorphism of marked curves that commutes with a map of targets can be carried along isomorphisms of the two
families of maps. -/
theorem exists_curve_iso_of_families {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over) {n : ℕ}
    {D₀ D : Fam(Y,n)} {D₀' D' : Fam(A,n)} (u : D₀ ≅ D) (u' : D₀' ≅ D')
    (c₀ : D₀.fiber.of.obj.curve.total ≅ D₀'.fiber.of.obj.curve.total) (a₀ : D₀.base ≅ D₀'.base)
    (hc : c₀.hom ≫ D₀'.fiber.of.obj.curve.toBase = D₀.fiber.of.obj.curve.toBase ≫ a₀.hom.left)
    (hm : ∀ i, D₀.fiber.of.obj.curve.marking i ≫ c₀.hom = a₀.hom.left ≫ D₀'.fiber.of.obj.curve.marking i)
    (hv : c₀.hom ≫ D₀'.fiber.of.obj.map ≫ pullback.fst A.structureMap D₀'.base.hom =
      D₀.fiber.of.obj.map ≫ pullback.fst Y.structureMap D₀.base.hom ≫ j.left)
    {T : Scheme.{0}} (p : T ⟶ D₀.fiber.of.obj.curve.total) :
    ∃ (c : D.fiber.of.obj.curve.total ≅ D'.fiber.of.obj.curve.total) (a : D.base ≅ D'.base),
      a.hom.left = u.inv.base.left ≫ a₀.hom.left ≫ u'.hom.base.left ∧
      c.hom ≫ D'.fiber.of.obj.curve.toBase = D.fiber.of.obj.curve.toBase ≫ a.hom.left ∧
      (∀ i, D.fiber.of.obj.curve.marking i ≫ c.hom = a.hom.left ≫ D'.fiber.of.obj.curve.marking i) ∧
      c.hom ≫ D'.fiber.of.obj.map ≫ pullback.fst A.structureMap D'.base.hom =
        D.fiber.of.obj.map ≫ pullback.fst Y.structureMap D.base.hom ≫ j.left ∧
      (p ≫ markedMapCurveMap u.hom) ≫ c.hom = (p ≫ c₀.hom) ≫ markedMapCurveMap u'.hom := by
  have hu : markedMapCurveMap u.hom ≫ markedMapCurveMap u.inv = 𝟙 _ := by
    rw [← markedMapCurveMap_comp, u.hom_inv_id, markedMapCurveMap_id]
  have hu₂ : markedMapCurveMap u.inv ≫ markedMapCurveMap u.hom = 𝟙 _ := by
    rw [← markedMapCurveMap_comp, u.inv_hom_id, markedMapCurveMap_id]
  have hu' : markedMapCurveMap u'.hom ≫ markedMapCurveMap u'.inv = 𝟙 _ := by
    rw [← markedMapCurveMap_comp, u'.hom_inv_id, markedMapCurveMap_id]
  have hu₂' : markedMapCurveMap u'.inv ≫ markedMapCurveMap u'.hom = 𝟙 _ := by
    rw [← markedMapCurveMap_comp, u'.inv_hom_id, markedMapCurveMap_id]
  let b := (Pseudofunctor.CoGrothendieck.forget (markedMapSlicePseudofunctor Y.structureMap n)).mapIso u
  let b' := (Pseudofunctor.CoGrothendieck.forget (markedMapSlicePseudofunctor A.structureMap n)).mapIso u'
  obtain ⟨⟨⟨w₁⟩, -⟩, m₁, v₁⟩ := markedMapCurveMap_cartesian u.inv
  obtain ⟨⟨⟨w₂⟩, -⟩, m₂, v₂⟩ := markedMapCurveMap_cartesian u'.hom
  have ha : (b.symm ≪≫ a₀ ≪≫ b').hom.left = u.inv.base.left ≫ a₀.hom.left ≫ u'.hom.base.left := rfl
  refine ⟨(⟨_, _, hu, hu₂⟩ : D₀.fiber.of.obj.curve.total ≅ D.fiber.of.obj.curve.total).symm ≪≫ c₀ ≪≫ ⟨_, _, hu', hu₂'⟩,
    b.symm ≪≫ a₀ ≪≫ b', ha, ?_, fun i => ?_, ?_, ?_⟩
  · rw [ha]
    change (markedMapCurveMap u.inv ≫ c₀.hom ≫ markedMapCurveMap u'.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, w₂, ← Category.assoc c₀.hom, hc, Category.assoc, ← Category.assoc, w₁,
      Category.assoc]
  · rw [ha]
    change _ ≫ markedMapCurveMap u.inv ≫ c₀.hom ≫ markedMapCurveMap u'.hom = _
    rw [← Category.assoc, m₁, Category.assoc, ← Category.assoc (D₀.fiber.of.obj.curve.marking i), hm, Category.assoc,
      m₂, Category.assoc, Category.assoc]
  · change (markedMapCurveMap u.inv ≫ c₀.hom ≫ markedMapCurveMap u'.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, v₂, hv, ← Category.assoc D₀.fiber.of.obj.map, ← Category.assoc, v₁,
      Category.assoc]
  · change (p ≫ markedMapCurveMap u.hom) ≫ markedMapCurveMap u.inv ≫ c₀.hom ≫ markedMapCurveMap u'.hom = _
    rw [Category.assoc, ← Category.assoc (markedMapCurveMap u.hom), hu, Category.id_comp, Category.assoc]

/-- **Composition with a map of targets on points of the universal curves.** At every object the map of universal curves
given by composition with `j` comes from an isomorphism of marked curves that commutes with the maps to the targets and
carries the point of the first curve to the point of the second. -/
theorem IsCurvePostcomp.exists_curve_iso {Y A : SmoothProjectiveComplexVariety} {j : Y.over ⟶ A.over} {n : ℕ} {β : H₂(Y)}
    {d : H₂(A)} {hY : IsDeligneMumford M(Y,n,β).X} {hA : IsDeligneMumford M(A,n,d).X}
    {V : StableMapMarkedCotangentPresentation Y n β hY} {W : StableMapMarkedCotangentPresentation A n d hA}
    {b : StackInGroupoids.Hom V.U W.U} (h : IsCurvePostcomp j V W b)
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj] [(degreeStableMapProperty A n d).IsClosedUnderMapObj]
    (A₁ : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    (h₁ : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : V.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (V.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj
          (tautologicalCurvePoint Y n β (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(V.π,T,z), (show T ⟶ (stableMapCurve Y n β).obj at(T,m) from s) ≫
        (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A₁.point at(T,z)).1)
    (A₂ : SectionStack (stableMapCurve A n d) stableMapCurveBase stableMapCurve_isPullback
      (U := W.U.toSchPseudofunctor) W.π)
    (h₂ : ∀ (T : Scheme.{0}) (g : T ⟶ S₀) (ξ : (degreeStableMapProperty A n d).fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (s : T ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
      (z : W.U.toSchPseudofunctor.obj ⟨op T⟩),
      let m : M(A,n,d).X.toSchPseudofunctor.obj ⟨op T⟩ :=
        (inclFibre (F := (degreeStableMapProperty A n d).fullsubcategory) T g).obj ξ
      Nonempty ((ULiftHom.objUp.{1, 1} z : (W.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) ≅
        (W.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve A n d).1) T g).obj
          (tautologicalCurvePoint A n d (Over.mk g) (ULiftHom.objUp.{1, 1} ξ) s hs))) ↔
      ∃ θ : m ≅ val(W.π,T,z), (show T ⟶ (stableMapCurve A n d).obj at(T,m) from s) ≫
        (stableMapCurve A n d).map ((CoGrothendieck.ι _ T).map θ.hom) = (A₂.point at(T,z)).1)
    (T : Scheme.{0}) (z : V.U.toSchPseudofunctor.obj ⟨op T⟩) :
    let D := (stableMapFamily Y n β).obj at(T,val(V.π,T,z))
    let D' := (stableMapFamily A n d).obj at(T,val(W.π,T,val(b,T,z)))
    ∃ (c : D.fiber.of.obj.curve.total ≅ D'.fiber.of.obj.curve.total) (a : D.base ≅ D'.base),
      a.hom.left = eqToHom ((stableMapFamily_base at(T,val(V.π,T,z))).trans
        (stableMapFamily_base at(T,val(W.π,T,val(b,T,z)))).symm) ∧
      c.hom ≫ D'.fiber.of.obj.curve.toBase = D.fiber.of.obj.curve.toBase ≫ a.hom.left ∧
      (∀ i, D.fiber.of.obj.curve.marking i ≫ c.hom = a.hom.left ≫ D'.fiber.of.obj.curve.marking i) ∧
      c.hom ≫ D'.fiber.of.obj.map ≫ pullback.fst A.structureMap D'.base.hom =
        D.fiber.of.obj.map ≫ pullback.fst Y.structureMap D.base.hom ≫ j.left ∧
      (A₁.point at(T,z)).1 ≫ c.hom = (A₂.point at(T,val(b,T,z))).1 := by
  obtain ⟨t, ξ, s₀, hs₀, hq, e⟩ := exists_slice_section val(V.π,T,z) (A₁.point at(T,z)).1 (A₁.point at(T,z)).2
  have r := stableMapCurve_map_of_id val(V.π,T,z) (A₁.point at(T,z)).1
  obtain ⟨θ, hθ⟩ := stableMapCurve_map_of_heq e (Iso.refl _) _ _ hq r
  have q := h₁ T t ξ
  obtain ⟨ξ', c, hc, hm, hv, hi⟩ := (isCurvePostcomp_iff j V W b).1 h (Over.mk t) z ξ s₀ hs₀ ((q s₀ hs₀ z).2 ⟨θ, hθ⟩)
  obtain ⟨θ', hθ'⟩ := (h₂ T t ξ' (s₀ ≫ c.hom) _ val(b,T,z)).1 hi
  obtain ⟨p₁, r₁⟩ := stableMapFamily_iota_map_base_left_eqToHom Y n β T θ.inv
  obtain ⟨p₂, r₂⟩ := stableMapFamily_iota_map_base_left_eqToHom A n d T θ'.hom
  obtain ⟨c', a', ha, hb, hm', hv', hp⟩ := exists_curve_iso_of_families j
    (D₀ := (stableMapFamily Y n β).obj at(T,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T t).obj ξ))
    (D := (stableMapFamily Y n β).obj at(T,val(V.π,T,z)))
    (D₀' := (stableMapFamily A n d).obj at(T,(inclFibre (F := (degreeStableMapProperty A n d).fullsubcategory) T t).obj ξ'))
    (D' := (stableMapFamily A n d).obj at(T,val(W.π,T,val(b,T,z))))
    (((CoGrothendieck.ι _ T) ⋙ stableMapFamily Y n β).mapIso θ) (((CoGrothendieck.ι _ T) ⋙ stableMapFamily A n d).mapIso θ')
    c (Iso.refl (Over.mk t)) (hc.trans (Category.comp_id _).symm) (fun i => (hm i).trans (Category.id_comp _).symm) hv s₀
  refine ⟨c', a', ha.trans ?_, hb, hm', hv', ?_⟩
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
    exact (congr (congrArg (· ≫ ·) r₁) r₂).trans (eqToHom_trans _ _)
  · exact (congrArg (· ≫ c'.hom) hθ).symm.trans (hp.trans hθ')

end HodgeAtoms

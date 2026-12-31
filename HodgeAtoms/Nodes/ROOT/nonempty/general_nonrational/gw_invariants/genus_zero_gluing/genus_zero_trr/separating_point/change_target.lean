module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff

public section
set_option quotPrecheck false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)
/-- The marked map with the curve of `P` and the map `v` to a target over the base. -/
local notation "with(" P "," s "," v "," h ")" =>
  (⟨⟨⟨(P).fiber.of.obj.curve, pullback.lift v (P).fiber.of.obj.curve.toBase h, pullback.lift_snd _ _ _⟩,
    (P).fiber.of.property⟩⟩ : MarkedMapObject s (P).base.hom _)

/-- **Gluings and changes of the target.** Let the curve of a family `D` of maps be glued from the curves of `P₁` and
`P₂`, and let `D'` be a family of maps to another target with the same marked curves. Then `D'` is glued from the maps
that it defines on the two pieces. -/
theorem OneNodeGlued.exists_change_target {S Y Z : Scheme.{0}} {sY : Y ⟶ S} {sZ : Z ⟶ S} {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
    {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {P₁ : Fam(sY,n₁)} {P₂ : Fam(sY,n₂)} {D : Fam(sY,k)}
    (g : OneNodeGlued i₁ i₂ e P₁ P₂ D) (D' : Fam(sZ,k))
    (c : D.fiber.of.obj.curve.total ≅ D'.fiber.of.obj.curve.total) (b : D.base ≅ D'.base)
    (hb : c.hom ≫ D'.fiber.of.obj.curve.toBase = D.fiber.of.obj.curve.toBase ≫ b.hom.left)
    (hm : ∀ i, D.fiber.of.obj.curve.marking i ≫ c.hom = b.hom.left ≫ D'.fiber.of.obj.curve.marking i) :
    ∃ (v₁ : P₁.fiber.of.obj.curve.total ⟶ Z) (v₂ : P₂.fiber.of.obj.curve.total ⟶ Z)
      (h₁ : v₁ ≫ sZ = P₁.fiber.of.obj.curve.toBase ≫ P₁.base.hom)
      (h₂ : v₂ ≫ sZ = P₂.fiber.of.obj.curve.toBase ≫ P₂.base.hom)
      (g' : OneNodeGlued i₁ i₂ e (⟨P₁.base, with(P₁,sZ,v₁,h₁)⟩ : Fam(sZ,n₁)) (⟨P₂.base, with(P₂,sZ,v₂,h₂)⟩ : Fam(sZ,n₂)) D'),
      v₁ = g.left ≫ c.hom ≫ D'.fiber.of.obj.map ≫ pullback.fst sZ D'.base.hom ∧
      v₂ = g.right ≫ c.hom ≫ D'.fiber.of.obj.map ≫ pullback.fst sZ D'.base.hom ∧
      g'.left = g.left ≫ c.hom ∧ g'.baseLeft = g.baseLeft ≪≫ b := by
  have bb : b.hom.left ≫ b.inv.left = 𝟙 _ := congrArg (·.left) b.hom_inv_id
  have val {X : Scheme.{0}} {B : Over S} (l : X ⟶ D.fiber.of.obj.curve.total) (p : X ⟶ B.left) (β : B ≅ D.base)
      (hl : l ≫ D.fiber.of.obj.curve.toBase = p ≫ β.hom.left) :
      (l ≫ c.hom ≫ D'.fiber.of.obj.map ≫ pullback.fst sZ D'.base.hom) ≫ sZ = p ≫ B.hom := by
    have a : D'.fiber.of.obj.map ≫ pullback.snd sZ D'.base.hom = D'.fiber.of.obj.curve.toBase := D'.fiber.of.obj.w
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc D'.fiber.of.obj.map, a,
      ← Category.assoc c.hom, hb, Category.assoc, Over.w b.hom, ← Category.assoc, hl, Category.assoc, Over.w β.hom]
  have fst {n : ℕ} (P : Fam(sY,n)) (v : P.fiber.of.obj.curve.total ⟶ Z) (h) :
      with(P,sZ,v,h).of.obj.map ≫ pullback.fst sZ P.base.hom = v := pullback.lift_fst _ _ _
  refine ⟨_, _, val g.left _ g.baseLeft g.left_base, val g.right _ g.baseRight g.right_base,
    { baseLeft := g.baseLeft ≪≫ b
      baseRight := g.baseRight ≪≫ b
      left := g.left ≫ c.hom
      right := g.right ≫ c.hom
      isPushout := ?_
      left_base := ?_
      right_base := ?_
      left_map := ?_
      right_map := ?_
      left_mark := fun t => ?_
      right_mark := fun t => ?_ }, rfl, rfl, rfl, rfl⟩
  · refine IsPushout.of_iso g.isPushout ((Over.forget S).mapIso b) (Iso.refl _) (Iso.refl _) c ?_ ?_
      (Category.id_comp _).symm (Category.id_comp _).symm
    all_goals
      refine (Category.comp_id _).trans ?_
      change _ = b.hom.left ≫ (b.inv.left ≫ _) ≫ _
      rw [Category.assoc, ← Category.assoc b.hom.left, bb, Category.id_comp]
  · change (g.left ≫ c.hom) ≫ _ = _ ≫ g.baseLeft.hom.left ≫ b.hom.left
    rw [Category.assoc, hb, ← Category.assoc, g.left_base, Category.assoc]
  · change (g.right ≫ c.hom) ≫ _ = _ ≫ g.baseRight.hom.left ≫ b.hom.left
    rw [Category.assoc, hb, ← Category.assoc, g.right_base, Category.assoc]
  · exact (Category.assoc _ _ _).trans (fst P₁ _ _).symm
  · exact (Category.assoc _ _ _).trans (fst P₂ _ _).symm
  · change P₁.fiber.of.obj.curve.marking t.1 ≫ g.left ≫ c.hom = (g.baseLeft.hom.left ≫ b.hom.left) ≫ _
    rw [← Category.assoc, g.left_mark, Category.assoc, hm, Category.assoc]
  · change P₂.fiber.of.obj.curve.marking t.1 ≫ g.right ≫ c.hom = (g.baseRight.hom.left ≫ b.hom.left) ≫ _
    rw [← Category.assoc, g.right_mark, Category.assoc, hm, Category.assoc]

/-- **Stability and closed subvarieties.** A map from a marked curve to `Y` is stable if and only if its composite with a
closed immersion of `Y` in `A` is stable. -/
theorem stable_iff_of_map_eq {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over) [IsClosedImmersion j.left]
    {n : ℕ} (P : Fam(Y.structureMap,n)) (v : P.fiber.of.obj.curve.total ⟶ A.scheme)
    (h : v ≫ A.structureMap = P.fiber.of.obj.curve.toBase ≫ P.base.hom)
    (hv : v = P.fiber.of.obj.map ≫ pullback.fst Y.structureMap P.base.hom ≫ j.left) :
    (stableMapObjectProperty A.structureMap n).prop ⟨op P.base⟩ with(P,A.structureMap,v,h) ↔
      (stableMapObjectProperty Y.structureMap n).prop ⟨op P.base⟩ P.fiber := by
  have := qrrPostcompTarget_isClosedImmersion Y A j P.base
  have e : pullback.lift v P.fiber.of.obj.curve.toBase h = P.fiber.of.obj.map ≫ qrrPostcompTarget Y A j P.base := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, qrrPostcompTarget_fst, hv]
    · rw [pullback.lift_snd, Category.assoc, qrrPostcompTarget_snd]
      exact P.fiber.of.obj.w.symm
  have k := isStableMap_postcomp_iff P.fiber.of.obj (qrrPostcompTarget Y A j P.base) (qrrPostcompTarget_snd Y A j P.base)
  rw [stableMapObjectProperty_prop_iff, stableMapObjectProperty_prop_iff, ← k]
  have q : with(P,A.structureMap,v,h).of.obj =
      P.fiber.of.obj.postcomp (qrrPostcompTarget Y A j P.base) (qrrPostcompTarget_snd Y A j P.base) := by
    rw [PrestableMap.mk.injEq]
    exact ⟨rfl, heq_of_eq e⟩
  rw [q]

/-- A map from a marked curve to `Y` is stable if its composite with a closed immersion of `Y` in `A` is a stable map. -/
theorem stable_iff_of_comp_eq {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over) [IsClosedImmersion j.left]
    {n : ℕ} (P : Fam(A.structureMap,n)) (v : P.fiber.of.obj.curve.total ⟶ Y.scheme)
    (h : v ≫ Y.structureMap = P.fiber.of.obj.curve.toBase ≫ P.base.hom)
    (hv : v ≫ j.left = P.fiber.of.obj.map ≫ pullback.fst A.structureMap P.base.hom) :
    (stableMapObjectProperty Y.structureMap n).prop ⟨op P.base⟩ with(P,Y.structureMap,v,h) ↔
      (stableMapObjectProperty A.structureMap n).prop ⟨op P.base⟩ P.fiber := by
  have w : P.fiber.of.obj.map ≫ pullback.snd A.structureMap P.base.hom = P.fiber.of.obj.curve.toBase :=
    P.fiber.of.obj.w
  have h' : (P.fiber.of.obj.map ≫ pullback.fst A.structureMap P.base.hom) ≫ A.structureMap =
      P.fiber.of.obj.curve.toBase ≫ P.base.hom := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, w]
  have k := stable_iff_of_map_eq j (⟨P.base, with(P,Y.structureMap,v,h)⟩ : Fam(Y.structureMap,n))
    (P.fiber.of.obj.map ≫ pullback.fst A.structureMap P.base.hom) h' (by
      refine hv.symm.trans ?_
      change _ = pullback.lift v P.fiber.of.obj.curve.toBase h ≫ _ ≫ _
      rw [← Category.assoc, pullback.lift_fst])
  refine k.symm.trans ?_
  have e : pullback.lift (P.fiber.of.obj.map ≫ pullback.fst A.structureMap P.base.hom) P.fiber.of.obj.curve.toBase h' =
      P.fiber.of.obj.map := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd, w]
  have q : with(P,A.structureMap,(P.fiber.of.obj.map ≫ pullback.fst A.structureMap P.base.hom),h').of.obj =
      P.fiber.of.obj := by
    rw [PrestableMap.mk.injEq]
    exact ⟨rfl, heq_of_eq e⟩
  rw [stableMapObjectProperty_prop_iff, stableMapObjectProperty_prop_iff]
  exact iff_of_eq (congrArg PrestableMap.IsStableMap q)

end HodgeAtoms

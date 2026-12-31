module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inclusion_degree
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A projected stable map followed by a target inclusion retains the
same cartesian curve arrows and has the pushed-forward degree. -/
theorem bigJFixed_slice_piece (F Y : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) :
    let P := degreeStableMapProperty F n β
    letI := degreeStableMapProperty_isClosed F n β
    ∀ p : X ⟶ P.fullsubcategory,
    let L := Pseudofunctor.CoGrothendieck.map p
    let t := fun (B : Over S) => pullback.map F.structureMap B.hom Y.structureMap B.hom
      i.left (𝟙 B.left) (𝟙 S) (by rw [Category.comp_id]; exact (Over.w i).symm) (by simp)
    let ht : ∀ B, t B ≫ pullback.snd Y.structureMap B.hom = pullback.snd F.structureMap B.hom :=
      fun B => by simp [t]
    let M := fun x => (L.obj x).fiber.obj
    let A := fun x : X.CoGrothendieck => (M x).of.obj.postcomp (t x.base) (ht x.base)
    let r := fun {x y : X.CoGrothendieck} (h : x ⟶ y) => markedMapTotalCurveMap P (L.map h)
    let d := IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) β
    (∀ x, (A x).IsStableMap) ∧
    (∀ x : X.CoGrothendieck, markedMapDescendedDegreeOpen Y.structureMap n x.base
      ⟨⟨A x,(M x).of.property⟩⟩ d = ⊤) ∧
    (∀ x j, (A x).ev j ≫ pullback.fst _ _ =
      (M x).of.obj.curve.marking j ≫ (M x).of.obj.map ≫ pullback.fst _ _ ≫ i.left) ∧
    (∀ x, r (𝟙 x) = 𝟙 _) ∧
    (∀ {x y z} (h : x ⟶ y) (l : y ⟶ z), r (h ≫ l) = r h ≫ r l) ∧
    ∀ {x y} (h : x ⟶ y), IsPullback (r h) (A x).curve.toBase (A y).curve.toBase h.base.left ∧
      (∀ j, (A x).curve.marking j ≫ r h = h.base.left ≫ (A y).curve.marking j) ∧
      r h ≫ (A y).map ≫ pullback.fst _ _ = (A x).map ≫ pullback.fst _ _ := by
  intro P p L t ht M A r d
  let : P.IsClosedUnderMapObj := degreeStableMapProperty_isClosed F n β
  have h (x : X.CoGrothendieck) :=
    bigJFixed_inclusion_degree F Y i n β x.base (M x) (L.obj x).fiber.property
  have eq (x : X.CoGrothendieck) : (A x).map ≫ pullback.fst _ _ =
      (M x).of.obj.map ≫ pullback.fst _ _ ≫ i.left := by
    change ((M x).of.obj.map ≫ t x.base) ≫ pullback.fst _ _ = _
    rw [Category.assoc]
    simp [t]
    rfl
  refine ⟨fun x => stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable (h x)),
    fun x => degreeStableMapProperty_degree (h x),?_,?_,?_,?_⟩
  · intro x j
    rw [← PrestableMap.marking_comp_map,Category.assoc,eq]
    rfl
  · intro x
    dsimp only [r]
    rw [L.map_id,markedMapTotalCurveMap_id]
  · intro x y z f g
    dsimp only [r]
    rw [L.map_comp,markedMapTotalCurveMap_comp]
  · intro x y f
    obtain ⟨pb,marks,maps⟩ := (exists_markedMapTotalCurveMap_iff P (x := L.obj x)
      (y := L.obj y) (L.map f).base (r f)).mp ⟨L.map f,rfl,rfl⟩
    refine ⟨pb,marks,?_⟩
    rw [eq,eq]
    exact (by simpa only [Category.assoc] using congrArg (fun u => u ≫ i.left) maps)
end HodgeAtoms

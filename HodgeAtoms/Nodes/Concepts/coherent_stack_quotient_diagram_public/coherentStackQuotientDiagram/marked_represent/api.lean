module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionPointsMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_change
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory
namespace HodgeAtoms.Stack
universe u
variable {S : Scheme.{u}} {G H : Grp (Over S)}
set_option cleanup.letToHave false

/-- A compatible family of labelled points is represented by a natural equivariant
map of the underlying spaces. The map is its value at the tautological point. -/
theorem markedChart_represent_points (ρ : H ⟶ G) {E : Type*} [Category E]
    (U : E ⥤ Mod (Over S) H.X) (V : E ⥤ Mod (Over S) G.X)
    (k : ∀ t (l : SchemeActionLabels H (U.obj t)), l.base.base.unop ⟶ (V.obj t).X)
    (hl : ∀ t {l l' : SchemeActionLabels H (U.obj t)} (a : l ⟶ l'),
      ((show l'.base.base.unop ⟶ H.X from a.base.fiber) ≫ ρ.hom.hom) •
        (a.base.base.unop ≫ k t l) = k t l')
    (hm : ∀ {t t' : E} (m : t ⟶ t') (l : SchemeActionLabels H (U.obj t)),
      k t l ≫ (V.map m).hom = k t' ((schemeActionLabelsMap H (U.map m)).obj l)) :
    ∃ φ : ∀ t, (U.obj t).X ⟶ (V.obj t).X,
      (∀ t {Z : Over S} (p : Z ⟶ (U.obj t).X), p ≫ φ t =
        k t ⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op Z), ⟨⟨p⟩⟩⟩) ∧
      (∀ t {Z : Over S} (g : Z ⟶ H.X) (p : Z ⟶ (U.obj t).X),
        (g • p) ≫ φ t = (g ≫ ρ.hom.hom) • (p ≫ φ t)) ∧
      ∀ {t t' : E} (m : t ⟶ t'), (U.map m).hom ≫ φ t' = φ t ≫ (V.map m).hom := by
  let L := fun t {Z : Over S} (p : Z ⟶ (U.obj t).X) =>
    (⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op Z), ⟨⟨p⟩⟩⟩ : SchemeActionLabels H (U.obj t))
  let φ := fun t => k t (L t (𝟙 (U.obj t).X))
  have aux (t : E) {Z : Over S} (g : Z ⟶ H.X) (p : Z ⟶ (U.obj t).X) :
      (g ≫ ρ.hom.hom) • (p ≫ φ t) = k t (L t (g • p)) := by
    let a : L t (𝟙 _) ⟶ L t (g • p) :=
      { base := ⟨p.op, g⟩
        fiber := ⟨by
          change g • (p ≫ 𝟙 _) = g • p
          rw [Category.comp_id]⟩ }
    exact hl t a
  have hp (t : E) {Z : Over S} (p : Z ⟶ (U.obj t).X) : p ≫ φ t = k t (L t p) := by
    have ho : (1 : Z ⟶ H.X) ≫ ρ.hom.hom = 1 := map_one ((yonedaGrp.map ρ).app (op Z)).hom
    have h := aux t 1 p
    rw [ho, one_smul] at h
    exact h.trans (congrArg (fun q : Z ⟶ (U.obj t).X => (show Z ⟶ (V.obj t).X from k t (L t q)))
      (show (1 : Z ⟶ H.X) • p = p from one_smul _ _))
  refine ⟨φ, hp, ?_, ?_⟩
  · intro t Z g p
    exact (hp t (g • p)).trans (aux t g p).symm
  · intro t t' m
    have h : φ t ≫ (V.map m).hom = k t' (L t' (𝟙 _ ≫ (U.map m).hom)) :=
      hm m (L t (𝟙 _))
    rw [Category.id_comp] at h
    exact (hp t' _).trans h.symm

end HodgeAtoms.Stack

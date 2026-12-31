module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.pointed.api
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.classified
public import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.StackificationModulesAnyUniverse

public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj
open Pseudofunctor.CoGrothendieck (forget)
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

/-- A section over a chart gives a labelled diagram on all arrows
between chart objects. On chart arrows it recovers pointed evaluation. -/
theorem classifiedPointedDiagram {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {C M : Type*} [Category* C] [Category* M] (z : C ⥤ M)
    (W : M ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let D := InducedCategory M z.obj
    let J := inducedFunctor z.obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory z
    let R := W ⋙ forget _
    let B := (J ⋙ R) ⋙ forget H
    let U := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (t : H.CoGrothendieck) (r : R ⟶ (Functor.const _).obj t)
      (s : (z ⋙ R) ⋙ forget H ⟶ (z ⋙ R) ⋙ U)
      (_hs : s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _),
    let p (x : D) : B.obj x ⟶ ((torsorTotalSpace G).obj t).X := s.app x ≫ U.map (r.app (J.obj x))
    let E := pointedQuotientEvaluationFunctor G A hF (z ⋙ W) s
    let V := coherentActionUnitLabelledDiagram A hF (K ⋙ B) E.val E.property.1
    let L := (yonedaGrp.obj G).singleObjSection.toFunctor
    (∀ {x y} (f : x ⟶ y), B.map f ≫ p y ≫ t.fiber.π = p x ≫ t.fiber.π) ∧
    ∃ m' : ∀ x, A.action.obj ⟨L.obj (op (B.obj x))⟩,
      let Z (x : D) : LabelledTotal A.action := ⟨op (L.obj (op (B.obj x))), m' x⟩
      ∃ c : ∀ {x y : D}, (x ⟶ y) → (Z x ⟶ Z y),
      (∀ x, c (𝟙 x) = 𝟙 _) ∧
      (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g) ∧
      (∀ {x y} (f : x ⟶ y), ∃ g : B.obj x ⟶ G.X,
        g • p x = B.map f ≫ p y ∧
        (c f).base.unop = ⟨(B.map f).op, (show B.obj x ⟶ G.X from g⁻¹)⟩) ∧
      ∀ m : ∀ x, F.obj ⟨op (B.obj (K.obj x))⟩,
      let X (x : C) : F.CoGrothendieck := ⟨B.obj (K.obj x), m x⟩
      ∀ (Q : ∀ x y, (X x ⟶ X y) → (Z (K.obj x) ⟶ Z (K.obj y)) → Prop)
        (_q : unitLabelledPointRecovery (yonedaGrp.obj G) A (K ⋙ B) m (fun x => m' (K.obj x)) Q)
        (T : C ⥤ F.CoGrothendieck) (j : T ≅ V.val),
      ∃ i : ∀ x, T.obj x ≅ X x,
        (∀ x, (i x).hom.base = (j.hom.app x).base ≫ eqToHom (Functor.congr_obj V.property x)) ∧
        ∀ {x y} (f : x ⟶ y), Q x y ((i x).inv ≫ T.map f ≫ (i y).hom) (c (K.map f)) := by
  intro H D J K R B U t r s hs p E V L
  obtain ⟨_, hb, m', e, c, hi, hc, hl⟩ :=
    classifiedSectionDiagram G A hF (J ⋙ W) (fun x => s.app x)
      (fun x => NatTrans.congr_app hs x) t (fun x => r.app (J.obj x))
      (fun f => (r.naturality (J.map f)).trans (Category.comp_id _))
  refine ⟨hb, m', c, hi, hc, ?_, ?_⟩
  · intro x y f
    obtain ⟨g, hg, he, _⟩ := hl f
    exact ⟨g, hg, he⟩
  intro m X Q q T j
  obtain ⟨i, bi, ni⟩ := unitLabelledPointRecovery_pointed G A hF (z ⋙ W) s m
    (fun x => m' (K.obj x)) Q q (fun x => e (K.obj x)) (fun f => c (K.map f))
    (fun x => by rw [K.map_id]; exact hi _) (fun f g => by rw [K.map_comp]; exact hc _ _)
    (fun f => (hl (K.map f)).choose_spec.2.2 (s.naturality f))
  refine ⟨fun x => j.app x ≪≫ i x, ?_, ?_⟩
  · intro x
    exact congrArg ((j.hom.app x).base ≫ ·) (bi x)
  intro x y f
  change Q x y (((i x).inv ≫ j.inv.app x) ≫ T.map f ≫ j.hom.app y ≫ (i y).hom) _
  rw [Category.assoc, ← Category.assoc (T.map f), j.hom.naturality, Category.assoc,
    j.inv_hom_id_app_assoc]
  exact ni f

end HodgeAtoms

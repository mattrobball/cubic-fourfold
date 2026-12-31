module
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_points.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_represent.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_change
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false

/-- A section followed by a map of torsors projects to the specified map of bases,
after identifying the source and target bases. -/
theorem markedChart_section_projection {C : Type*} [Category C]
    {U Z B T T' M N : C} (e : U = Z) (d : B = Z) (h : T = T')
    (s : Z ⟶ M) (π : M ⟶ B) (π' : N ⟶ T') (p : U ⟶ T) (f : M ⟶ N) (b : B ⟶ T')
    (hs : HEq (s ≫ π) (𝟙 Z)) (hb : HEq b (𝟙 U ≫ p)) (hf : f ≫ π' = π ≫ b) :
    (eqToHom e ≫ s ≫ f) ≫ π' = p ≫ eqToHom h := by
  subst U B T'
  rw [Category.assoc, Category.assoc, hf, ← Category.assoc s, eq_of_heq hs, eq_of_heq hb]
  simp

variable {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
local notation "D" => Grothendieck (deloopedPresheaf (yonedaGrp.obj H))

/-- Compatible marked sections induce a natural morphism on torsors over each test
with the prescribed formula at every point. -/
theorem markedChart_torsor_map (ρ : H ⟶ G) (X : FppfSliceStack S)
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (F : P.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    (W : P.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hw : ∀ t, (F.obj t).base.base = (W.obj t).base.base)
    (Φ : R.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (hp : ∀ x, (Φ.obj (op x)).base.base = x.base.base.unop)
    (s : ∀ x : R.action.Grothendieck, x.base.base.unop ⟶
      ((torsorTotalSpace G).obj (Φ.obj (op x)).base).X)
    (hs : ∀ x, HEq (s x ≫ (Φ.obj (op x)).base.fiber.π) (𝟙 x.base.base.unop))
    (ht : ∀ {x y : R.action.Grothendieck} (f : x ⟶ y),
      ((show y.base.base.unop ⟶ H.X from f.base.fiber) ≫ ρ.hom.hom) • (f.base.base.unop ≫ s x) =
        s y ≫ ((torsorTotalSpace G).map (Φ.map f.op).base).hom)
    (ha : HasMarkedChartArrows H (X := X) R P F (stackActionQuotientProjection G A) Φ W) :
    ∃ φ : ∀ t, ((torsorTotalSpace H).obj (F.obj t).base).X ⟶ ((torsorTotalSpace G).obj (W.obj t).base).X,
      (∀ t, φ t ≫ (W.obj t).base.fiber.π = (F.obj t).base.fiber.π ≫ eqToHom (hw t)) ∧
      (∀ t {V : Over S} (g : V ⟶ H.X) (p : V ⟶ ((torsorTotalSpace H).obj (F.obj t).base).X),
        (g • p) ≫ φ t = (g ≫ ρ.hom.hom) • (p ≫ φ t)) ∧
      (∀ {t t' : P.CoGrothendieck} (m : t ⟶ t'),
        ((torsorTotalSpace H).map (F.map m).base).hom ≫ φ t' =
          φ t ≫ ((torsorTotalSpace G).map (W.map m).base).hom) ∧
      ∀ t {V : Over S} (p : V ⟶ ((torsorTotalSpace H).obj (F.obj t).base).X),
        let l : SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base) :=
          ⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op V), ⟨⟨p⟩⟩⟩
        let x := (F.obj t).fiber.val.obj l
        ∃ b : Φ.obj (op x) ⟶ W.obj t, p ≫ φ t =
          eqToHom (congrArg (fun j : D => j.base.unop) (Functor.congr_obj (F.obj t).fiber.property l).symm) ≫
          s x ≫ ((torsorTotalSpace G).map b.base).hom := by
  let Q : StackActionQuotientTotal G A ⥤ Mod (Over S) G.X :=
    Pseudofunctor.CoGrothendieck.forget _ ⋙ torsorTotalSpace G
  let U : StackActionQuotientTotal H R ⥤ Mod (Over S) H.X :=
    Pseudofunctor.CoGrothendieck.forget _ ⋙ torsorTotalSpace H
  obtain ⟨b, hb, hl, hm⟩ := ha.arrows
  let k := fun t (l : SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base)) =>
    eqToHom (congrArg (fun j : D => j.base.unop) (Functor.congr_obj (F.obj t).fiber.property l).symm) ≫
      s ((F.obj t).fiber.val.obj l) ≫ (Q.map (b t l)).hom
  obtain ⟨kl, km⟩ := markedChart_label_points ρ (X := X) R Q Φ s ht P F W b hl hm
  obtain ⟨φ, hv, he, hn⟩ := markedChart_represent_points ρ (F ⋙ U) (W ⋙ Q) k kl km
  refine ⟨φ, ?_, he, hn, ?_⟩
  · intro t
    let l : SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base) :=
      ⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op _), ⟨⟨𝟙 _⟩⟩⟩
    let x := (F.obj t).fiber.val.obj l
    have hv' := hv t (𝟙 _)
    rw [Category.id_comp] at hv'
    rw [hv']
    exact markedChart_section_projection
      (congrArg (fun j : D => j.base.unop) (Functor.congr_obj (F.obj t).fiber.property l).symm)
      (hp x) (hw t) (s x) _ _ (F.obj t).base.fiber.π _ (b t l).base.base
      (hs x) (hb t l) (torsorTotalSpace_map_π (G := G) (b t l).base)
  · intro t V p l x
    exact ⟨b t l, hv t p⟩

end HodgeAtoms.Stack

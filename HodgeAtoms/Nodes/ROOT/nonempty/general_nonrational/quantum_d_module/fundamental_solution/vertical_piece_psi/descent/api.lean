module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.bundle
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.extension_along_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.slice_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section_comparison
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import all HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

/-- Transport a marked model through an isomorphism of curves over the slice,
then extend it over the chart, with the given marking on the chart bases. -/
theorem verticalSliceTransport {S : Scheme.{0}} {n : ℕ}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i) (a : sliceExtension F ⟶ markedCurveStack n)
    (d : F ⟶ prestableCurveStack n S)
    (e : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft a ≅ d)
    {D : Type*} [Category* D] (I : D ⥤ (sliceExtension F).CoGrothendieck)
    (R : D → (prestableCurveStack n S).CoGrothendieck)
    (k : ∀ {x y : D}, (x ⟶ y) → (R x ⟶ R y))
    (b : ∀ x, (R x).base = ((sliceExtensionTotalComparison F).obj (I.obj x)).base)
    (b' : ∀ x, (R x).base.left ⟶ (I.obj x).base)
    (hb : ∀ x, eqToHom (congrArg Over.left (b x)) ≫ eqToHom (I.obj x).fiber.2 = b' x)
    (C : ∀ x, PointedPrestableFamily (R x).base.left n)
    (u : ∀ {x y : D}, (x ⟶ y) → ((C x).total ⟶ (C y).total)) :
    let J := I ⋙ sliceExtensionTotalComparison F ⋙ map d
    let H := coGrothendieckPrecomp (Over.forget S) (markedCurveStack n)
    (∃ α : ∀ x, R x ≅ J.obj x, (∀ x, (α x).hom.base = eqToHom (b x)) ∧
      ∀ {x y} (g : x ⟶ y), k g ≫ (α y).hom = (α x).hom ≫ J.map g) →
    let v := fun x => H.obj (R x)
    let w := fun {x y} (g : x ⟶ y) => H.map (k g)
    let M (x : D) := MarkedCurveSections.familyOf (T := (v x).base) (v x).fiber
    (∃ e : ∀ x, yoneda.obj (C x).total ≅ (M x).space.left.obj,
      (∀ x, (e x).hom ≫ (M x).space.hom.hom = yoneda.map (C x).toBase) ∧
      (∀ x i, yoneda.map ((C x).marking i) ≫ (e x).hom =
        ((M x).marking i).hom) ∧
      ∀ {x y} (f : x ⟶ y), yoneda.map (u f) ≫ (e y).hom =
        (e x).hom ≫ Stack.markedCurveTotalMap (w f)) →
    VerticalCurveModel (I ⋙ map a) C u b' := by
  intro J H h v w M data
  obtain ⟨α, hα, hn⟩ := h
  refine verticalSliceModel hi a d e I C u (fun x => eqToHom (congrArg Over.left (b x))) b' hb ?_
  have hcmp : VerticalCurveModel (J ⋙ H) C u (fun x => eqToHom (congrArg Over.left (b x))) := by
    refine verticalModelAlongIso (J ⋙ H) v w (fun x => H.mapIso (α x)) ?_
      C u (fun _ => 𝟙 _) _ ?_ ?_
    · intro x y f
      exact (H.map_comp _ _).symm.trans ((congrArg H.map (hn f)).trans (H.map_comp _ _))
    · intro x
      change 𝟙 _ ≫ (Over.forget S).map (α x).hom.base = _
      rw [Category.id_comp, hα, eqToHom_map]
    · obtain ⟨t, hp, hm, he⟩ := data
      refine ⟨t, ?_, ?_, he⟩
      · intro x; rw [Category.comp_id]; exact hp x
      · intro x j; rw [yoneda.map_id, Category.id_comp]; exact hm x j
  exact (VerticalCurveModel_iff _ _ _ _).mp hcmp


attribute [local irreducible] stackActionQuotientSlicePresentation
/-- A marked curve presentation of the evaluated cocone gives a presentation
of the classifier over the quotient with the prescribed change of base. -/
theorem verticalEvaluatedModel {S : Scheme.{0}} {n : ℕ} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (hZ : (∀ V, IsGroupoid ((prestableCurveStack n S).obj ⟨V⟩)) ∧
      (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S)) :
    let Z : FppfSliceStack S := ⟨prestableCurveStack n S,hZ⟩
    ∀ (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (_hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d),
    let P := stackActionQuotientSlicePresentation G X A
    let V := P.2.val.functor
    let F := grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))) Z.val
    let L := Pseudofunctor.Grothendieck.map c ⋙ F
    ∀ {i : P.1 ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.1)}
      (_hi : IsSliceInclusion.{1, 0, 0, 1} P.1 i) (a : sliceExtension P.1 ⟶ markedCurveStack n)
      (_hcell : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft a ≅ d)
      {D : Type 1} [Category.{0} D] (I : D ⥤ (sliceExtension P.1).CoGrothendieck),
    let J := I ⋙ sliceExtensionTotalComparison P.1
    let Y := J ⋙ V
    ∀ (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace G).obj (Y.obj x).base).X)
      (_hs : ∀ x, s x ≫ (Y.obj x).base.fiber.π = 𝟙 _)
      (r : D → A.action.Grothendieck)
      (w : ∀ {x y : D}, (x ⟶ y) → (r y ⟶ r x))
      (e : ∀ x, r x = (Y.obj x).fiber.val.obj (unitLabel (s x)))
      (_h : ∀ {x y} (f : x ⟶ y), let k := Y.map f
        ∃ δ : unitLabel (s y) ⟶
            (schemeActionLabelsMap G ((torsorTotalSpace G).map k.base)).obj (unitLabel (s x)),
          w f ≫ eqToHom (e x) ≫ (Functor.Fiber.fiberInclusion.map k.fiber).app
            (unitLabel (s x)) = eqToHom (e y) ≫ (Y.obj y).fiber.val.map δ),
    let R := fun x => (⟨(L.obj (r x)).base.unop, (L.obj (r x)).fiber⟩ : Z.val.CoGrothendieck)
    let k := fun {x y} (g : x ⟶ y) => coGrothUnrevHom hZ.1 (a := R x) (b := R y) (L.map (w g))
    ∀ (b : ∀ x, (R x).base = (Y.obj x).base.base)
      (b' : ∀ x, (R x).base.left ⟶ (I.obj x).base)
      (_hb : ∀ x, eqToHom (congrArg Over.left ((b x).trans (Functor.congr_obj P.2.property (J.obj x)))) ≫
        eqToHom (I.obj x).fiber.2 = b' x)
      (C : ∀ x, PointedPrestableFamily (R x).base.left n)
      (u : ∀ {x y : D}, (x ⟶ y) → ((C x).total ⟶ (C y).total)),
    let H := coGrothendieckPrecomp (Over.forget S) (markedCurveStack n)
    let v := fun x => H.obj (R x)
    let w := fun {x y} (g : x ⟶ y) => H.map (k g)
    let M (x : D) := MarkedCurveSections.familyOf (T := (v x).base) (v x).fiber
    (∃ e : ∀ x, yoneda.obj (C x).total ≅ (M x).space.left.obj,
      (∀ x, (e x).hom ≫ (M x).space.hom.hom = yoneda.map (C x).toBase) ∧
      (∀ x i, yoneda.map ((C x).marking i) ≫ (e x).hom =
        ((M x).marking i).hom) ∧
      ∀ {x y} (f : x ⟶ y), yoneda.map (u f) ≫ (e y).hom =
        (e x).hom ≫ Stack.markedCurveTotalMap (w f)) →
    VerticalCurveModel (I ⋙ map a) C u b' := by
  intro Z c d hd P V F L i hi a hcell D _ I J Y s hs r w e he R k b b' hb C u H v w' M h
  refine verticalSliceTransport hi a d hcell I R k
    (fun x => (b x).trans (Functor.congr_obj P.2.property (J.obj x))) b' hb C u ?_ h
  obtain ⟨χ, hχ, hn⟩ := verticalSectionComparison G c d hd J s hs r w e he
  refine verticalReverseComparison (Z := Z) (J ⋙ map d) R k _ χ ?_ ?_
  · intro x
    apply (hχ x).trans
    have aux {U V W : Over S} (p : U = V) (q : V = W) :
        HEq (eqToHom q).op (eqToHom (p.trans q)).op := by subst p; rfl
    exact aux (b x) _
  · intro x y g
    dsimp only [k]
    rw [coGrothRevHom_unrev]
    exact hn g

end HodgeAtoms

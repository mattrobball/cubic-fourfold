module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_torsor_evaluation.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_total_evaluation
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid

public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluate a quotient diagram on independently chosen sections. An arrow
between their labelled points determines both the base label and the
triangle with the original fibre modification. -/
theorem labelledEvaluationFunctor {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category* D] (W : D ⥤ StackActionQuotientTotal G A)
    (s : ∀ d, (W.obj d).base.base ⟶ ((torsorTotalSpace G).obj (W.obj d).base).X)
    (hs : ∀ d, s d ≫ (W.obj d).base.fiber.π = 𝟙 _)
    (m : ∀ {a b : D} (f : a ⟶ b), unitLabel (s b) ⟶
      (schemeActionLabelsMap G ((torsorTotalSpace G).map (W.map f).base)).obj (unitLabel (s a))) :
    ∃ (T : Dᵒᵖ ⥤ A.action.Grothendieck)
      (e : ∀ d, T.obj (op d) = (W.obj d).fiber.val.obj (unitLabel (s d))),
      ∀ {a b : D} (f : a ⟶ b),
        (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (m f).base (T.map f.op) ∧
        T.map f.op ≫ eqToHom (e a) ≫ (Functor.Fiber.fiberInclusion.map (W.map f).fiber).app
          (unitLabel (s a)) = eqToHom (e b) ≫ (W.obj b).fiber.val.map (m f) := by
  let K := PointedTorsorFamily.Kd A
  have hK : ∀ c, IsGroupoid (K.obj c) := fun _ => coherentEquivariantMapFibreGroupoid G A hF _
  let P := Pseudofunctor.Grothendieck.forget A.action
  obtain ⟨V, hv, hm, ht, hv₀, ht₀⟩ :=
    exists_sectionEvaluationOfLabels A (W ⋙ Pseudofunctor.CoGrothendieck.forget _) hF s hs m
  obtain ⟨T, i, hi, hw⟩ := StrictEvaluation.sectionFunctorOfTotal (K := K) W V hK
  choose d hd using hi
  refine ⟨T, fun a => (d a).trans (hv a _), ?_⟩
  intro a b f
  let r := (V.ev a).map (W.map f).fiber
  have hr : P.IsHomLift (𝟙 (unitLabel (s a)).base) r := hv₀ a (W.map f).fiber
  have hu : P.IsHomLift (m f).base (V.θ f (W.obj b).fiber) := ht₀ f _
  have hr' : P.IsHomLift (𝟙 (unitLabel (s a)).base) (inv r) :=
    @IsHomLift.inv_lift_inv _ _ _ _ P _ _ _ _ (Iso.refl _) (asIso r) hr
  constructor
  · have eq : T.map f.op = (i b).hom ≫ (V.θ f (W.obj b).fiber ≫ inv r) ≫ (i a).inv := by
      apply (cancel_mono ((i a).hom ≫ r)).mp
      simpa [Category.assoc] using hw f
    have hai : (i a).inv = eqToHom (d a).symm := by
      rw [← cancel_epi (i a).hom, Iso.hom_inv_id, hd, eqToHom_trans, eqToHom_refl]
    rw [eq, hd, hai]
    have ht' := IsHomLift.comp_lift_id_right' P (m f).base (V.θ f (W.obj b).fiber)
      (unitLabel (s a)).base (inv r)
    have hl := IsHomLift.eqToHom_comp_lift P (m f).base
      (V.θ f (W.obj b).fiber ≫ inv r) (d a).symm
    exact IsHomLift.comp_eqToHom_lift P _ _ (d b)
  · have aux {x y z t : A.action.Grothendieck} (p : x = y) (q : z = t)
        (r : x ⟶ z) (r' : y ⟶ t) (h : HEq r r') :
        eqToHom p ≫ r' = r ≫ eqToHom q := by
      subst p q
      simp [eq_of_heq h]
    have w := hw f
    rw [hd, hd] at w
    have h₁ := aux (hv a _) (hv a _) _ _ (hm a (W.map f).fiber)
    have h₂ := aux (hv b _) (hv a _) _ _ (ht f (W.obj b).fiber)
    rw [← eqToHom_trans (d a) (hv a (W.obj a).fiber),
      ← eqToHom_trans (d b) (hv b (W.obj b).fiber),
      Category.assoc (eqToHom (d a)), Category.assoc (eqToHom (d b))]
    refine (congrArg (fun k => T.map f.op ≫ eqToHom (d a) ≫ k) h₁).trans ?_
    refine Eq.trans ?_ (congrArg (fun k => eqToHom (d b) ≫ k) h₂).symm
    simpa only [Category.assoc] using congrArg (· ≫ eqToHom (hv a _)) w

end HodgeAtoms

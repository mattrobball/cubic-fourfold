module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartNaturality
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartMorphNat

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom]


set_option backward.isDefEq.respectTransparency false in
/-- Transport evaluation through a presentation isomorphism and evaluate at a natural mark. -/
theorem markedEvaluation_naturality
    {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X}
    {C D : Type*} [Category* C] [Category* D]
    (P : C ⥤ StackActionQuotientTotal G A)
    (T : A.action.Grothendieckᵒᵖ ⥤ C)
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (e : Φ ≅ T ⋙ P)
    (l : ∀ z : A.action.Grothendieck,
      SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj (op z)).base))
    (i : ∀ z, (Φ.obj (op z)).fiber.val.obj (l z) ≅ z)
    (lift : ∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
      ∃ a : l z ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map h.op).base)).obj (l z'),
        ((i z).hom ≫ h ≫ (i z').inv) ≫ totalFiberApp G (Φ.map h.op) (l z') =
          (Φ.obj (op z)).fiber.val.map a)
    (F : A.action.Grothendieck ⥤ D)
    (hv : ∀ {x y : StackActionQuotientTotal G A} (u : x ⟶ y) k,
      IsIso (F.map (totalFiberApp G u k)))
    (Z : C → D) (r : ∀ {x y : C}, (x ⟶ y) → (Z y ⟶ Z x))
    (χ : ∀ (t : C) (k : SchemeActionLabels G ((torsorTotalSpace G).obj (P.obj t).base)),
      Z t ⟶ F.obj ((P.obj t).fiber.val.obj k))
    (ha : ∀ t {k k'} (a : k ⟶ k'), χ t k ≫ F.map ((P.obj t).fiber.val.map a) = χ t k')
    (hm : ∀ {t t' : C} (m : t ⟶ t') k,
      r m ≫ χ t k ≫ F.map (totalFiberApp G (P.map m) k) =
        χ t' ((schemeActionLabelsMap G ((torsorTotalSpace G).map (P.map m).base)).obj k)) :
    let σ := fun z =>
      let u := e.hom.app (op z)
      letI := totalFiberApp_isIso G u (l z)
      (χ (T.obj (op z)) ((schemeActionLabelsMap G ((torsorTotalSpace G).map u.base)).obj (l z)) ≫
        F.map (inv (totalFiberApp G u (l z)))) ≫ F.map (i z).hom
    ∀ {x y : A.action.Grothendieck} (f : x ⟶ y), σ x ≫ F.map f =
      r (T.map f.op) ≫ σ y := by
  let ψ (x : A.action.Grothendieckᵒᵖ)
      (k : SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj x).base)) :=
    letI := totalFiberApp_isIso G (e.hom.app x) k
    χ (T.obj x) ((schemeActionLabelsMap G ((torsorTotalSpace G).map (e.hom.app x).base)).obj k) ≫
      F.map (inv (totalFiberApp G (e.hom.app x) k))
  have label (x : A.action.Grothendieckᵒᵖ) {k k'} (a : k ⟶ k') :
      ψ x k ≫ F.map ((Φ.obj x).fiber.val.map a) = ψ x k' := by
    have := totalFiberApp_isIso G (e.hom.app x) k
    have := totalFiberApp_isIso G (e.hom.app x) k'
    let d := (schemeActionLabelsMap G ((torsorTotalSpace G).map (e.hom.app x).base)).map a
    exact precomp_fiber_step F _ _ _ _ _ _
      (totalFiberApp_naturality G (e.hom.app x) a) (ha (T.obj x) d)
  have arrow {x y : A.action.Grothendieckᵒᵖ} (f : x ⟶ y) (k) :
      r (T.map f) ≫ ψ x k ≫ F.map (totalFiberApp G (Φ.map f) k) =
        ψ y ((schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f).base)).obj k) := by
    let k' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f).base)).obj k
    let d := (schemeActionLabelsMap G ((torsorTotalSpace G).map (e.hom.app x).base)).obj k
    have := totalFiberApp_isIso G (e.hom.app x) k
    have := totalFiberApp_isIso G (e.hom.app y) k'
    obtain ⟨he, hs⟩ := totalFiberApp_square G (e.hom.naturality f) k
    have hh : ∀ {j j'}, j = j' → HEq (χ (T.obj y) j) (χ (T.obj y) j') := by
      rintro j _ rfl
      exact HEq.rfl
    exact precomp_morph_step F _ _ rfl _ _ _ _ _ _ _
      (congrArg (P.obj (T.obj y)).fiber.val.obj he) (hh he) hs (hm (T.map f) d)
  intro σ x y f
  obtain ⟨a, h⟩ := lift f
  have H := label (op x) a
  rw [← h, F.map_comp, F.map_comp, F.map_comp] at H
  have E := H.trans (arrow f.op (l y)).symm
  have := hv (Φ.map f.op) (l y)
  change (ψ (op x) (l x) ≫ F.map (i x).hom) ≫ F.map f =
    r (T.map f.op) ≫ ψ (op y) (l y) ≫ F.map (i y).hom
  rw [← cancel_mono (F.map (i y).inv), ← cancel_mono (F.map (totalFiberApp G (Φ.map f.op) (l y)))]
  have key : F.map (i y).hom ≫ F.map (i y).inv = 𝟙 _ := by
    rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
  simp only [Category.assoc, reassoc_of% key]
  simpa only [Category.assoc] using E

end HodgeAtoms.Stack

module
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_comp
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.chart_transport
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.component_squares
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import all HodgeAtoms.Nodes.def.stack_layer.strict_cogrothendieck_lift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [-instance] Pseudofunctor.CoGrothendieck.categoryStruct Pseudofunctor.Grothendieck.categoryStruct in
/-- The comparison with the marked quotient chart is natural on the chosen unit. -/
theorem markedUnitChartIso {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∀ Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A,
    ∀ b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y,
      (∀ y k, IsIso (k.fiber.down.as ≫ y.base.fiber.π) → IsIso (b y k)) →
      (∀ y {k k' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : k ⟶ k'),
        Φ.map (y.fiber.val.map a).op ≫ b y k = b y k') →
      (∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.map (totalFiberApp G m k).op ≫ b y k ≫ m =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k)) →
    let N := (stackActionQuotient_unit_marked_exists G X A).choose_spec.2.choose
    let U := actionSectionFunctor A X.property.1
    let s := trivialTorsorPointedFamily G
    ∃ c : U.rightOp ⋙ Φ ≅ N.functor, ∀ w : X.val.CoGrothendieck,
      ∃ l : SchemeActionLabels G ((torsorTotalSpace G).obj (N.functor.obj w).base),
        l = (unitLabel (s.sec w.base ≫ ((torsorTotalSpace G).map (eqToHom (Functor.congr_obj N.functor_forget w).symm)).hom)) ∧
      ∃ i : (N.functor.obj w).fiber.val.obj l ≅ U.obj (op w),
        (∃ h, i.hom.base = eqToHom h) ∧
        CommSq (Φ.map i.hom.op) (c.hom.app w) (b (N.functor.obj w) l) (𝟙 (N.functor.obj w)) := by
  intro Φ b hbIso hbLab hbQuot
  have H := (stackActionQuotient_unit_marked_exists G X A).choose_spec.2.choose_spec
  generalize (stackActionQuotient_unit_marked_exists G X A).choose_spec.2.choose = N at H ⊢
  intro _ U s
  obtain ⟨mk,hvert,hrel,-⟩ := H
  let k (z : X.val.CoGrothendieck) : SchemeActionLabels G ((torsorTotalSpace G).obj (N.functor.obj z).base) :=
    unitLabel (s.sec z.base)
  have hb (z : X.val.CoGrothendieck) : IsIso (b (N.functor.obj z) (k z)) := by
    apply hbIso
    change IsIso (s.sec z.base ≫ ((trivialTorsorFunctor G).obj z.base).fiber.π)
    rw [s.sec_π]
    infer_instance
  have hh : ∀ {z z' : X.val.CoGrothendieck} (f : z ⟶ z'),
      Nonempty (k z' ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map
        ((trivialTorsorFunctor G).map f.base))).obj (k z)) := by
    intro z z' f
    let y := (trivialTorsorFunctor G).obj z'.base
    have : @IsFppfGTorsor S G.X y.base ((torsorTotalSpace G).obj y).X _
        ((torsorTotalSpace G).obj y).mod y.fiber.π := y.fiber.isTorsor
    let ini := torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj y)
      y.fiber.π (s.sec z'.base) (s.sec_π z'.base)
    let m := ini.to ((schemeActionLabelsMap G ((torsorTotalSpace G).map
      ((trivialTorsorFunctor G).map f.base))).obj (unitLabel (s.sec z.base)))
    exact ⟨m⟩
  let K (y : StackActionQuotientTotal G A) := SchemeActionLabels G ((torsorTotalSpace G).obj y.base)
  let R (y : StackActionQuotientTotal G A) (k l : K y) := k ⟶ l
  let x (y : StackActionQuotientTotal G A) (k : K y) : A.action.Grothendieck := y.fiber.val.obj k
  let push {y y' : StackActionQuotientTotal G A} (f : y ⟶ y') (k : K y) : K y' :=
    (schemeActionLabelsMap G ((torsorTotalSpace G).map f.base)).obj k
  let e {y y' : StackActionQuotientTotal G A} (f : y ⟶ y') (k : K y) :
      x y k ⟶ x y' (push f k) := totalFiberApp G f k
  let r (y : StackActionQuotientTotal G A) {k l : K y} (m : R y k l) : x y k ⟶ x y l := y.fiber.val.map m
  have he : ∀ {y y' : StackActionQuotientTotal G A} (f : y ⟶ y') (k : K y), IsIso (e f k) :=
    fun {_ _} f k => totalFiberApp_isIso_of_groupoid G A X.property.1 f k
  have step := markedLabelFamilyComponents Φ U N.functor K R x (@r) (@push) (@e)
  let c : ∀ y (k : K y), Φ.obj (op (x y k)) ⟶ y := b
  have hl : ∀ y {k l : K y} (m : R y k l), Φ.map (r y m).op ≫ c y k = c y l := by
    intro y k l m
    exact markedCompTransport (Φ.map (y.fiber.val.map m).op) (b y k) (b y l)
      (Φ.map (r y m).op) (c y k) (c y l)
      rfl rfl rfl (HEq.refl _) (HEq.refl _) (HEq.refl _) (hbLab y m)
  have hq : ∀ {y y' : StackActionQuotientTotal G A} (f : y ⟶ y') (k : K y),
      Φ.map (e f k).op ≫ c y k ≫ f = c y' (push f k) := by
    intro y y' f k
    exact markedTripleTransport (Φ.map (totalFiberApp G f k).op) (b y k) f
      (b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map f.base)).obj k))
      (Φ.map (e f k).op) (c y k) f (c y' (push f k))
      rfl rfl rfl rfl (HEq.refl _) (HEq.refl _) (HEq.refl _) (HEq.refl _) (hbQuot f k)
  let i : ∀ w, x (N.functor.obj w) (k w) ≅ U.obj (op w) := mk
  have step2 := step c (@hl) (@hq) (@he) k i hb hh
  have hc := step2 (@hrel)
  refine hc.elim fun j hj => ⟨j, fun w => ?_⟩
  have hh : s.sec w.base ≫ ((torsorTotalSpace G).map (eqToHom (Functor.congr_obj N.functor_forget w).symm)).hom = s.sec w.base := by
    rw [eqToHom_refl, (torsorTotalSpace G).map_id]
    exact Category.comp_id _
  refine ⟨k w, ?_, i w, hvert w, hj w⟩
  rw [hh]
end HodgeAtoms

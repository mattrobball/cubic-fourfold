module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartEvaluation
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedTriangle
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.commonChart
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public section
open CategoryTheory Opposite AlgebraicGeometry Limits
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The marked chart used for evaluation is fully faithful. A map of
split torsors determines its labelled arrow by evaluation at the source mark. -/
theorem markedChart_fullyFaithful {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (l : ∀ z : A.action.Grothendieck,
      SchemeActionLabels G ((torsorTotalSpace G).obj (Φ.obj (op z)).base))
    (i : ∀ z, (Φ.obj (op z)).fiber.val.obj (l z) ≅ z)
    (base : ∀ z, (l z).base = z.base)
    (initial : ∀ z, IsInitial (l z))
    (split : ∀ z, ∃ s : (Φ.obj (op z)).base.base ⟶ ((torsorTotalSpace G).obj (Φ.obj (op z)).base).X,
        s ≫ (Φ.obj (op z)).base.fiber.π = 𝟙 _)
    (vert : ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (𝟙 z.base) (i z).hom)
    (lift : ∀ {z z' : A.action.Grothendieck} (h : z ⟶ z'),
        ∃ a : l z ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map h.op).base)).obj (l z'),
          a.base = eqToHom (base z) ≫ h.base ≫ eqToHom (base z').symm ∧
          ((i z).hom ≫ h ≫ (i z').inv) ≫ (Functor.Fiber.fiberInclusion.map
            (Φ.map h.op).fiber).app (l z') = (Φ.obj (op z)).fiber.val.map a) :
    Φ.Full ∧ Φ.Faithful := by
  let P := Pseudofunctor.Grothendieck.forget A.action
  have hi (z) : P.map (i z).hom =
      eqToHom ((Functor.congr_obj (Φ.obj (op z)).fiber.property (l z)).trans (base z)) := by
    have := vert z
    rw [IsHomLift.fac' P (𝟙 z.base) (i z).hom, Category.id_comp, eqToHom_trans]
  have invert {x y : StackActionQuotientTotal G A} (m : x ⟶ y) k :
      IsIso (totalFiberApp G m k) := by
    apply grothendieckIsoOfBaseIso (action_fiber_isGroupoid A hF)
    obtain ⟨_, H⟩ := totalFiberApp_base_eq G m k
    rw [H]
    infer_instance
  have key {x y : A.action.Grothendieck} (m : Φ.obj (op x) ⟶ Φ.obj (op y))
      (a : l y ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj (l x))
      (h : y ⟶ x)
      (e : ((i y).hom ≫ h ≫ (i x).inv) ≫ totalFiberApp G m (l x) =
        (Φ.obj (op y)).fiber.val.map a) :
      Φ.map h.op = m := by
    obtain ⟨d, hd, hd'⟩ := lift h
    rw [← totalFiberApp_def] at hd'
    have eq : d.base = a.base := by
      let V := (Φ.obj (op y)).fiber.val
      have hh := congrArg P.map e
      obtain ⟨u, hu⟩ := totalFiberApp_base_eq G m (l x)
      change P.map (totalFiberApp G m (l x)) = eqToHom u at hu
      have iv : P.map (i x).inv = eqToHom ((Functor.congr_obj (Φ.obj (op x)).fiber.property (l x)).trans (base x)).symm := by
        rw [← cancel_epi (P.map (i x).hom), ← P.map_comp, Iso.hom_inv_id, P.map_id, hi,
          eqToHom_trans, eqToHom_refl]
      have ha := Functor.congr_hom (Φ.obj (op y)).fiber.property a
      change P.map (V.map a) = _ at ha
      change P.map _ = P.map (V.map a) at hh
      rw [P.map_comp, P.map_comp, P.map_comp, hi, iv, hu, ha] at hh
      rw [hd]
      apply (cancel_epi (eqToHom (Functor.congr_obj (Φ.obj (op y)).fiber.property (l y)))).1
      apply (cancel_mono (eqToHom (Functor.congr_obj (Φ.obj (op y)).fiber.property ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj (l x))).symm)).1
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using! hh
    obtain ⟨w, hw⟩ := label_target_unique d a rfl (by rw [eqToHom_refl, Category.comp_id, eq])
    obtain ⟨s, hs⟩ := split x
    refine quotientTotal_ext_at_initial hF (initial x) ((i y).hom ≫ h ≫ (i x).inv)
      _ _ (torsor_ext_at_initial_label _ _ (initial x) s hs w) w ?_
    rw [← totalFiberApp_def, ← totalFiberApp_def, ← Category.assoc, hd', e, ← hw,
      Functor.map_comp, eqToHom_map]
  constructor
  · constructor
    intro x y m
    let a := (initial y.unop).to ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj (l x.unop))
    have := invert m (l x.unop)
    let h := (i y.unop).inv ≫ (Φ.obj y).fiber.val.map a ≫ inv (totalFiberApp G m (l x.unop)) ≫ (i x.unop).hom
    refine ⟨h.op, key m a h ?_⟩
    simp only [h, Category.assoc, Iso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  · constructor
    intro x y f g e
    have recov (h : y.unop ⟶ x.unop) (he : Φ.map h.op = Φ.map f) :
        ((i y.unop).hom ≫ h ≫ (i x.unop).inv) ≫ totalFiberApp G (Φ.map f) (l x.unop) =
          (Φ.obj y).fiber.val.map ((initial y.unop).to
            ((schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f).base)).obj (l x.unop))) := by
      rw [← he]
      obtain ⟨a, _, ha⟩ := lift h
      rw [← (initial y.unop).hom_ext a ((initial y.unop).to _), totalFiberApp_def]
      exact ha
    have := invert (Φ.map f) (l x.unop)
    apply Quiver.Hom.unop_inj
    apply (cancel_epi (i y.unop).hom).1
    apply (cancel_mono (i x.unop).inv).1
    apply (cancel_mono (totalFiberApp G (Φ.map f) (l x.unop))).1
    simpa only [Category.assoc] using (recov f.unop rfl).trans (recov g.unop e.symm).symm

/-- The chart underlying torsor evaluation covers every equivariant object
on a torsor with a section. -/
theorem markedChart_split_image {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y)
    (proj : Φ ⋙ stackActionQuotientProjection G A =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S))
    (hb : ∀ y k, HEq (b y k).base.base (k.fiber.down.as ≫ y.base.fiber.π))
    (y : StackActionQuotientTotal G A)
    (s : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X)
    (hs : s ≫ y.base.fiber.π = 𝟙 _) : Φ.essImage y := by
  let k := unitLabel (Q := (torsorTotalSpace G).obj y.base) s
  let z := op (y.fiber.val.obj k)
  let m : Φ.obj z ⟶ y := b y k
  have H : (Φ.obj z).base.base = y.base.base :=
    (Functor.congr_obj proj z).trans
      (congrArg (fun u => u.base.unop) (Functor.congr_obj y.fiber.property k))
  have aux {U V : Over S} (e : U = V) (f : U ⟶ V) (h : HEq f (𝟙 V)) : IsIso f := by
    subst V
    rw [eq_of_heq h]
    infer_instance
  let Q := quotientSlice G.X (Over.mk (𝟙 S))
  let R := ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
    (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor'
  have hQ : ∀ c, IsGroupoid (Q.obj c) := fun c =>
    inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) c.as.unop))
  have hR : ∀ c, IsGroupoid (R.obj c) := fun c =>
    coherentEquivariantMapFibreGroupoid G A hF ((torsorTotalSpace G).obj c.as.unop)
  have : IsIso ((Pseudofunctor.CoGrothendieck.forget Q).map m.base) :=
    aux H m.base.base ((hb y k).trans (heq_of_eq hs))
  have : IsIso ((Pseudofunctor.CoGrothendieck.forget R).map m) :=
    Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget Q) ((Pseudofunctor.CoGrothendieck.forget Q).map m.base) m.base
  have : IsIso m := Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget R) ((Pseudofunctor.CoGrothendieck.forget R).map m) m
  exact ⟨z, ⟨asIso m⟩⟩

end HodgeAtoms.Stack

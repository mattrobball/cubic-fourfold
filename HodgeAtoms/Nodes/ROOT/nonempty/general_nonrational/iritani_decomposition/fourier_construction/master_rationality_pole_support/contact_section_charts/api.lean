module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_label_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_curve_arrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_section_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_sections.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.curve_forgetting_reindex
import all HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import all HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_curve_square.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry Limits MarkedCurveSections TorsorCoconeDescent
local notation "S" => Spec (CommRingCat.of ℂ)
theorem contact_section_charts
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over)) :
    letI := degreeStableMapProperty_isClosed X n β
    let A := degreeStableMapCoherentAction X T hT n β
    let B := A.restrictGroup (yonedaGrp.map (𝟙 T))
    let C := prestableCurveStack n S
    ∀ (hC : (∀ u : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨u⟩)) ∧ C.IsStack (Scheme.fppfTopology.over S)),
    let Z : FppfSliceStack S := ⟨C,hC⟩
    letI : ∀ u, IsGroupoid (C.obj u) := fun u => hC.1 u.as
    let U := contact_reverse_functor C ⋙ coGrothendieckPrecomp (Over.forget S) (markedCurveStack n)
    let c := stableMapLabelledCurveForgettingWitness X T hT n β
    let α := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 T))
      (A := A) (A' := trivialCoherentAction (yonedaGrp.obj T) C) c
    let K := Pseudofunctor.Grothendieck.map α ⋙ coconeForgetLabels (𝟙 T) Z
    ∀ {Y : Type*} [Category* Y] (W : Y ⥤ StackActionQuotientTotal T B)
      (M : Y ⥤ (markedCurveStack n).CoGrothendieck)
      (χ : ∀ y, (W.obj y).base.base.left ≅ (M.obj y).base),
    let L := fun t => SchemeActionLabels T ((torsorTotalSpace T).obj (W.obj t).base)
    let E := fun t (l : L t) (x : B.action.obj ⟨l.base⟩) =>
      (⟨l.base,x⟩ : B.action.Grothendieck) = (W.obj t).fiber.val.obj l
    (∃ k : ∀ t (l : L t) (x : B.action.obj ⟨l.base⟩), E t l x →
          (U.obj (op (K.obj ⟨l.base,x⟩)) ⟶ M.obj t),
      (∀ t (l : L t) x (hx : E t l x),
        let s : l.base.base.unop ⟶ ((torsorTotalSpace T).obj (W.obj t).base).X := l.fiber.down.as
        HEq (k t l x hx).base ((s ≫ (W.obj t).base.fiber.π).left ≫ (χ t).hom)) ∧
      ∀ {t t' : Y} (m : t ⟶ t') (l : L t) (r : L t')
        (a : r ⟶ (schemeActionLabelsMap T ((torsorTotalSpace T).map (W.map m).base)).obj l)
        x (hx : E t' r x) y (hy : E t l y),
        ∃ f : (⟨r.base,x⟩ : B.action.Grothendieck) ⟶ ⟨l.base,y⟩, f.base = a.base ∧
          U.map (K.map f).op ≫ k t' r x hx = k t l y hy ≫ M.map m) →
      ContactSectionCharts T X.over W M χ (fun y r => (coherentEquivariantMap_at T B
        ((torsorTotalSpace T).obj (W.obj y).base) (W.obj y).base.base r (W.obj y).fiber).obj) := by
  dsimp only
  intro hC JY inst W M χ hk'
  obtain ⟨k,hk,hn⟩ := hk'
  letI := degreeStableMapProperty_isClosed X n β
  let B := (degreeStableMapCoherentAction X T hT n β).restrictGroup (yonedaGrp.map (𝟙 T))
  let Y := JY
  let R := fun y : Y => (W.obj y).base.base ⟶ ((torsorTotalSpace T).obj (W.obj y).base).X
  let z : ∀ y, R y → (degreeStableMapProperty X n β).fullsubcategory.obj ⟨op (W.obj y).base.base⟩ :=
      fun y (r : R y) => coherentEquivariantMap_at T B
      ((torsorTotalSpace T).obj (W.obj y).base) (W.obj y).base.base r (W.obj y).fiber
  let J := (yonedaGrp.obj T).singleObjSection.toFunctor
  let Ls := fun y (r : R y) =>
      (⟨J.obj (op (W.obj y).base.base), ⟨⟨r⟩⟩⟩ :
        SchemeActionLabels T ((torsorTotalSpace T).obj (W.obj y).base))
  have hx := fun y (r : R y) => contact_label_fibre B _ (W.obj y).fiber
    (W.obj y).base.base r (z y r) HEq.rfl
  let u := fun y (r : R y) => k y (Ls y r) (z y r) (hx y r)
  have hb : ∀ y (r : R y), r ≫ (W.obj y).base.fiber.π = 𝟙 _ →
      (u y r).base = (χ y).hom := by
    intro y r hr
    refine (eq_of_heq (hk y (Ls y r) (z y r) (hx y r))).trans ?_
    change (r ≫ (W.obj y).base.fiber.π).left ≫ (χ y).hom = _
    rw [hr, Over.id_left, Category.id_comp]
  have hI := fun y (r : R y) (hr : r ≫ (W.obj y).base.fiber.π = 𝟙 _) =>
    contact_spaces_iso (u y r) (χ y) (hb y r hr)
  refine ⟨fun y r hr => @asIso _ _ _ _ _ (hI y r hr).1, ?_, ?_, ?_⟩
  · exact fun y r hr => (hI y r hr).2.1
  · exact fun y r hr => (hI y r hr).2.2
  · intro w y a r hr s hs g q hq
    obtain ⟨f,hf,hsq⟩ := hn a (Ls w s) (Ls y r) q (z y r) (hx y r) (z w s) (hx w s)
    have hstep := contact_curve_square X T hT n β hC (W.map a).base.base g
      (z y r) (z w s) f (hf.trans hq) (k y (Ls y r) (z y r) (hx y r))
      (k w (Ls w s) (z w s) (hx w s)) (M.map a)
      ((contact_spaces n).map (u y r)) ((contact_spaces n).map (u w s))
    refine hstep ?_ HEq.rfl HEq.rfl
    dsimp only [Ls, J] at hsq ⊢
    exact hsq

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_reverse_square
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_label_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_shrink_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_curve_projection.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry Limits MarkedCurveSections TorsorCoconeDescent
local notation "S" => Spec (CommRingCat.of ℂ)
theorem contact_curve_arrow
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
    let J := (yonedaGrp.obj T).singleObjSection.toFunctor
    ∀ {V W : Over S} (a : W ⟶ V) (g : W ⟶ T.X)
      (z : (degreeStableMapProperty X n β).fullsubcategory.obj ⟨op V⟩)
      (w : (degreeStableMapProperty X n β).fullsubcategory.obj ⟨op W⟩)
      (f : (⟨J.obj (op V), z⟩ : B.action.Grothendieck) ⟶ ⟨J.obj (op W), w⟩),
      f.base = ⟨a.op,g⟩ →
      ∃ (p : w.obj.of.obj.curve.total ⟶ z.obj.of.obj.curve.total)
        (m : w.obj.of.obj.curve.total ⟶ pullback X.over.hom W.hom),
      HEq ((contact_spaces n).map (U.map (K.map f).op)) (yoneda.map p) ∧
      m ≫ pullback.snd X.over.hom W.hom = w.obj.of.obj.curve.toBase ∧
      m ≫ pullback.fst X.over.hom W.hom = p ≫ z.obj.of.obj.map ≫ pullback.fst X.over.hom V.hom ∧
      m ≫ ((TargetPresheafAction.ofModObj T X.over).act W g).hom = w.obj.of.obj.map := by
  intro A B C hC Z U c α K J V W a g z w f hf
  obtain ⟨b,i⟩ := f
  change b = _ at hf
  subst b
  let G := TargetPresheafAction.ofModObj T X.over
  let H := Grothendieck.map
    (Functor.whiskerRight (yonedaGrp.map (𝟙 T)) (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  let b : J.obj (op V) ⟶ J.obj (op W) := ⟨a.op,g⟩
  let g' := (yonedaGrp.obj T).singleObjFiber (H.map b)
  have hg : g' = g := by
    have h := CategoryTheory.Functor.singleObjFiber_map_whiskerRight
      (F := yonedaGrp.obj T) (F' := yonedaGrp.obj T) (𝟭 (Over S)ᵒᵖ)
      (show (𝟭 (Over S)ᵒᵖ) ⋙ yonedaGrp.obj T ⟶ yonedaGrp.obj T from yonedaGrp.map (𝟙 T)) b
    refine h.trans ?_
    rw [yonedaGrp.map_id]
    exact (yonedaGrp.obj T).singleObjFiber_def b
  let j : (markedMapPull X.over.hom n a ⋙ markedMapPostcompAct G n W g').obj z.obj ⟶ w.obj := i.hom
  obtain ⟨m,h₁,h₂,h₃⟩ := contact_label_map (Y := X.over) G a g' z.obj w.obj j
  rw [hg] at h₃
  refine ⟨j.iso.inv.hom.curve.hom ≫ pullback.fst z.obj.of.obj.curve.toBase a.left, m, ?_, h₁,h₂,h₃⟩
  let f : (⟨J.obj (op V), z⟩ : B.action.Grothendieck) ⟶ ⟨J.obj (op W), w⟩ := ⟨⟨a.op,g⟩, i⟩
  exact contact_curve_projection X T hT n β hC z w f

end HodgeAtoms.Stack

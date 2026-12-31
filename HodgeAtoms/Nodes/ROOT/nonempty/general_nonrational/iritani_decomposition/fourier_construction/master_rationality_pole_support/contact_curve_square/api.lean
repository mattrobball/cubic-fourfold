module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_curve_arrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces_square
import all HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import all HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry Limits MarkedCurveSections TorsorCoconeDescent
local notation "S" => Spec (CommRingCat.of ℂ)
theorem contact_curve_square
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
      ∀ {x y : (markedCurveStack n).CoGrothendieck}
        (i : U.obj (op (K.obj ⟨J.obj (op V), z⟩)) ⟶ y)
        (j : U.obj (op (K.obj ⟨J.obj (op W), w⟩)) ⟶ x)
        (b : x ⟶ y) (i' : yoneda.obj z.obj.of.obj.curve.total ⟶ (contact_spaces n).obj y)
        (j' : yoneda.obj w.obj.of.obj.curve.total ⟶ (contact_spaces n).obj x),
        U.map (K.map f).op ≫ i = j ≫ b →
        HEq ((contact_spaces n).map i) i' → HEq ((contact_spaces n).map j) j' →
      ∃ (p : w.obj.of.obj.curve.total ⟶ z.obj.of.obj.curve.total)
        (m : w.obj.of.obj.curve.total ⟶ pullback X.over.hom W.hom),
      yoneda.map p ≫ i' = j' ≫ (contact_spaces n).map b ∧
      m ≫ pullback.snd X.over.hom W.hom = w.obj.of.obj.curve.toBase ∧
      m ≫ pullback.fst X.over.hom W.hom = p ≫ z.obj.of.obj.map ≫ pullback.fst X.over.hom V.hom ∧
      m ≫ ((TargetPresheafAction.ofModObj T X.over).act W g).hom = w.obj.of.obj.map := by
  intro A B C hC Z U c α K J V W a g z w f hf x y i j b i' j' h hi hj
  obtain ⟨p,m,hp,hm⟩ := contact_curve_arrow X T hT n β hC a g z w f hf
  refine ⟨p,m,?_,hm⟩
  have hi' : (contact_spaces n).map i = i' := eq_of_heq hi
  have hj' : (contact_spaces n).map j = j' := eq_of_heq hj
  subst i' j'
  exact contact_spaces_square h (yoneda.map p) hp

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_pullHom
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom_self
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom_comp
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

open Pseudofunctor.CoGrothendieck

/-- The transported descent datum for P over cartesian lifts, assembled from
its objects, morphisms and coherence lemmas. -/
@[expose, blueprint "transported_p_datum"]
public def transportedDatum {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D) :
    P.DescentData (fun (f : R.arrows.category) => cartesianLift x f.obj.hom) where
  obj i := transportedObj X P R D x e i
  hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := transportedHom X P R D x e Y q i₁ i₂ f₁ f₂ hf₁ hf₂
  pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := transportedPullHom X P R D x e g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
  hom_self Y q i g hg := transportedHomSelf X P R D x e q i g hg
  hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := transportedHomComp X P R D x e q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃

end HodgeAtoms.Stack

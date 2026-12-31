module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_object_from_p_datum
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_cartesian_sieve_covering
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

open Pseudofunctor.CoGrothendieck

/-- A morphism with base `g ≫ m` into a cartesian lift domain factors through the
cartesian lift. -/
private theorem exists_factor_cartesianLift {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}) {Y Z : X.CoGrothendieck}
    {W : C} (m : W ⟶ Y.base) (g : Z.base ⟶ W) (φ' : Z ⟶ Y) (hφ : φ'.base = g ≫ m) :
    ∃ χ : Z ⟶ domainCartesianLift Y.fiber m, χ ≫ cartesianLift Y.fiber m = φ' ∧ χ.base = g := by
  haveI : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget X) (g ≫ m) φ' := by
    rw [← hφ]
    exact Functor.IsHomLift.map φ'
  refine ⟨homCartesianLift m g φ', ?_, rfl⟩
  ext <;> simp [homCartesianLift, hφ]

/-- probe the comp-pseudofunctor map identification. -/
private theorem probe_comp_map {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {Yb : C} {v₁ v₂ : X.obj ⟨op Yb⟩} (w : v₁ ⟶ v₂) :
    ((ι X Yb).op.toPseudofunctor.comp P).map w.op.toLoc =
      P.map ((ι X Yb).map w).op.toLoc := rfl




/-- Effectiveness of total descent when its base datum is already effective. -/
@[blueprint "total_stack_ess_surj_fixed_base"]
theorem totalStackEssSurj_fixedBase {C : Type uc} [Category.{vc} C]
    (K : GrothendieckTopology C)
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (hP : P.IsStack ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K))
    {S : C} (R : Sieve S) (hR : R ∈ K S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D) :
    ∃ M : (totalStack P).obj ⟨op S⟩,
      Nonempty (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj M ≅ D) := by
  have hCover := totalStack_cartesianSieveCovering K X R hR x
  haveI : P.IsStack ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K) := hP
  have hIsStackFor : P.IsStackFor (Presieve.ofArrows (fun (f : R.arrows.category) => domainCartesianLift x f.obj.hom) (fun (f : R.arrows.category) => cartesianLift x f.obj.hom)) :=
    P.isStackFor _ hCover
  have hEq : (P.toDescentData (fun (f : R.arrows.category) => cartesianLift x f.obj.hom)).IsEquivalence := by
    rw [← Pseudofunctor.isStackFor_ofArrows_iff]
    exact hIsStackFor
  haveI : (P.toDescentData (fun (f : R.arrows.category) => cartesianLift x f.obj.hom)).IsEquivalence := hEq
  have hEss : (P.toDescentData (fun (f : R.arrows.category) => cartesianLift x f.obj.hom)).EssSurj := inferInstance
  obtain ⟨M0, ⟨iso⟩⟩ := hEss.mem_essImage (transportedDatum X P R D x e)
  exact totalObjectFromPDatum X P R D x e M0 iso

end HodgeAtoms.Stack

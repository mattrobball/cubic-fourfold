module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v u

/-- For a Grothendieck topology `J` on `C` and a `J`-sheaf of sets `F`, the discrete
pseudofunctor `CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F` is a `J`-stack. -/
@[blueprint "def.stack_layer.discrete_is_stack"]
theorem presheafPseudofunctor_isStack {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F : Cᵒᵖ ⥤ Type w) (hF : Presieve.IsSheaf J F) :
    (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).IsStack J := by
  have hs : ∀ {T : C} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj (.mk (op T))} (a b : M ⟶ N), a = b :=
    fun a b => Subsingleton.elim a b
  have pre : (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).IsPrestack J := by
    refine ⟨fun {T} M N => ?_⟩
    rw [isSheaf_iff_isSheaf_of_type]
    intro Z R hR x _
    have hR' : Sieve.overEquiv Z R ∈ J Z.left :=
      (GrothendieckTopology.mem_over_iff _ _).1 hR
    have key : F.map Z.hom.op (pt F M) = F.map Z.hom.op (pt F N) := by
      refine (hF _ hR').isSeparatedFor.ext fun Y g hg => ?_
      have := hom_eq F (x (Over.homMk g rfl : Over.mk (g ≫ Z.hom) ⟶ Z)
        ((Sieve.overEquiv_iff R g).1 hg))
      change F.map (g ≫ Z.hom).op (pt F M) = F.map (g ≫ Z.hom).op (pt F N) at this
      simpa using this
    exact ⟨homOfEq F key, fun _ _ _ => hs _ _, fun _ _ => hs _ _⟩
  refine { toIsPrestack := pre, essSurj_of_sieve := fun {T} R hR => ⟨fun D => ?_⟩ }
  let x : Presieve.FamilyOfElements F R.arrows := fun Y g hg =>
    pt F (D.obj (Presieve.categoryMk R.arrows g hg))
  have hx : x.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    exact hom_eq F (D.hom (g₁ ≫ f₁) (i₁ := Presieve.categoryMk R.arrows f₁ h₁)
      (i₂ := Presieve.categoryMk R.arrows f₂ h₂) g₁ g₂ rfl e.symm)
  obtain ⟨t, ht, -⟩ := hF R hR x hx
  let t' : (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj (.mk (op T)) :=
    (show ULift.{w + 1} (Discrete (F.obj (op T))) from ⟨⟨t⟩⟩)
  refine ⟨t', ⟨Pseudofunctor.DescentData.isoMk (fun i => ?_)
    (fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _)⟩⟩
  have h : pt F (((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).map i.obj.hom.op.toLoc).toFunctor.obj t') =
      pt F (D.obj i) := ht i.obj.hom i.property
  exact ⟨homOfEq F h, homOfEq F h.symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end HodgeAtoms.Stack

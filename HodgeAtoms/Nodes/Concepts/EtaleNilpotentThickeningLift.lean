module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningObjectLift
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningMapLift

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Topological invariance of the étale site: a nilpotent closed immersion
induces a functorial étale lift, with a Cartesian comparison to each original
étale scheme and comparison maps natural in the étale scheme. -/
@[blueprint "change.07b87098ce49b0547a916ca0"]
theorem exists_etale_nilpotent_thickening_lift
    {X₀ X : Scheme} (j : X₀ ⟶ X) [IsClosedImmersion j]
    (h_nilpotent : IsNilpotent (Scheme.Hom.ker j)) :
    ∃ (lift : X₀.Etale ⥤ X.Etale)
      (comparison : ∀ V : X₀.Etale, V.left ⟶ (lift.obj V).left),
      (∀ V : X₀.Etale,
        IsPullback (comparison V) V.hom (lift.obj V).hom j) ∧
      ∀ {V W : X₀.Etale} (i : V ⟶ W),
        i.left ≫ comparison W = comparison V ≫ (lift.map i).left := by
  have h_lift :
      ∀ V : X₀.Etale, ∃ (W : X.Etale) (c : V.left ⟶ W.left),
        IsPullback c V.hom W.hom j := by
    intro V
    exact exists_etale_nilpotent_thickening_object_lift j h_nilpotent V
  classical
  let obj : X₀.Etale → X.Etale := fun V => Classical.choose (h_lift V)
  let comparison : ∀ V : X₀.Etale, V.left ⟶ (obj V).left :=
    fun V => Classical.choose (Classical.choose_spec (h_lift V))
  have h_cartesian (V : X₀.Etale) :
      IsPullback (comparison V) V.hom (obj V).hom j :=
    Classical.choose_spec (Classical.choose_spec (h_lift V))
  have h_arrow {V W : X₀.Etale} (i : V ⟶ W) :
      ∃! k : obj V ⟶ obj W, i.left ≫ comparison W = comparison V ≫ k.left :=
    existsUnique_etale_nilpotent_thickening_map_lift j h_nilpotent i
      (comparison V) (comparison W) (h_cartesian V) (h_cartesian W)
  let lift : X₀.Etale ⥤ X.Etale :=
    { obj := obj
      map := fun {V W} i => Classical.choose (h_arrow i)
      map_id := by
        intro V
        apply (h_arrow (𝟙 V)).unique
          (Classical.choose_spec (h_arrow (𝟙 V))).1
        change 𝟙 V.left ≫ comparison V = comparison V ≫ 𝟙 (obj V).left
        simp only [Category.id_comp, Category.comp_id]
      map_comp := by
        intro V W Z i k
        apply (h_arrow (i ≫ k)).unique
          (Classical.choose_spec (h_arrow (i ≫ k))).1
        let fi := Classical.choose (h_arrow i)
        let fk := Classical.choose (h_arrow k)
        have hfi : i.left ≫ comparison W = comparison V ≫ fi.left :=
          (Classical.choose_spec (h_arrow i)).1
        have hfk : k.left ≫ comparison Z = comparison W ≫ fk.left :=
          (Classical.choose_spec (h_arrow k)).1
        change i.left ≫ k.left ≫ comparison Z = comparison V ≫ (fi ≫ fk).left
        calc
          i.left ≫ k.left ≫ comparison Z = i.left ≫ (comparison W ≫ fk.left) := by
            rw [hfk]
          _ = (i.left ≫ comparison W) ≫ fk.left := by
            rw [← Category.assoc]
          _ = (comparison V ≫ fi.left) ≫ fk.left := by rw [hfi]
          _ = comparison V ≫ (fi ≫ fk).left := by
            simp only [Category.assoc]
            rfl }
  refine ⟨lift, comparison, h_cartesian, ?_⟩
  intro V W i
  exact (Classical.choose_spec (h_arrow i)).1

end HodgeAtoms

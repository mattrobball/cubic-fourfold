module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.module_pullback_transport
public section
open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme.Modules
namespace HodgeAtoms.Stack

/-- A functional on a pulled back differential gives the same evaluations
on the restricted sections after an invertible change of its target. -/
theorem coneSpecialization_tangentValue
    {X Y Z : Scheme.{0}} (h : Y ⟶ X) (t : Z ⟶ Y) (u : Z ⟶ X) (hu : t ≫ h = u)
    {M V : X.Modules} {N W : Y.Modules}
    (d : M ⟶ V) (d' : N ⟶ W) (q : (pullback h).obj M ⟶ N)
    (e : (pullback h).obj V ≅ W) (he : q ≫ d' = (pullback h).map d ≫ e.hom)
    (v : (pullback u).obj V ⟶ 𝟙_ Z.Modules) :
    ∃ v' : (pullback t).obj W ⟶ 𝟙_ Z.Modules, ∀ w : Γ(M, ⊤),
      ((pullback u).map d ≫ v).app ⊤ (u.pullbackSections M ⊤ w) =
      ((pullback t).map d' ≫ v').app ⊤
        (t.pullbackSections N ⊤ (q.app ⊤ (h.pullbackSections M ⊤ w))) := by
  subst u
  refine ⟨(pullback t).map e.inv ≫ (pullbackComp t h).hom.app V ≫ v, ?_⟩
  intro w
  let y := t.pullbackSections ((pullback h).obj M) ⊤ (h.pullbackSections M ⊤ w)
  have hh : (pullbackComp t h).hom.app M ≫ (pullback (t ≫ h)).map d ≫ v =
      (pullback t).map q ≫ (pullback t).map d' ≫ (pullback t).map e.inv ≫
        (pullbackComp t h).hom.app V ≫ v := by
    rw [← Category.assoc, ← (pullbackComp t h).hom.naturality, Category.assoc]
    rw [← Category.assoc ((pullback t).map q), ← (pullback t).map_comp, he,
      (pullback t).map_comp, Category.assoc, ← Category.assoc ((pullback t).map e.hom),
      ← (pullback t).map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hw := congrArg (fun m => m.app ⊤ y) hh
  change ((pullback (t ≫ h)).map d ≫ v).app ⊤ (((pullbackComp t h).hom.app M).app ⊤ y) =
    ((pullback t).map d' ≫ (pullback t).map e.inv ≫ (pullbackComp t h).hom.app V ≫ v).app ⊤ (((pullback t).map q).app ⊤ y) at hw
  dsimp only [y] at hw
  erw [t.pullbackSections_naturality _ ⊤ q, ← pullbackSections_comp_apply t h M w] at hw
  exact hw
end HodgeAtoms.Stack

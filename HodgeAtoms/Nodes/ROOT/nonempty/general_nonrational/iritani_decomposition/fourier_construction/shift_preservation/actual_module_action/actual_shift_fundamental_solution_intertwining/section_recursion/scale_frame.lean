module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.frame_comparison
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public section
open AlgebraicGeometry CategoryTheory Scheme.Modules
namespace HodgeAtoms
variable {A B C D S : Scheme.{0}} {π : A ⟶ B} {y : A ⟶ S} {c : B ⟶ C} {p : S ⟶ D}
  {M : C.Modules} {N : D.Modules} {L T : B.Modules} {U : S.Modules}

/-- Evaluate a comparison on a single basis vector. The two changes of
pullback order reduce to the base comparison and the identity pullback. -/
theorem seidelBasisFrameValue
    (e : (pullback (π ≫ c)).obj M ≅ (pullback (y ≫ p)).obj N)
    (g : (pullback π).obj T ≅ (pullback y).obj ((pullback p).obj N))
    (l : (pullback π).obj L ≅ (pullback y).obj U)
    (i : L ⟶ T) (j : U ⟶ (pullback p).obj N)
    (hg : (pullback π).map i ≫ g.hom = l.hom ≫ (pullback y).map j)
    (u : S ⟶ A) {x : S ⟶ B} (hu : u ≫ π = x) (hy : u ≫ y = 𝟙 S)
    (hx : u ≫ π ≫ c = x ≫ c) (hp : u ≫ y ≫ p = p) :
    let F := g ≪≫ (pullbackComp y p).app N ≪≫ e.symm ≪≫ ((pullbackComp π c).app M).symm
    (pullback x).map i ≫ (pointedFrameValue F u hu hu).hom ≫
        ((pullbackComp x c).app M).hom ≫ (pointedFrameValue e u hx hp).hom =
      (pointedFrameValue l u hu hy).hom ≫ (pullbackId S).hom.app U ≫ j := by
  intro F
  have h1 := pointedFrameValue_pullbackComp u hu c M hx rfl
  have h2 := pointedFrameValue_pullbackComp u hy p N hp (Category.id_comp _)
  have a : (pointedFrameValue ((pullbackComp π c).app M) u hu hx).hom =
      ((pullbackComp x c).app M).hom := by
    rw [h1]
    simp [pullbackCongr]
  have b : (pointedFrameValue ((pullbackComp y p).app N) u hy hp).hom =
      (pullbackId S).hom.app ((pullback p).obj N) := by
    rw [h2]
    exact Stacks.Modules.pullbackComp_id_left_hom_app p N
  unfold F
  rw [pointedFrameValue_trans g u hu hy, pointedFrameValue_trans _ u hy hp,
    pointedFrameValue_trans _ u hp hx, pointedFrameValue_symm, pointedFrameValue_symm,
    ← a]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [← Category.assoc, pointedFrameValue_square u hu hy l g i j hg, Category.assoc, b]
  exact congrArg ((pointedFrameValue l u hu hy).hom ≫ ·) ((pullbackId S).hom.naturality j)

/-- The reciprocal scalar of a line frame cancels the eigenvalue of the
translation on the corresponding basis vector. -/
theorem seidelScaleCancel {X Y Z V : S.Modules}
    (a b : X ⟶ Y) (e : Y ≅ Z) (d : Z ⟶ Z) (j : V ⟶ Z) (l : X ⟶ V)
    (s t : Γ(S, ⊤)) (h : s * t = 1)
    (ha : a ≫ e.hom ≫ d = l ≫ j)
    (hb : b ≫ e.hom = l ≫ globalSectionsSmul V t ≫ j)
    (hd : j ≫ d = globalSectionsSmul V s ≫ j) [Mono d] : a = b := by
  apply (cancel_mono e.hom).mp
  apply (cancel_mono d).mp
  rw [Category.assoc, ha, hb, Category.assoc, Category.assoc, hd,
    ← Category.assoc (globalSectionsSmul V t), ← globalSectionsSmul_mul, h,
    globalSectionsSmul_one, Category.id_comp]

end HodgeAtoms

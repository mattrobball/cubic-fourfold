module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_differential
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.DifferentialSections

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry.Scheme Stacks.AlgebraicGeometry.Scheme.Hom
namespace HodgeAtoms

variable {A B C X Y Z T U : Scheme.{0}}

/-- The identity square induces the identity on generalized cotangent fibres. -/
theorem pointedRelativeDifferential_id (x : T ⟶ X) (p : X ⟶ A) :
    pointedRelativeDifferential x x (𝟙 X) p p (𝟙 A) (by simp) (Category.comp_id x) = 𝟙 _ := by
  have := isIso_pointedRelativeDifferential x x (𝟙 X) p p (𝟙 A)
    (IsPullback.id_horiz p) (Category.comp_id x)
  apply (cancel_epi (pointedRelativeDifferential x x (𝟙 X) p p (𝟙 A)
    (IsPullback.id_horiz p).w (Category.comp_id x))).mp
  rw [Category.comp_id]
  exact pointedRelativeDifferential_comp x x x (𝟙 X) (𝟙 X) (𝟙 X) p p p (𝟙 A) (𝟙 A) (𝟙 A)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Two cartesian squares over a common source identify the relative cotangent
fibres. On a test point admitting a section of the second projection through
the source point, this identification is exactly the differential of the
first projection composed with that section. -/
theorem cotangentFrameOfSpan (x : T ⟶ X) (y : T ⟶ Y) (z : T ⟶ Z)
    (f : X ⟶ Y) (l : X ⟶ Z) (p : X ⟶ A) (q : Y ⟶ B) (r : Z ⟶ C)
    (g : A ⟶ B) (h : A ⟶ C) (hf : IsPullback f p q g) (hl : IsPullback l p r h)
    (hy : x ≫ f = y) (hz : x ≫ l = z) :
    ∃ e : (pullback y).obj (relativeDifferentials q) ≅ (pullback z).obj (relativeDifferentials r),
    ∀ (u : U ⟶ T) (a : U ⟶ X) (b : U ⟶ Y) (c : U ⟶ Z)
      (ha : u ≫ x = a) (hb : u ≫ y = b) (hc : u ≫ z = c)
      (s : Z ⟶ X) (t : C ⟶ A) (hs : s ≫ p = r ≫ t)
      (_ : s ≫ l = 𝟙 Z) (_ : c ≫ s = a)
      (m : Z ⟶ Y) (i : C ⟶ B) (hm : m ≫ q = r ≫ i) (_ : s ≫ f = m) (hd : c ≫ m = b),
      (pullback u).map e.hom ≫ (pullbackComp u z).hom.app _ ≫ (pullbackCongr hc).hom.app _ =
      (pullbackComp u y).hom.app _ ≫ (pullbackCongr hb).hom.app _ ≫
        pointedRelativeDifferential c b m r q i hm hd := by
  have := isIso_pointedRelativeDifferential x y f p q g hf hy
  have := isIso_pointedRelativeDifferential x z l p r h hl hz
  let F := pointedRelativeDifferential x y f p q g hf.w hy
  let L := pointedRelativeDifferential x z l p r h hl.w hz
  refine ⟨asIso F ≪≫ (asIso L).symm, ?_⟩
  intro u a b c ha hb hc s t hs hsl hcs m i hm hsf hd
  have hfb : a ≫ f = b := by rw [← ha, Category.assoc, hy, hb]
  have hlc : a ≫ l = c := by rw [← ha, Category.assoc, hz, hc]
  have es := pointedRelativeDifferential_comp c a c s l (𝟙 Z) r p r t h (𝟙 C)
    hs hl.w (by simp) hcs hlc (Category.comp_id c) hsl
  rw [pointedRelativeDifferential_id] at es
  have ef := pointedRelativeDifferential_comp c a b s f m r p q t g i hs hf.w hm hcs hfb hd hsf
  have ez := pointedRelativeDifferential_restrict x z l p r h hl.w hz u a c ha hc hlc
  have ey := pointedRelativeDifferential_restrict x y f p q g hf.w hy u a b ha hb hfb
  change (pullback u).map (F ≫ inv L) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, ← ef, ← Category.assoc _ _ (pointedRelativeDifferential c a s r p t hs hcs)]
  rw [← Category.assoc _ _ (pointedRelativeDifferential c a s r p t hs hcs), ← ey, Category.assoc]
  apply congrArg ((pullback u).map F ≫ ·)
  apply (cancel_epi ((pullback u).map L)).mp
  rw [← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← Category.assoc, ez]
  simp only [Category.assoc, es, Category.comp_id]

end HodgeAtoms

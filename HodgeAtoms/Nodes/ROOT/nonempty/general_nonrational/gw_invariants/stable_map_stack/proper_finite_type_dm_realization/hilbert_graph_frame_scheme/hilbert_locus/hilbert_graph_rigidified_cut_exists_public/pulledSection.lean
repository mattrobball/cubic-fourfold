module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import Mathlib.CategoryTheory.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.curveToMarked

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph



local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w


local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "P" e => relativeProjectiveE Base e

section General

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ}
  {qB : Q ⟶ B} {O1 : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w}
  (D : Loci w s I n qB O1 q hq)
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]
  (Y : Over B) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
  (H : InvertibleSheaf Y.left) (d : ℕ)






/-- The section of the pulled-back curve whose composites with the pullback projections are
`a ≫ D.marked.sectionAt i` and `𝟙 T`. -/
def pulledSection {T : Scheme.{0}} (a : T ⟶ markedScheme D) (i : Fin n) :
    T ⟶ pullback (curveToMarked D) a :=
  pullbackSection (curveToMarked D) a (a ≫ D.marked.sectionAt i) <| by
    rw [Category.assoc, curveToMarked, D.marked.sectionAt_snd, Category.comp_id]

/-- The first projection of the pulled-back section is the pulled-back tautological
section. -/
theorem pulledSection_fst {T : Scheme.{0}} (a : T ⟶ markedScheme D) (i : Fin n) :
    pulledSection D a i ≫ pullback.fst (curveToMarked D) a =
      a ≫ D.marked.sectionAt i := by
  simp [pulledSection]

/-- The second projection of the pulled-back section is the identity. -/
theorem pulledSection_snd {T : Scheme.{0}} (a : T ⟶ markedScheme D) (i : Fin n) :
    pulledSection D a i ≫ pullback.snd (curveToMarked D) a = 𝟙 T := by
  simp [pulledSection]





end General


end HodgeAtoms.HilbertGraph

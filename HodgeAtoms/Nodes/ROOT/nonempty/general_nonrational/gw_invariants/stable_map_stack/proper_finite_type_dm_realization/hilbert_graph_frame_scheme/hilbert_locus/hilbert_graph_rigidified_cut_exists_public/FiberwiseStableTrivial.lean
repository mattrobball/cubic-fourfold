module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import Mathlib.CategoryTheory.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.comparisonSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.projToP
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.projToY
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.pulledSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent

@[expose] public noncomputable section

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








/-- Identification of the curve pulled back along `a` with a prestable map to `Y`, on which
stability and fiberwise triviality of `O(1)|_Γ ⊗ A_Γ⁻¹` are expressed. -/
structure FiberwiseStableTrivial {T : Scheme.{0}} (a : T ⟶ markedScheme D) where
  F : PrestableMap (pullback.snd Y.hom (testBase D a)) n
  iso : F.curve.total ≅ pullback (curveToMarked D) a
  iso_toBase : iso.hom ≫ pullback.snd (curveToMarked D) a = F.curve.toBase
  iso_mark (i : Fin n) : F.curve.marking i ≫ iso.hom = pulledSection D a i
  iso_map : F.map ≫ pullback.fst Y.hom (testBase D a) =
    iso.hom ≫ pullback.fst (curveToMarked D) a ≫
      (pullbackLeftPullbackSndIso (πΓ(I, s, w))
        D.unmarked.inclusion D.marked.forget).hom ≫
      projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr
  stable_object : ObjectProperty.FullSubcategory
    fun ξ : Stack.MarkedMapObject Y.hom (testBase D a) n => PrestableMap.IsStableMap ξ.of.obj
  stable_object_eq : stable_object.obj.of.obj = F
  trivial_fiber (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T) :
    Nonempty
      ((InvertibleSheaf.pullback (pullback.fst F.curve.toBase t)).obj
          (comparisonSheaf F
            (iso.hom ≫ pullback.fst (curveToMarked D) a ≫ projToP D)
            (F.map ≫ pullback.fst Y.hom (testBase D a)) O1 H) ≅
        InvertibleSheaf.trivial (pullback F.curve.toBase t))



end General


end HodgeAtoms.HilbertGraph

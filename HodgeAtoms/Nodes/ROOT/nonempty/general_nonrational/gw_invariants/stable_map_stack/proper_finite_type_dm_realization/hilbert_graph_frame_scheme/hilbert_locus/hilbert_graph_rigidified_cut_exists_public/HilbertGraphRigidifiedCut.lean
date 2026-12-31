module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import Mathlib.CategoryTheory.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.FiberwiseStableTrivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree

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










/-- The scheme cut out of the marked incidence space by fiberwise stability and by fiberwise
triviality of `O(1)|_Γ ⊗ A_Γ⁻¹`. -/
structure HilbertGraphRigidifiedCut where
  space : Scheme.{0}
  toMarked : space ⟶ markedScheme D
  locallyOfFiniteType_over_base : LocallyOfFiniteType (toMarked ≫ (markedToHilbert D.marked D.unmarked.inclusion) ≫ s)
  quasiCompact_over_base : QuasiCompact (toMarked ≫ (markedToHilbert D.marked D.unmarked.inclusion) ≫ s)
  mono_toMarked : Mono toMarked
  yoneda_factors (T : Scheme.{0}) :
    ∃ e : (yoneda.obj space).obj (op T) ≃
        { a : T ⟶ markedScheme D //
          Nonempty (FiberwiseStableTrivial D Y r hr H a) ∧
          ∀ (K : Type 0) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T),
            fiberEulerDegree (curveToMarked D)
              ((pullbackLeftPullbackSndIso (πΓ(I, s, w))
                D.unmarked.inclusion D.marked.forget).hom ≫
              projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr) H K (t ≫ a) = (d : ℤ) },
      ∀ f : (yoneda.obj space).obj (op T), (e f).1 = f ≫ toMarked
  marking (i : Fin n) : space ⟶ pullback (curveToMarked D) toMarked
  marking_eq (i : Fin n) : marking i = pulledSection D toMarked i
  /-- Base change of `D.markedGraph` to `space`: a closed immersion into the ambient
  product pulled back along `toMarked`, lying over the original graph and over `toMarked`. -/
  embedding_retained :
    ∃ φ : pullback (curveToMarked D) toMarked ⟶
        pullback (pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w) toMarked,
      IsClosedImmersion φ ∧
      φ ≫ pullback.fst (pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w) toMarked =
        pullback.fst (curveToMarked D) toMarked ≫ D.markedGraph ∧
      φ ≫ pullback.snd (pullback.fst ((markedToHilbert D.marked D.unmarked.inclusion) ≫ s) w) toMarked =
        pullback.snd (curveToMarked D) toMarked
  degree_d (K : Type 0) [Field K] [IsAlgClosed K] (p : Spec (.of K) ⟶ space) :
    fiberEulerDegree (curveToMarked D)
      ((pullbackLeftPullbackSndIso (πΓ(I, s, w))
        D.unmarked.inclusion D.marked.forget).hom ≫
      projToY w s I (markedToHilbert D.marked D.unmarked.inclusion) Y r hr) H K
      (p ≫ toMarked) = (d : ℤ)
  aut_retained (T : Scheme.{0}) (a : T ⟶ space)
      (F : FiberwiseStableTrivial D Y r hr H (a ≫ toMarked)) :
    let stable : ObjectProperty (Stack.MarkedMapObject Y.hom (testBase D (a ≫ toMarked)) n) :=
      fun ξ => PrestableMap.IsStableMap ξ.of.obj
    let graph := (eqToIso (congrArg (fun G => G.curve.total) F.stable_object_eq) ≪≫
      F.iso).hom ≫ pullback.fst (curveToMarked D) (a ≫ toMarked) ≫ D.markedGraph
    Function.Bijective (stable.ι.mapAut F.stable_object) ∧
      ∀ α : Aut F.stable_object.obj,
        α.asIso.hom.iso.hom.hom.curve.hom ≫ graph = graph → α = 1
  baseChange (T' T : Scheme.{0}) (g : T' ⟶ T) (a : T ⟶ space) :
    Nonempty (pullback (curveToMarked D) (g ≫ a ≫ toMarked) ≅
      pullback (pullback.snd (curveToMarked D) (a ≫ toMarked)) g)

end General


end HodgeAtoms.HilbertGraph

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cut_quasi_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.line_isomorphism_affine

public section
open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.HilbertGraph
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.Stack

/-- Let `x` be a stable map of degree `d` over the scheme of isomorphisms from the pullback of the
line bundle `O1` to a line bundle `A` on the universal curve over a rigidified cut of the marked
graph locus. Suppose that `x` is the pullback of the universal stable map and that its polarization
is the pullback of `A`. There are exponents `s` and `m` such that every scheme affine over the
base of `x` on which the second bundle of `x` with these exponents becomes free of finite rank is
quasi-affine. -/
theorem exists_exponents_isQuasiAffine_of_lineIsomorphisms {S W Q : Scheme.{0}} [IsAffine S]
    {w : W ⟶ S} [IsGrothendieckProjective w] [LocallyOfFinitePresentation w] {qB : Q ⟶ S}
    {O1 : InvertibleSheaf Q} {q : W ⟶ Q} (hq : q ≫ qB = w) {Y : Over S} (r : W ⟶ Y.left)
    (hr : r ≫ Y.hom = w) {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
        ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
    {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H)))
    (poly : MvPolynomial (Fin 2) ℚ)
    (D : Loci w (bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj O1)
        ((InvertibleSheaf.pullback r).obj H) hA poly).hom
      (universalIdeal W w ((InvertibleSheaf.pullback q).obj O1)
        ((InvertibleSheaf.pullback r).obj H) hA poly).1 n qB O1 q hq)
    [LocallyOfFinitePresentation (pullback.snd ((universalIdeal W w
      ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H) hA
        poly).1.subschemeι ≫ pullback.fst _ w) D.unmarked.inclusion)]
    (cut : HilbertGraphRigidifiedCut D Y r hr H d)
    (U : FiberwiseStableTrivial D Y r hr H cut.toMarked)
    {T : Over S} (x : MarkedMapObject Y.hom T.hom n) (hs : PrestableMap.IsStableMap x.of.obj)
    (hx : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      fiberEulerDegree x.of.obj.curve.toBase (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ))
    (b : T ⟶ Over.mk (testBase D cut.toMarked)) {A : InvertibleSheaf U.F.curve.total}
    {P : Over cut.space} (rep : (relativeLineIsomorphismFunctor U.F.curve.total cut.space
      U.F.curve.toBase ((InvertibleSheaf.pullback (U.iso.hom ≫
        pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)).obj O1) A).RepresentableBy P)
    (a : Over.mk b.left ≅ P)
    (c : x.of.obj.curve.total ≅ pullback U.F.curve.toBase (Over.mk b.left).hom)
    (hc : c.hom ≫ pullback.snd U.F.curve.toBase (Over.mk b.left).hom = x.of.obj.curve.toBase)
    (hσ : ∀ i, x.of.obj.curve.marking i ≫ c.hom ≫
      pullback.fst U.F.curve.toBase (Over.mk b.left).hom = b.left ≫ U.F.curve.marking i)
    (hf : c.hom ≫ pullback.fst U.F.curve.toBase (Over.mk b.left).hom ≫
      U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked) =
        x.of.obj.map ≫ pullback.fst Y.hom T.hom)
    (line : (Scheme.Modules.pullback c.hom).obj ((Scheme.Modules.pullback
      (pullback.fst U.F.curve.toBase (Over.mk b.left).hom)).obj A.obj) ≅ (pol.sheaf T x).obj) :
    ∃ s m : ℕ, ∀ ⦃V : Over S⦄ (e : V ⟶ T) (_ : IsAffineHom e.left) (R : ℕ)
      (_ : Nonempty (SheafOfModules.free (R := V.left.ringCatSheaf) (ULift.{0} (Fin R)) ≅
        (Scheme.Modules.pullback e.left).obj ((secondBundle pol s m).obj T x))),
      V.left.IsQuasiAffine := by
  obtain ⟨s, m, main⟩ := exists_exponents_isQuasiAffine_of_cut hq r hr pol hA poly
  have hb : IsAffineHom b.left :=
    (relativeLineIsomorphism_isAffineHom_locallyOfFiniteType _ _ _ _ (rep.ofIsoObj a)).1
  have ψ : (Scheme.Modules.pullback (pullback.fst U.F.curve.toBase (Over.mk b.left).hom)).obj
      ((Scheme.Modules.pullback (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫
        projToP D)).obj O1.obj) ≅ (Scheme.Modules.pullback
          (pullback.fst U.F.curve.toBase (Over.mk b.left).hom)).obj A.obj := rep.homEquiv a.hom
  refine ⟨s, m, fun V e he R h => main D cut U x hs hx b.left hb
    (c.hom ≫ pullback.fst U.F.curve.toBase (Over.mk b.left).hom)
    (IsPullback.of_iso_pullback ⟨?_⟩ c rfl hc) ?_ ?_
    (((Scheme.Modules.pullbackComp c.hom _).app _).symm ≪≫
      (Scheme.Modules.pullback c.hom).mapIso ψ ≪≫ line) e he R h⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hc]
    rfl
  · exact hσ
  · exact (Category.assoc _ _ _).trans hf

end HodgeAtoms.Stack

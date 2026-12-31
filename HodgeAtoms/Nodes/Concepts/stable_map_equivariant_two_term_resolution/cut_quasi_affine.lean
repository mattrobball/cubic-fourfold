module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.stable_quasi_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.universal_curve_maps.api

public section
open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.HilbertGraph

namespace HodgeAtoms.Stack

/-- There are exponents `s` and `m` with the following property. Let `x` be a stable map of degree
`d` over `T` that is pulled back from the universal stable map over a rigidified cut of the marked
graph locus along an affine map, with polarization isomorphic to the pullback of the line bundle
`O1`. If `V` is affine over `T` and the second bundle of `x` with exponents `s` and `m` becomes free
of finite rank on `V`, then `V` is quasi-affine. -/
theorem exists_exponents_isQuasiAffine_of_cut {S W Q : Scheme.{0}} [IsAffine S]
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
    (poly : MvPolynomial (Fin 2) ℚ) :
    ∃ s m : ℕ, ∀ (D : Loci w (bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj O1)
          ((InvertibleSheaf.pullback r).obj H) hA poly).hom
        (universalIdeal W w ((InvertibleSheaf.pullback q).obj O1)
          ((InvertibleSheaf.pullback r).obj H) hA poly).1 n qB O1 q hq)
      [LocallyOfFinitePresentation (pullback.snd ((universalIdeal W w
        ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H) hA
          poly).1.subschemeι ≫ pullback.fst _ w) D.unmarked.inclusion)]
      (cut : HilbertGraphRigidifiedCut D Y r hr H d)
      (U : FiberwiseStableTrivial D Y r hr H cut.toMarked)
      ⦃T : Over S⦄ (x : MarkedMapObject Y.hom T.hom n) (_ : PrestableMap.IsStableMap x.of.obj)
      (_ : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
        fiberEulerDegree x.of.obj.curve.toBase (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ))
      (g : T.left ⟶ cut.space) (_ : IsAffineHom g) (t : x.of.obj.curve.total ⟶ U.F.curve.total)
      (_ : IsPullback t x.of.obj.curve.toBase U.F.curve.toBase g)
      (_ : ∀ i, x.of.obj.curve.marking i ≫ t = g ≫ U.F.curve.marking i)
      (_ : t ≫ U.F.map ≫ pullback.fst Y.hom (testBase D cut.toMarked) =
        x.of.obj.map ≫ pullback.fst _ _)
      (_ : (Scheme.Modules.pullback t).obj ((Scheme.Modules.pullback
        (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)).obj O1.obj) ≅
          (pol.sheaf T x).obj)
      ⦃V : Over S⦄ (b : V ⟶ T) (_ : IsAffineHom b.left) (R : ℕ)
      (_ : Nonempty (SheafOfModules.free (R := V.left.ringCatSheaf) (ULift.{0} (Fin R)) ≅
        (Scheme.Modules.pullback b.left).obj ((secondBundle pol s m).obj T x))),
      V.left.IsQuasiAffine := by
  obtain ⟨s, m, main⟩ :=
    exists_exponents_isQuasiAffine_of_secondBundle hq r (n := n) (d := d) pol hA poly
  refine ⟨s, m, fun D _ cut U T x hs hx g _ t ht hσ hf line V b _ R e => ?_⟩
  have hmono := cut.mono_toMarked
  refine main D cut.toMarked cut.locallyOfFiniteType_over_base cut.quasiCompact_over_base x hs hx g
    (t ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked) (ht.paste_horiz U.isPullback_curve) ?_ ?_
    (t ≫ U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D) ?_
    (ObjectProperty.isoMk _ (((Scheme.Modules.pullbackComp t _).app O1.obj).symm ≪≫ line)) b R e
  · intro i
    rw [← Category.assoc, hσ i, Category.assoc, ← Category.assoc (U.F.curve.marking i),
      U.iso_mark i, pulledSection_fst, Category.assoc]
  · rw [← hf, U.iso_map, marked_projToY_eq]
    simp only [Category.assoc]
  · rw [projToP_eq]
    simp only [Category.assoc]

end HodgeAtoms.Stack

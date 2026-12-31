module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.curveToMarked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.markedScheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.markedCurve
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.graph_quasi_affine

public section
open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.HilbertGraph

namespace HodgeAtoms.Stack

/-- The map from the universal marked curve to the ambient scheme. -/
local notation "amb[" k ", " w "]" =>
  k ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ Scheme.IdealSheafData.subschemeι _ ≫ pullback.snd _ w

/-- There are exponents `s` and `m` with the following property. Let `x` be a stable map of degree
`d` over `T` whose marked graph is pulled back from the marked graph locus along an affine map to a
scheme of finite type with a monomorphism to that locus, and whose polarization is the pullback of
the line bundle `O1`. If `V` is affine over `T` and the second bundle of `x` with exponents `s` and
`m` becomes free of finite rank on `V`, then `V` is quasi-affine. -/
theorem exists_exponents_isQuasiAffine_of_secondBundle {S W Q : Scheme.{0}} [IsAffine S]
    {w : W ⟶ S} [IsGrothendieckProjective w] [LocallyOfFinitePresentation w] {qB : Q ⟶ S}
    {O1 : InvertibleSheaf Q} {q : W ⟶ Q} (hq : q ≫ qB = w) {Y : Over S} (r : W ⟶ Y.left)
    {H : InvertibleSheaf Y.left}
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
      ⦃Z : Scheme.{0}⦄ (a : Z ⟶ markedScheme D) [Mono a]
      (_ : LocallyOfFiniteType (a ≫ markedToHilbert D.marked D.unmarked.inclusion ≫
        (bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj O1)
          ((InvertibleSheaf.pullback r).obj H) hA poly).hom))
      (_ : QuasiCompact (a ≫ markedToHilbert D.marked D.unmarked.inclusion ≫
        (bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj O1)
          ((InvertibleSheaf.pullback r).obj H) hA poly).hom))
      ⦃T : Over S⦄ (x : MarkedMapObject Y.hom T.hom n) (_ : PrestableMap.IsStableMap x.of.obj)
      (_ : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
        fiberEulerDegree x.of.obj.curve.toBase (x.of.obj.map ≫ pullback.fst _ _) H K s = (d : ℤ))
      (g : T.left ⟶ Z) [IsAffineHom g] (k : x.of.obj.curve.total ⟶ markedCurve D)
      (_ : IsPullback k x.of.obj.curve.toBase (curveToMarked D) (g ≫ a))
      (_ : ∀ i, x.of.obj.curve.marking i ≫ k = (g ≫ a) ≫ D.marked.sectionAt i)
      (_ : amb[k, w] ≫ r = x.of.obj.map ≫ pullback.fst _ _) (p : x.of.obj.curve.total ⟶ Q)
      (_ : amb[k, w] ≫ q = p) (_ : (InvertibleSheaf.pullback p).obj O1 ≅ pol.sheaf T x)
      ⦃V : Over S⦄ (b : V ⟶ T) [IsAffineHom b.left] (R : ℕ)
      (_ : Nonempty (SheafOfModules.free (R := V.left.ringCatSheaf) (ULift.{0} (Fin R)) ≅
        (Scheme.Modules.pullback b.left).obj ((secondBundle pol s m).obj T x))),
      V.left.IsQuasiAffine := by
  obtain ⟨s, m, main⟩ := exists_exponents_isQuasiAffine_of_graph hq r H hA poly n
  refine ⟨s, m, fun D _ Z a _ hft hqc T x hs hx g _ k hk hσ hf p hp line V b _ R e => ?_⟩
  obtain ⟨e⟩ := e
  let y := (markedMapPull Y.hom n b).obj x
  let c : MarkedCartesianMap b y x := MarkedCartesianMap.ofPull b x
  have hi := isIso_secondBundle_map pol s m c hs hx
  obtain ⟨e₁⟩ := nonempty_secondBundle_iso pol s m y rfl
  refine main D a hft hqc (b.left ≫ g) y.of.obj.curve.toBase (c.hom ≫ k) ?_ (c.hom ≫ p) ?_
    (y.of.obj.map ≫ pullback.fst _ _) ?_ y.of.obj.curve.marking ?_ _
    (MarkedLineSystem.tensorIso (((InvertibleSheaf.pullbackCompIsoOfEq rfl).app O1).symm ≪≫
      (InvertibleSheaf.pullback c.hom).mapIso line ≪≫
        pol.pullbackIso b y x c.hom c.square c.marking c.target) (Iso.refl _)) R
    ⟨e₁.symm ≪≫ (@asIso _ _ _ _ _ hi).symm ≪≫ e.symm⟩
  · have h := c.square.paste_horiz hk
    rwa [← Category.assoc] at h
  · rw [← hp]
    simp only [Category.assoc]
  · rw [← c.target, ← hf]
    simp only [Category.assoc]
  · intro i
    rw [← Category.assoc, c.marking i, Category.assoc, hσ i]
    simp only [Category.assoc]

end HodgeAtoms.Stack

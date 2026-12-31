module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.curveToMarked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.markedScheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.markedCurve
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.hilbert_quasi_affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.hilbert_ample
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.marked_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.smooth_disjoint_section_tuple_locus_public.markedOpen.api
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.FibrePowerProjective
import StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.Basic

public section
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.HilbertGraph

namespace HodgeAtoms.Stack

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w

section
variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ} {qB : Q ⟶ B} {L : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w} (D : Loci w s I n qB L q hq)
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]

omit [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)] in
/-- A marked point of the universal graph lies over the point of the Hilbert scheme. -/
theorem sectionAt_comp_fst (i : Fin n) :
    D.marked.sectionAt i ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ I.subschemeι ≫
      pullback.fst s w = markedToHilbert D.marked D.unmarked.inclusion := by
  have := D.unmarked.locallyOfFinitePresentation
  rw [pullback.condition, pullback.condition_assoc, D.marked.sectionAt_snd_assoc,
    markedToHilbert_def]

omit [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)] in
/-- A marked point of the universal graph, as a point of the ambient scheme, lies over the
structure map. -/
theorem sectionAt_comp_snd (i : Fin n) :
    (D.marked.sectionAt i ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ I.subschemeι ≫
      pullback.snd s w) ≫ w = markedToHilbert D.marked D.unmarked.inclusion ≫ s := by
  rw [← sectionAt_comp_fst D i]
  simp only [Category.assoc]
  rw [pullback.condition]

/-- Two maps to the marked graph locus agree when they give the same point of the Hilbert scheme
and the same marked points of the ambient scheme. -/
theorem markedScheme_hom_ext_ambient {T : Scheme.{0}} (a a' : T ⟶ markedScheme D)
    (h : a ≫ markedToHilbert D.marked D.unmarked.inclusion =
      a' ≫ markedToHilbert D.marked D.unmarked.inclusion)
    (hs : ∀ i, a ≫ D.marked.sectionAt i ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫
        I.subschemeι ≫ pullback.snd s w =
      a' ≫ D.marked.sectionAt i ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫
        I.subschemeι ≫ pullback.snd s w) : a = a' := by
  refine markedScheme_hom_ext D a a' h fun i => ?_
  refine (cancel_mono I.subschemeι).mp (pullback.hom_ext ?_ ?_)
  · simp only [Category.assoc]
    rw [sectionAt_comp_fst D i]
    exact h
  · simp only [Category.assoc]
    exact hs i

omit [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)] in
/-- The map from the marked graph locus to the Hilbert scheme is separated. -/
theorem isSeparated_markedToHilbert (hw : IsProjectiveMorphism w) :
    IsSeparated (markedToHilbert D.marked D.unmarked.inclusion) := by
  have := D.unmarked.locallyOfFinitePresentation
  have hi := D.unmarked.isImmersion
  have hfst : IsProjectiveMorphism (pullback.fst s w) :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry w s) (Iso.refl S) (by simp) (hw.baseChange s)
  have hπ := (isProjectiveMorphism_isClosedImmersion_comp I.subschemeι _ hfst).baseChange
    D.unmarked.inclusion
  have hp := isProper_of_isProjectiveMorphism _ (projectiveSectionTupleScheme _ hπ n)
  rw [markedToHilbert_def]
  have h1 : IsSeparated D.marked.forget := by
    change IsSeparated (D.marked.locus.ι ≫ WidePullback.base _)
    infer_instance
  infer_instance

omit [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)] in
/-- A curve pulled back from the universal marked curve is pulled back from the universal closed
subscheme of the Hilbert scheme. -/
theorem isPullback_hilbert_of_marked {U C : Scheme.{0}} (b : U ⟶ markedScheme D) (π : C ⟶ U)
    (k : C ⟶ markedCurve D) (hk : IsPullback k π (curveToMarked D) b) :
    IsPullback (k ≫ pullback.fst _ _ ≫ pullback.fst _ _) π (πΓ(I, s, w))
      (b ≫ markedToHilbert D.marked D.unmarked.inclusion) := by
  have := D.unmarked.locallyOfFinitePresentation
  have h := (hk.paste_horiz (IsPullback.of_hasPullback _ _)).paste_horiz
    (IsPullback.of_hasPullback (πΓ(I, s, w)) D.unmarked.inclusion)
  rw [markedToHilbert_def]
  simpa only [Category.assoc] using h

end

/-- A monomorphism followed by a separated map is separated of finite type when the composite with
a further separated map is of finite type. -/
theorem finite_of_mono_comp {Z M X V : Scheme.{0}} (a : Z ⟶ M) (m : M ⟶ X) (h : X ⟶ V) [Mono a]
    (hm : IsSeparated m) (hh : IsSeparated h) (hft : LocallyOfFiniteType (a ≫ m ≫ h))
    (hqc : QuasiCompact (a ≫ m ≫ h)) :
    IsSeparated (a ≫ m) ∧ LocallyOfFiniteType (a ≫ m) ∧ QuasiCompact (a ≫ m) := by
  rw [← Category.assoc] at hft hqc
  exact ⟨inferInstance, locallyOfFiniteType_of_comp (a ≫ m) h,
    Stacks.QuasiProjectiveCompactification.quasiCompact_of_comp_isSeparated (a ≫ m) h hh hqc⟩

/-- The restriction to a curve of a power of the product of two line bundles. -/
theorem nonempty_pullback_tensorPow_product_iso {C W Q Y : Scheme.{0}} (h : C ⟶ W) (q : W ⟶ Q)
    (r : W ⟶ Y) (p : C ⟶ Q) (f : C ⟶ Y) (hp : h ≫ q = p) (hf : h ≫ r = f)
    (O1 : InvertibleSheaf Q) (H : InvertibleSheaf Y) {G : InvertibleSheaf C}
    (e : InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback p).obj O1)
      ((InvertibleSheaf.pullback f).obj H) ≅ G) (s : ℕ) :
    Nonempty ((Scheme.Modules.pullback h).obj (TauCeti.tensorPow (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H)) s).obj ≅
        (TauCeti.tensorPow G s).obj) :=
  ⟨(ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback h).mapTensorPowIso _ s ≪≫
    TauCeti.tensorPowMapIso (InvertibleSheaf.pullbackTensorProductIso h _ _ ≪≫
      MarkedLineSystem.tensorIso ((InvertibleSheaf.pullbackCompIsoOfEq hp).app O1)
        ((InvertibleSheaf.pullbackCompIsoOfEq hf).app H) ≪≫ e) s)⟩

/-- For the marked graphs in a product with a second projective scheme there are exponents `s`
and `m` with the following property. Let `Z` be a scheme of finite type over the affine base with
a monomorphism to the marked graph locus, let `U` be affine over `Z`, let `C` be the pullback of
the universal marked curve and `G` the product of the pullbacks of the two line bundles. If the
direct sum of the direct image of the power `m` of the power `s` of `G` and of the restrictions
of the power `s` of `G` to the markings is free on `U`, then `U` is quasi-affine. -/
theorem exists_exponents_isQuasiAffine_of_graph {S W Q Y : Scheme.{0}} [IsAffine S] {w : W ⟶ S}
    [IsGrothendieckProjective w] [LocallyOfFinitePresentation w] {qB : Q ⟶ S}
    {O1 : InvertibleSheaf Q} {q : W ⟶ Q} (hq : q ≫ qB = w) (r : W ⟶ Y) (H : InvertibleSheaf Y)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H)))
    (poly : MvPolynomial (Fin 2) ℚ) (n : ℕ) :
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
      ⦃U C : Scheme.{0}⦄ (g : U ⟶ Z) [IsAffineHom g] (π : C ⟶ U) (k : C ⟶ markedCurve D)
      (_ : IsPullback k π (curveToMarked D) (g ≫ a)) (p : C ⟶ Q)
      (_ : (k ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ Scheme.IdealSheafData.subschemeι _ ≫
        pullback.snd _ w) ≫ q = p) (f : C ⟶ Y)
      (_ : (k ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ Scheme.IdealSheafData.subschemeι _ ≫
        pullback.snd _ w) ≫ r = f) (μ : Fin n → (U ⟶ C))
      (_ : ∀ i, μ i ≫ k = (g ≫ a) ≫ D.marked.sectionAt i) (G : InvertibleSheaf C)
      (_ : InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback p).obj O1)
        ((InvertibleSheaf.pullback f).obj H) ≅ G) (R : ℕ)
      (_ : Nonempty ((⨁ fun o : Option (Fin n) => o.elim
          ((Scheme.Modules.pushforward π).obj (TauCeti.tensorPow (TauCeti.tensorPow G s) m).obj)
          (fun i => (Scheme.Modules.pullback (μ i)).obj (TauCeti.tensorPow G s).obj) :
            U.Modules) ≅ SheafOfModules.free (R := U.ringCatSheaf) (ULift.{0} (Fin R)))),
      U.IsQuasiAffine := by
  obtain ⟨N, s₀, i₀, hi₀, hiw, -⟩ := exists_isClosedImmersion_of_isSheafRelativelyAmple W w _ _ hA
  obtain ⟨s, m, main⟩ := exists_exponents_isQuasiAffine W w _ _ hA poly
  refine ⟨s, m, fun D _ Z a _ hft hqc U C g _ π k hk p hp f hf μ hμ G eG R e => ?_⟩
  obtain ⟨e⟩ := e
  have hw : IsProjectiveMorphism w := ⟨N, i₀, hi₀, hiw⟩
  have hsm := isSeparated_markedToHilbert D hw
  have hsH := isProper_of_isProjectiveMorphism _
    (projectiveBihomogeneousHilbertScheme W w _ _ hA poly)
  obtain ⟨h₁, h₂, h₃⟩ := finite_of_mono_comp a (markedToHilbert D.marked D.unmarked.inclusion)
    (bihomogeneousHilbertScheme W w _ _ hA poly).hom hsm hsH.toIsSeparated hft hqc
  obtain ⟨eN⟩ := nonempty_pullback_tensorPow_product_iso _ q r p f hp hf O1 H eG s
  refine main (a ≫ markedToHilbert D.marked D.unmarked.inclusion)
    (fun i => a ≫ D.marked.sectionAt i ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫
      Scheme.IdealSheafData.subschemeι _ ≫ pullback.snd _ w) ?_ ?_ g π
    (k ≫ pullback.fst _ _ ≫ pullback.fst _ _) ?_ _ ?_ (TauCeti.tensorPow G s).obj eN R ⟨?_ ≪≫ e⟩
  · intro i
    exact (Category.assoc _ _ _).trans ((congrArg (fun k => a ≫ k)
      (sectionAt_comp_snd D i)).trans (Category.assoc _ _ _).symm)
  · intro T u v huv hj
    refine (cancel_mono a).mp (markedScheme_hom_ext_ambient D _ _ ?_ fun i => ?_)
    · simpa only [Category.assoc] using huv
    · simpa only [Category.assoc] using hj i
  · have h := isPullback_hilbert_of_marked D (g ≫ a) π k hk
    rwa [Category.assoc] at h
  · simp only [Category.assoc]
  · exact biproduct.mapIso fun o => match o with
      | none => (Scheme.Modules.pushforward π).mapIso
          (eqToIso (InvertibleSheaf.tensorPow_obj _ m).symm)
      | some i => (Scheme.Modules.pullbackCongr (by
          rw [reassoc_of% (hμ i)])).app _ ≪≫
        ((Scheme.Modules.pullbackComp (μ i) _).app _).symm ≪≫
          (Scheme.Modules.pullback (μ i)).mapIso eN

end HodgeAtoms.Stack

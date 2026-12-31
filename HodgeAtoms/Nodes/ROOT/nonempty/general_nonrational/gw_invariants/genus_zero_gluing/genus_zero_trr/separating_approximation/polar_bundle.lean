module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_rank
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_open
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

open HodgeAtoms.HilbertGraph
local notation "CSch" => Over S₀

open Pseudofunctor.CoGrothendieck
/-- The direct images of the polarization on families of the specified homology class carry coherent transitions and a universal frame on the slice site. -/
theorem stableMap_polarizedFrames (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [AlgebraicGeometry.IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.over.hom s).Over (Spec (.of K)) :=
        ⟨Limits.pullback.snd Y.over.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (Limits.pullback.fst Y.over.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))}
    (pol : StableMapPolarizationData Y.over
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hH n d hd)
    (hpol : ∀ (S : Over (Spec (.of ℂ))) (v : MarkedMapObject Y.over.hom S.hom n),
      pol.sheaf S v = HodgeAtoms.stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst _ _)
        ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2))
    (D : FineModuliSchemeOfFramedStableMapsData Y.over
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2) hH n d hd pol)
    (β : H₂(Y)) :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    letI := degreeStableMapProperty_isClosed Y n β
    let K := (degreeStableMapProperty Y n β).fullsubcategory
    (∀ (S : CSch) (x : K.obj ⟨op S⟩),
      (stableMapPolarizationDegreeProperty Y.over H n (d : ℤ)).prop ⟨op S⟩
        ⟨x.obj, (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2⟩) →
    ∃ V : ∀ x : K.CoGrothendieck, FiniteLocallyFreeSheaf x.base.left,
      (∀ x, (V x).obj = (Scheme.Modules.pushforward x.fiber.obj.of.obj.curve.toBase).obj
        (pol.sheaf x.base x.fiber.obj).obj) ∧
      QrrFrames (forget K ⋙ Over.forget S₀) (3 * d + n - 1) V := by
  intro H K num
  let := degreeStableMapProperty_isClosed Y n β
  let i := Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty Y n β).ι
  have hi : i.Full := coGrothendieck_map_full _ (fun T =>
    inferInstanceAs (((degreeStableMapProperty Y n β).prop ⟨T⟩).ι.Full))
  have hj : i.Faithful := coGrothendieck_map_faithful _ (fun T =>
    inferInstanceAs (((degreeStableMapProperty Y n β).prop ⟨T⟩).ι.Faithful))
  have hs (x : K.CoGrothendieck) : PrestableMap.IsStableMap x.fiber.obj.of.obj :=
    stableMapObjectProperty_prop_iff.mp
      (markedStableMapDegreeObjectProperty_prop_iff.mp x.fiber.property).2
  let M (x : K.CoGrothendieck) :=
    (Scheme.Modules.pushforward x.fiber.obj.of.obj.curve.toBase).obj (pol.sheaf x.base x.fiber.obj).obj
  have hM (x : K.CoGrothendieck) := polarFrameRank (M x) (3 * d + n - 1)
    (pol.pushforward_locallyFree_rank x.base x.fiber.obj (hs x) (fun L _ _ s => num _ x.fiber L s))
  let V (x : K.CoGrothendieck) : FiniteLocallyFreeSheaf x.base.left := ⟨M x, (hM x).choose⟩
  have ht {x y : K.CoGrothendieck} (f : x ⟶ y) : IsIso (polarFrameTransition pol (i.map f)) :=
    polarFrameIso Y N j n d hd pol hpol (i.map f) (hs y) (fun L _ _ s => num _ y.fiber L s)
  let t {x y : K.CoGrothendieck} (f : x ⟶ y) :
      (Scheme.Modules.pullback f.base.left).obj (V y).obj ≅ (V x).obj :=
    asIso (polarFrameTransition pol (i.map f))
  have hc {x y : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.structureMap n)}
      {a b : x ⟶ y} (e : a = b) : HEq (polarFrameTransition pol a) (polarFrameTransition pol b) := by
    cases e
    rfl
  refine ⟨V, fun _ => rfl, (qrrFrames_iff _ _ _).mpr ⟨t, fun x => (hM x).choose_spec, ?_, ?_, ?_⟩⟩
  · intro x
    change polarFrameTransition pol (i.map (𝟙 x)) = 𝟙 _ ≫ _
    rw [Category.id_comp]
    have h := polarFrameTransition_id pol (i.obj x)
    have e : i.map (𝟙 x) = 𝟙 (i.obj x) := i.map_id x
    exact eq_of_heq ((hc e).trans h.heq)
  · intro x y z a b
    have h := polarFrameTransition_comp pol (i.map a) (i.map b)
    rw [show (eqToHom _ : _ ⟶ _) = 𝟙 _ from rfl, Category.id_comp]
    refine h.trans (congrArg (fun k => _ ≫ k) ?_)
    exact eq_of_heq (hc (i.map_comp a b).symm)
  · obtain ⟨y,g,hg,fac⟩ := polarDegreeOpen Y n β ⟨D.P,D.u_univ⟩ D.u_univ_stable
    have : IsIso (polarFrameTransition pol g) :=
      polarFrameIso Y N j n d hd pol hpol g D.u_univ_stable D.u_univ_degree
    obtain ⟨φ,hφ⟩ := polarFrameRestriction D g
    refine ⟨y,y.base.hom,φ,?_⟩
    intro x ψ
    obtain ⟨f,hf,hu⟩ := hφ (i.obj x) (hs x) (fun L _ _ s => num _ x.fiber L s) ψ (fac x)
    obtain ⟨u,rfl⟩ := i.map_surjective f
    exact ⟨u, Iso.ext hf, fun v hv => i.map_injective (hu _ (congrArg Iso.hom hv))⟩

end HodgeAtoms.Stack

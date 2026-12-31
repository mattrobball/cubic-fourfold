module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleLocallyClosed.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.AlgebraicGeometry.PicardGroup.RationalEquivalenceNormalVariety
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.finite_product_projective
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.RegularLocalRingRational
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_basic
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import HodgeAtoms.Nodes.over_tensor_is_pullback
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GenericQuotientFlat
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.CategoryTheory.Abelian.SmallSubcategory.AbelianOnly
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pi
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.projective_bridge
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
import StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Basic
import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowTwist
import StacksFrontier.AlgebraicGeometry.HProjective.AffineBase
import StacksFrontier.AlgebraicGeometry.Descent.RelativeAmpleFpqcLocalOnBaseFull
import StacksFrontier.AlgebraicGeometry.ProEtale.IndEtale.VTopologySheafCriterion
import StacksFrontier.AlgebraicGeometry.AmpleBridge.BaseChange
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.PushforwardTwist
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleLocallyNoetherian
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import Other.AlgebraicGeometry.Smooth.RegularLocal
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.block_map
import StacksFrontier.AlgebraicGeometry.Scheme.ProjectiveLineAutomorphismFunctor
import StacksFrontier.AlgebraicGeometry.Cohomology.KunnethLowDegree.DirectImage
import StacksFrontier.AlgebraicGeometry.Spaces.Flat.ImpurityAffineLimitDescentGeneral
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.stacks_ample_conversion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_bridge.api

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

theorem isProjective_of_projectiveOver_complex (X : Scheme.{0}) [X.Over S]
    [X.IsProjectiveOver ℂ] : AlgebraicGeometry.IsProjective (X ↘ S) := by
  obtain ⟨L, hL⟩ := Scheme.IsProjectiveOver.exists_isAmple ℂ X
  have : Stacks.Ample.IsInvertibleModule X L.obj :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
      (BlowupCoefficientRings.invertibleSheafStacksIsInvertible L)
  apply (isProjective_iff_isProjectiveMorphism _).mpr
  exact Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.isProjectiveMorphism_of_isAmple
    (X ↘ S) L.obj (stacksIsAmple_of_tauCetiIsAmple L hL)

attribute [local instance] MvPolynomial.gradedAlgebra

theorem Stack.mkStandardStablePair_quotient_isProjective (r : ℕ)
    (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    AlgebraicGeometry.IsProjective
      (mkStandardStablePair (k := ℂ) (r := r) v d c hc).pair.quotient.hom := by
  obtain ⟨e⟩ := mkStandardStablePair_quotient_iso (k := ℂ) (r := r) v d c hc
  rw [← Over.w e.hom]
  apply isProjective_comp_iso ((Over.forget S).mapIso e)
  apply isProjective_finiteProduct
  intro _
  have h := isProjective_of_projectiveOver_complex
    (Proj (MvPolynomial.homogeneousSubmodule (ULift.{0} (Fin (max c 1))) ℂ))
  rw [Proj.over_polynomial, Proj.toSpecCoeff_def] at h
  exact h

end HodgeAtoms

end

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

/-- Integrality descends from a trivialization of the family over an integral cover. -/
theorem isIntegral_fibrePower_of_trivialization {k : Type} [Field k] [IsAlgClosed k]
    {B U V T : Scheme.{0}} (Y : Over B) (π : U ⟶ B) [Flat π] [Surjective π]
    [IsIntegral U] [IsIntegral V] (u : U ⟶ Spec (.of k)) (v : V ⟶ Spec (.of k))
    {a : T ⟶ Y.left} {b : T ⟶ U} {c : T ⟶ V}
    (hY : IsPullback a b Y.hom π) (hV : IsPullback b c u v) (n : ℕ) :
    IsIntegral (∏ᶜ fun _ : Fin n => Y).left := by
  let C (Z : Over B) := ∃ (W : Scheme.{0}) (p : W ⟶ Z.left) (q : W ⟶ U),
    IsPullback p q Z.hom π ∧ IsIntegral W
  have transport {Z Z' : Over B} (e : Z ≅ Z') (h : C Z') : C Z := by
    obtain ⟨W, p, q, hp, hW⟩ := h
    refine ⟨W, p ≫ e.inv.left, q, ?_, hW⟩
    exact hp.of_iso (Iso.refl W) ((Over.forget B).mapIso e.symm) (Iso.refl U)
      (Iso.refl B) (by simp) (by simp) (by simp) (by simp)
  have aux : C (∏ᶜ fun _ : Fin n => Y) := by
    induction n with
    | zero =>
      apply transport ((Stacks.isTerminalPiOfIsEmpty (fun _ : Fin 0 => Y)).uniqueUpToIso
        Over.mkIdTerminal)
      refine ⟨U, π, 𝟙 U, ?_, inferInstance⟩
      change IsPullback π (𝟙 U) (𝟙 B) π
      exact IsPullback.of_vert_isIso ⟨by simp⟩
    | succ n ih =>
      let Z := ∏ᶜ fun _ : Fin n => Y
      apply transport (piFinSuccIso (fun _ : Fin (n + 1) => Y))
      obtain ⟨W, p, q, hp, hW⟩ := ih
      let f := (snd Y Z).left
      have hf : IsPullback (fst Y Z).left f Y.hom Z.hom := isPullback_overTensor Y Z
      have h := IsPullback.of_hasPullback f p
      have left := h.paste_horiz hf
      have hwp : p ≫ Z.hom = q ≫ π := hp.w
      rw [hwp] at left
      have prod := (left.of_right' hY).paste_horiz hV.flip
      have : IsIntegral (pullback v (q ≫ u)) :=
        Stacks.AlgebraicGeometry.GenericQuotientFlat.isIntegral_pullback_of_isAlgClosed v (q ≫ u)
      refine ⟨pullback f p, pullback.fst f p, pullback.snd f p ≫ q, ?_,
        AlgebraicGeometry.IsIntegral.of_isIso prod.isoPullback.inv⟩
      have rhs := h.paste_vert hp
      have hw : f ≫ Z.hom = (Y ⊗ Z).hom := Over.w (snd Y Z)
      rw [show f ≫ (∏ᶜ fun _ : Fin n => Y).hom = (Y ⊗ Z).hom from hw] at rhs
      exact rhs
  obtain ⟨W, p, q, hp, hW⟩ := aux
  have : Flat p := MorphismProperty.of_isPullback (P := @Flat) hp.flip inferInstance
  have : Surjective p := MorphismProperty.of_isPullback (P := @Surjective) hp.flip inferInstance
  have := Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective p
  have : IrreducibleSpace (∏ᶜ fun _ : Fin n => Y).left :=
    (show Function.Surjective p from ‹Surjective p›.surj).irreducibleSpace p.continuous
  exact AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _

open scoped MonObj

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor" r => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

theorem torusBorelAssociatedBundle_fibrePower_isIntegral
    {r : ℕ} (V : SmoothProjectiveComplexVariety)
    [ModObj (GTor r).X V.over]
    {v d : ℤ} {c : ℕ} (hc : d - v < (c : ℤ))
    (a : Stack.EdidinGrahamStablePair (K := ℂ) r v d)
    (ha : a = Stack.mkStandardStablePair (k := ℂ) (r := r) v d c hc)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ V.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hY : IsAlgebraicAssociatedBundle
      (ModObj.smul (M := (GTor r).X) (X := a.pair.torsorObject.E))
      (ModObj.smul (M := (GTor r).X) (X := V.over))
      a.pair.torsorObject.π Y cover) (n : ℕ) :
    IsIntegral (∏ᶜ fun _ : Fin n => Y).left := by
  let : ModObj (M := (GTor r).X)
      (Over.mk ((AffineSpace (ULift.{0} (Fin a.pair.dimension)) S) ↘ S)) := a.pair.action
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  have hT : Stack.IsFppfGTorsor (G := (GTor r).X) π := a.pair.torsorObject.isTorsor
  obtain ⟨hpbOver, -⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY
  have hpb : IsPullback cover.left (fst U V.over).left Y.hom π.left :=
    hpbOver.map (Over.forget S)
  have hYint := torusBorelAssociatedBundle_isIntegral V hc a ha Y cover hY
  obtain ⟨y⟩ := (inferInstance : Nonempty Y.left)
  obtain ⟨x, -⟩ := hT.isSurjective.surj (Y.hom y)
  have : Nonempty a.pair.openTorsor.E.left := ⟨x⟩
  have hU_int : IsIntegral U.left := by
    change IsIntegral a.pair.openTorsor.E.left
    have : IsIntegral (Over.mk
        ((AffineSpace (ULift.{0} (Fin a.pair.dimension)) S) ↘ S)).left := by
      change IsIntegral (AffineSpace (ULift.{0} (Fin a.pair.dimension)) S)
      infer_instance
    have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
    exact AlgebraicGeometry.isIntegral_of_isOpenImmersion a.pair.openTorsor.eps.left
  have hV_int : IsIntegral V.over.left := V.isIntegral
  exact isIntegral_fibrePower_of_trivialization Y π.left U.hom V.over.hom hpb
    (isPullback_overTensor U V.over) n

end HodgeAtoms

end

public section

open CategoryTheory AlgebraicGeometry
open Stacks.Ample Stacks.RelativeAmple Stacks.AmpleLocallyClosed

namespace HodgeAtoms

/-- On a projective base over an affine scheme, a relative polarization of a proper
morphism supplies a projective presentation. -/
theorem isProjective_of_relativePolarization {X B S : Scheme.{0}} [IsAffine S]
    (f : X ⟶ B) [IsProper f] (g : B ⟶ S) (hg : AlgebraicGeometry.IsProjective g)
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsRelativelyAmple f L) :
    AlgebraicGeometry.IsProjective f := by
  obtain ⟨M, hM, hrel⟩ :=
    Stacks.AlgebraicGeometry.ProperCoherenceWitness.exists_isRelativelyAmple_of_isProjectiveMorphism
      g ((isProjective_iff_isProjectiveMorphism g).mp hg)
  have hamp := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine g M hrel
  obtain ⟨n, hn⟩ := Stacks.Tag087SAmpleRoute.exists_isAmple_tensorPullbackPowModule
    Stacks.AmplePullbackDatum.eventualAffineDatumUniform f L M hL hamp
  exact (isProjective_iff_isProjectiveMorphism f).mpr
    (Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.isProjectiveMorphism_of_isAmple
      f _ (hn n le_rfl))

/-- Relative ampleness can be checked after trivializing the bundle by an fpqc cover. -/
theorem isRelativelyAmple_of_trivialization {X B U V T S : Scheme.{0}}
    {f : X ⟶ B} {π : U ⟶ B} [Flat π] [Surjective π] [QuasiCompact π]
    {a : T ⟶ X} {b : T ⟶ U} {c : T ⟶ V} {u : U ⟶ S} {v : V ⟶ S}
    (hX : IsPullback a b f π) (hV : IsPullback b c u v)
    (L : X.Modules) [IsInvertibleModule X L] (M : V.Modules) [IsInvertibleModule V M]
    (hM : IsRelativelyAmple v M) (e : pullbackModule a L ≅ pullbackModule c M) :
    IsRelativelyAmple f L := by
  have hg : Presieve.ofArrows (fun _ : Unit => U) (fun _ => π) ∈
      Scheme.fpqcPrecoverage B := by
    rw [Stacks.AlgebraicGeometry.ofArrows_const_eq_singleton]
    exact Scheme.Hom.singleton_mem_fpqcPrecoverage π
  refine Stacks.Descent.isRelativelyAmple_of_forall_of_fpqcCover hg f L
    (X' := fun _ => T) (p := fun _ => a) (f' := fun _ => b) (fun _ => hX) ?_
  intro _
  exact (Stacks.RelativeVeryAmple.isRelativelyAmple_congr b _ _ e).mpr
    (Stacks.AmpleBridge.isRelativelyAmple_pullbackModule_of_isPullback hV.flip M hM)

end HodgeAtoms

end

public section

open CategoryTheory Limits AlgebraicGeometry
open Stacks.Ample

namespace HodgeAtoms

theorem exists_pullback_of_open_parameter {k : Type} [Field k] {V E T : Scheme.{0}}
    (v : V ⟶ Spec (.of k)) [IsIntegral V] [IsLocallyNoetherian V]
    [Stacks.AlgebraicGeometry.IsNormal V]
    {n : Type} [Finite n] (i : E ⟶ AffineSpace n (Spec (.of k))) [IsOpenImmersion i]
    (u : E ⟶ Spec (.of k)) (hi : i ≫ (AffineSpace n (Spec (.of k)) ↘ Spec (.of k)) = u)
    (p : Spec (.of k) ⟶ E) (hp : p ≫ u = 𝟙 _)
    {b : T ⟶ E} {c : T ⟶ V} (h : IsPullback c b v u)
    (L : T.Modules) [IsInvertibleModule T L] :
    ∃ N : V.Modules, Nonempty ((Scheme.Modules.pullback c).obj N ≅ L) := by
  let U := i.opensRange
  let g := Stacks.PicardGroup.openAffineSpaceOver k U
  have hw : i.isoOpensRange.hom ≫ g = u := by
    unfold g Stacks.PicardGroup.openAffineSpaceOver U
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, hi]
  have h' : IsPullback c (b ≫ i.isoOpensRange.hom) v g :=
    h.of_iso (Iso.refl T) (Iso.refl V) i.isoOpensRange (Iso.refl _)
      (by simp) (by simp) (by simp) (by rw [hw, Iso.refl_hom, Category.comp_id])
  let e := h'.isoPullback
  let M := (Scheme.Modules.pullback e.inv).obj L
  have hM : IsInvertibleModule (pullback v g) M :=
    Stacks.AlgebraicGeometry.SheafOfModules.isInvertible_pullback e.inv L
  have hMs : Stacks.SheafOfModules.IsInvertible (pullback v g).presheaf
      (pullback v g).ringCatSheaf.property M :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hM
  have : Flat g := by
    unfold g Stacks.PicardGroup.openAffineSpaceOver
    have := Stacks.AlgebraicGeometry.flat_affineSpace n (Spec (.of k))
    infer_instance
  have : LocallyOfFiniteType g := by
    unfold g Stacks.PicardGroup.openAffineSpaceOver
    infer_instance
  have hgen := Stacks.PicardGroup.isTrivial_of_subsingleton
    (Stacks.PicardGroup.subsingleton_picardGroup_fiber_fst k v U (genericPoint V)) _
    (Stacks.Modules.isInvertible_pullback ((pullback.fst v g).fiberι (genericPoint V)) M)
  obtain ⟨N, -, ⟨hN⟩⟩ :=
    Stacks.InvertiblePullback.exists_isInvertible_pullback_iso_of_isTrivial_genericFiber_of_flat
      (pullback.fst v g) M hM
      (Stacks.PicardGroup.isIntegral_fiber_fst k v U (p ≫ i.isoOpensRange.hom)
        (by rw [Category.assoc, hw, hp])) (Or.inr inferInstance) hgen
  have he : e.hom ≫ pullback.fst v g = c := h'.isoPullback_hom_fst
  exact ⟨N, ⟨(Scheme.Modules.pullbackCongr he.symm).app N ≪≫
    (Scheme.Modules.pullbackComp e.hom (pullback.fst v g)).symm.app N ≪≫
    (Scheme.Modules.pullback e.hom).mapIso hN ≪≫
    (Scheme.Modules.pullbackComp e.hom e.inv).app L ≪≫
    (Scheme.Modules.pullbackCongr e.hom_inv_id).app L ≪≫
    (Scheme.Modules.pullbackId T).app L⟩⟩

theorem exists_invertible_extension_of_smooth_complex {X W : Scheme.{0}}
    (x : X ⟶ Spec (.of ℂ)) [Smooth x] (j : W ⟶ X) [IsOpenImmersion j]
    (M : W.Modules) [IsInvertibleModule W M] :
    ∃ L : X.Modules, IsInvertibleModule X L ∧
      Nonempty ((Scheme.Modules.pullback j).obj L ≅ M) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  let e := j.isoOpensRange
  let N := (Scheme.Modules.pullback e.inv).obj M
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible j.opensRange.toScheme.sheaf.obj
      j.opensRange.toScheme.ringCatSheaf.property N :=
    Stacks.AlgebraicGeometry.SheafOfModules.isInvertible_pullback e.inv M
  have hreg := Smooth.isRegularLocalRing_stalk_complex (f := x)
  obtain ⟨L, hL, ⟨a⟩⟩ :=
    Stacks.AlgebraicGeometry.exists_isInvertible_pullback_iso_of_isLocallyNoetherian
      j.opensRange N (fun y _ => by
        have := hreg y
        exact Stacks.IsRegularLocalRing.uniqueFactorizationMonoid _)
  have he : e.hom ≫ j.opensRange.ι = j := j.isoOpensRange_hom_ι
  exact ⟨L, hL, ⟨(Scheme.Modules.pullbackCongr he.symm).app L ≪≫
    (Scheme.Modules.pullbackComp e.hom j.opensRange.ι).symm.app L ≪≫
    (Scheme.Modules.pullback e.hom).mapIso a.symm ≪≫
    (Scheme.Modules.pullbackComp e.hom e.inv).app M ≪≫
    (Scheme.Modules.pullbackCongr e.hom_inv_id).app M ≪≫
    (Scheme.Modules.pullbackId W).app M⟩⟩


local notation "S" => Spec (CommRingCat.of ℂ)

/-- Extend from a single trivializing open, then identify the pullback on the whole cover
by restricting to a rational slice of the open parameter space. -/
theorem exists_polarization_of_open_parameter {X B E V T W : Scheme.{0}}
    (x : X ⟶ S) [Smooth x] {a : T ⟶ X} {b : T ⟶ E} {c : T ⟶ V}
    {f : X ⟶ B} {π : E ⟶ B} {u : E ⟶ S} {v : V ⟶ S}
    [IsIntegral V] [IsLocallyNoetherian V] [Stacks.AlgebraicGeometry.IsNormal V]
    (hX : IsPullback a b f π) (hV : IsPullback b c u v)
    {n : Type} [Finite n] (i : E ⟶ AffineSpace n S) [IsOpenImmersion i]
    (hi : i ≫ (AffineSpace n S ↘ S) = u) (s : W ⟶ E) [IsOpenImmersion (s ≫ π)]
    (p : S ⟶ W) (hp : (p ≫ s) ≫ u = 𝟙 S)
    (M : V.Modules) [IsInvertibleModule V M] :
    ∃ L : X.Modules, IsInvertibleModule X L ∧
      Nonempty ((Scheme.Modules.pullback a).obj L ≅ (Scheme.Modules.pullback c).obj M) := by
  let d := pullback.fst b s
  let j := d ≫ a
  let r := d ≫ c
  have hsq := (IsPullback.of_hasPullback b s).paste_horiz hX
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq.flip inferInstance
  have : IsInvertibleModule (pullback b s) ((Scheme.Modules.pullback r).obj M) :=
    Stacks.AlgebraicGeometry.SheafOfModules.isInvertible_pullback r M
  obtain ⟨L, hL, ⟨e⟩⟩ :=
    exists_invertible_extension_of_smooth_complex x j ((Scheme.Modules.pullback r).obj M)
  have : IsInvertibleModule T ((Scheme.Modules.pullback a).obj L) :=
    Stacks.AlgebraicGeometry.SheafOfModules.isInvertible_pullback a L
  obtain ⟨N, ⟨eN⟩⟩ := exists_pullback_of_open_parameter v i u hi (p ≫ s) hp hV.flip
    ((Scheme.Modules.pullback a).obj L)
  have hw : ((v ≫ p) ≫ s) ≫ u = 𝟙 V ≫ v := by
    rw [Category.assoc v p s, Category.assoc, hp, Category.comp_id, Category.id_comp]
  let t := hV.lift ((v ≫ p) ≫ s) (𝟙 V) hw
  let z := pullback.lift t (v ≫ p) (hV.lift_fst _ _ hw)
  have hz : z ≫ r = 𝟙 V := by
    unfold r d z
    rw [← Category.assoc, pullback.lift_fst]
    exact hV.lift_snd _ _ hw
  let er : (Scheme.Modules.pullback r).obj N ≅ (Scheme.Modules.pullback r).obj M :=
    (Scheme.Modules.pullbackComp d c).symm.app N ≪≫
      (Scheme.Modules.pullback d).mapIso eN ≪≫
      (Scheme.Modules.pullbackComp d a).app L ≪≫ e
  let er' (F : V.Modules) :
      (Scheme.Modules.pullback z).obj ((Scheme.Modules.pullback r).obj F) ≅ F :=
    (Scheme.Modules.pullbackComp z r).app F ≪≫
      (Scheme.Modules.pullbackCongr hz).app F ≪≫ (Scheme.Modules.pullbackId V).app F
  let eNM : N ≅ M := (er' N).symm ≪≫ (Scheme.Modules.pullback z).mapIso er ≪≫ er' M
  exact ⟨L, hL, ⟨eN.symm ≪≫ (Scheme.Modules.pullback c).mapIso eNM⟩⟩

end HodgeAtoms

end

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The standard approximation admits a section over an affine neighbourhood of any
point of its quotient. The neighbourhood also has a complex point. -/
theorem mkStandardStablePair_section (r : ℕ) (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    let a := (mkStandardStablePair (k := ℂ) (r := r) v d c hc).pair
    ∀ q : a.quotient.left, ∃ (W : Scheme.{0}) (s : W ⟶ a.torsorObject.E.left) (p : S ⟶ W),
      IsOpenImmersion (s ≫ a.torsorObject.π.left) ∧ q ∈ Set.range (s ≫ a.torsorObject.π.left) ∧
      (p ≫ s) ≫ a.torsorObject.E.hom = 𝟙 S := by
  classical
  let h := edidinGrahamStandardPair_geometry (K := ℂ) r (max c 1) (by omega)
  let a := Classical.choose h
  let := a.action
  let B := a.quotient
  let E := a.openTorsor.E
  let π := a.openTorsor.π
  let eps := a.openTorsor.eps
  change ∀ q : B.left, ∃ (W : Scheme.{0}) (s : W ⟶ E.left) (p : S ⟶ W),
    IsOpenImmersion (s ≫ π.left) ∧ q ∈ Set.range (s ≫ π.left) ∧ (p ≫ s) ≫ E.hom = 𝟙 S
  intro q
  obtain ⟨_, _, e, coords, _, _, hrange, hproj, _⟩ := Classical.choose_spec h
  let I := ULift.{0} (Fin r)
  let J := ULift.{0} (Fin (max c 1))
  let A := MvPolynomial.homogeneousSubmodule J ℂ
  let P : Over S := Over.mk (Proj.toSpecZero A ≫ Spec.map
    (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv J ℂ).symm.toRingHom))
  let factors : I → Over S := fun _ => P
  let pr (i : I) : B.left ⟶ Proj A := (e.hom ≫ Pi.π factors i).left
  have pick : ∀ i : I, ∃ j : J, pr i q ∈ Proj.basicOpen A (MvPolynomial.X j) := by
    intro i
    refine TopologicalSpace.Opens.mem_iSup.mp ?_
    rw [show (⨆ j : J, Proj.basicOpen A (MvPolynomial.X j)) = ⊤ from
      Proj.iSup_basicOpen_X_eq_top ℂ J]
    trivial
  choose k hk using pick
  let D : B.left.Opens :=
    ⟨⋂ i, ((pr i ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X (k i))) : Set B.left),
      isOpen_iInter_of_finite fun i => (pr i ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X (k i))).2⟩
  have hq : q ∈ D := Set.mem_iInter.mpr hk
  let F : B.left → B.left.Opens := fun y => if y ∈ D then D else ⊤
  obtain ⟨R, j, hj, hmem, hsub⟩ := Stacks.AlgebraicGeometry.exists_spec_subordinate F
    (fun y => by by_cases hy : y ∈ D <;> simp [F, hy]) q
  have hjD : Set.range j ⊆ (D : Set B.left) := by simpa [F, hq] using hsub
  let : Algebra ℂ R := (Spec.preimage (j ≫ B.hom)).hom.toAlgebra
  let W := (Spec R).asOver S
  have hbase : j ≫ B.hom = W.hom := (Spec.map_preimage (j ≫ B.hom)).symm
  let t : W ⟶ B := Over.homMk j hbase
  let coeff := W.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hr : ∀ i : I, ∃ l : J → Γ(W.left, ⊤),
      IsBlockMap coeff l (t ≫ e.hom ≫ Pi.π factors i).left ∧ W.left.basicOpen (l (k i)) = ⊤ := by
    intro i
    let f : W.left ⟶ Proj A := (t ≫ e.hom ≫ Pi.π factors i).left
    have hf : ⊤ ≤ f ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X (k i)) := by
      intro y _
      exact Set.mem_iInter.mp (hjD ⟨y, rfl⟩) i
    have hP : P.hom = Proj.toSpecCoeff A := by
      rw [Proj.toSpecCoeff_def]
      rfl
    have hcoeff : f ≫ Proj.toSpecCoeff A = W.left.toSpecΓ ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ W.hom.appTop) := by
      rw [← hP]
      exact (Over.w (t ≫ e.hom ≫ Pi.π factors i)).trans
          (Stacks.AlgebraicGeometry.Scheme.toSpecΓ_comp_Spec_map_ΓSpecIso_inv_appTop W.hom).symm
    have hb := isBlockMap_of_preimage_eq_top (c := coeff) f hcoeff (k i) hf
    refine ⟨_, hb, ?_⟩
    rw [← hb.preimage]
    exact top_le_iff.mp hf
  choose l hl hlunit using hr
  let z := fun n => l (coords n).1 (coords n).2
  let V := Over.mk ((AffineSpace (ULift.{0} (Fin a.dimension)) S) ↘ S)
  let m : W ⟶ V := Over.homMk (AffineSpace.homOfVector W.hom z) (AffineSpace.homOfVector_over _ _)
  have hm : ∀ i j, m.left.appTop (AffineSpace.coord S (coords.symm (i,j))) = l i j := by
    intro i j
    refine (AffineSpace.homOfVector_appTop_coord _ _ _).trans ?_
    unfold z
    rw [Equiv.apply_symm_apply]
  have sub : Set.range m.left ⊆ Set.range eps.left := by
    rintro _ ⟨y, rfl⟩
    refine (hrange _).mpr fun i => ⟨k i, ?_⟩
    have htop := hlunit i
    rw [← hm, ← Scheme.preimage_basicOpen_top] at htop
    change y ∈ m.left ⁻¹ᵁ V.left.basicOpen
      (AffineSpace.coord S (coords.symm (i, k i)))
    rw [htop]
    trivial
  have : IsOpenImmersion eps.left := a.isOpen
  let w : W ⟶ E := Over.homMk (IsOpenImmersion.lift eps.left m.left sub) (by
    rw [← Over.w eps, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hw : w ≫ eps = m := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have heq : w ≫ π = t := by
    apply (cancel_mono e.hom).mp
    refine Pi.hom_ext _ _ fun i => ?_
    simp only [Category.assoc]
    apply Over.OverMorphism.ext
    obtain ⟨hf, hfi⟩ := hproj R w i
    rw [hfi]
    have hb := isBlockMap_fromOfGlobalSections coeff
      (fun j : J => (w ≫ eps).left.appTop (AffineSpace.coord S (coords.symm (i,j)))) hf
    have hcoord : (fun j : J => (w ≫ eps).left.appTop
        (AffineSpace.coord S (coords.symm (i,j)))) = l i := by
      rw [hw]
      exact funext (hm i)
    refine hb.unique ?_ ?_
    · refine top_le_iff.mp (le_iSup_of_le (k i) ?_)
      rw [hw, hm, hlunit]
    · rw [hcoord]
      exact hl i
  have hsec : w.left ≫ π.left = j := congrArg (fun f : W ⟶ B => f.left) heq
  have : LocallyOfFiniteType W.hom := by
    rw [← hbase]
    exact MorphismProperty.comp_mem (@LocallyOfFiniteType) j B.hom
      (locallyOfFiniteType_of_isOpenImmersion j) a.finiteType
  have : JacobsonSpace W.left := LocallyOfFiniteType.jacobsonSpace W.hom
  have : Nonempty W.left := ⟨hmem.choose⟩
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints (X := W.left) (Z := Set.univ)
    Set.univ_nonempty isOpen_univ.isLocallyClosed
  obtain ⟨p, hp⟩ := (pointEquivClosedPoint W.hom).symm ⟨y, hy⟩
  exact ⟨W.left, w.left, p, by rw [hsec]; exact hj, by rw [hsec]; exact hmem,
    by rw [Category.assoc, Over.w, hp]⟩

end HodgeAtoms.Stack

end

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor" r => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- For a smooth projective complex variety `V` with an action of the rank-`r` split torus, and
any algebraic associated bundle `Y` over the quotient `B` of the standard stable pair, the bundle
`Y → B` is smooth and projective, `Y` is integral, locally noetherian over `ℂ`, and projective
over `ℂ`. -/
theorem torusBorelAssociatedBundle_properties
    {r : ℕ} (V : SmoothProjectiveComplexVariety)
    [ModObj (GTor r).X V.over]
    {v d : ℤ} {c : ℕ} (hc : d - v < (c : ℤ))
    (a : Stack.EdidinGrahamStablePair (K := ℂ) r v d)
    (ha : a = Stack.mkStandardStablePair (k := ℂ) (r := r) v d c hc)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ V.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hY : IsAlgebraicAssociatedBundle
      (ModObj.smul (M := (GTor r).X) (X := a.pair.torsorObject.E))
      (ModObj.smul (M := (GTor r).X) (X := V.over))
      a.pair.torsorObject.π Y cover) :
    Smooth Y.hom ∧
    AlgebraicGeometry.IsProper Y.hom ∧
    AlgebraicGeometry.IsIntegral Y.left ∧
    AlgebraicGeometry.IsLocallyNoetherian Y.left ∧
    LocallyOfFiniteType ((Over.map a.pair.quotient.hom).obj Y).hom ∧
    AlgebraicGeometry.IsProjective Y.hom ∧
    AlgebraicGeometry.IsProjective ((Over.map a.pair.quotient.hom).obj Y).hom := by
  have hb := torusBorelAssociatedBundle_basic_properties V hc a ha Y cover hY
  have hInt := torusBorelAssociatedBundle_isIntegral V hc a ha Y cover hY
  have hB : AlgebraicGeometry.IsProjective a.pair.quotient.hom := by
    rw [ha]
    exact Stack.mkStandardStablePair_quotient_isProjective r v d c hc
  have hsm : Smooth Y.hom := hb.1
  have hpr : IsProper Y.hom := hb.2.1
  have hdim := Stack.pair_quotient_smoothOfRelativeDimension r a
  have : Smooth a.pair.quotient.hom :=
    SmoothOfRelativeDimension.smooth (n := a.pair.dimension - r) (f := a.pair.quotient.hom)
  have hX : Smooth (Y.hom ≫ a.pair.quotient.hom) := by infer_instance
  obtain ⟨y⟩ := (inferInstance : Nonempty Y.left)
  have hsec : ∀ q : a.pair.quotient.left, ∃ (W : Scheme.{0})
      (s : W ⟶ a.pair.torsorObject.E.left) (p : S ⟶ W),
      IsOpenImmersion (s ≫ a.pair.torsorObject.π.left) ∧
      q ∈ Set.range (s ≫ a.pair.torsorObject.π.left) ∧
      (p ≫ s) ≫ a.pair.torsorObject.E.hom = 𝟙 S := by
    rw [ha]
    exact Stack.mkStandardStablePair_section r v d c hc
  obtain ⟨W, s, p, hs, -, hp⟩ := hsec (Y.hom y)
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  have hT : Stack.IsFppfGTorsor (G := (GTor r).X) π := a.pair.torsorObject.isTorsor
  have : IsAffineHom (GTor r).X.hom := Stack.splitTorus_isAffineHom (K := ℂ) r
  have hAff : IsAffineHom π.left := Stack.fppfTorsor_isAffineHom (G := (GTor r).X) π
  have hpb : IsPullback cover.left (fst U V.over).left Y.hom π.left :=
    ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY).1.map (Over.forget S)
  have hprod := isPullback_overTensor U V.over
  have hv : IsIntegral V.over.left := V.isIntegral
  have hn : IsLocallyNoetherian V.over.left :=
    LocallyOfFiniteType.isLocallyNoetherian V.structureMap
  have hnormal : Stacks.AlgebraicGeometry.IsNormal V.over.left :=
    Stacks.AlgebraicGeometry.isNormal_of_forall_isRegularLocalRing
      (Smooth.isRegularLocalRing_stalk_complex (f := V.structureMap))
  obtain ⟨M, hM, hrel⟩ :=
    Stacks.AlgebraicGeometry.ProperCoherenceWitness.exists_isRelativelyAmple_of_isProjectiveMorphism
      V.structureMap ((isProjective_iff_isProjectiveMorphism _).mp V.projective)
  let := a.pair.action
  let n := ULift.{0} (Fin a.pair.dimension)
  let i : U.left ⟶ AffineSpace n S := a.pair.openTorsor.eps.left
  have hi : IsOpenImmersion i := a.pair.isOpen
  have hiu : i ≫ (AffineSpace n S ↘ S) = U.hom := Over.w a.pair.openTorsor.eps
  obtain ⟨L, hL, ⟨e⟩⟩ := @exists_polarization_of_open_parameter
    Y.left a.pair.quotient.left U.left V.over.left (U ⊗ V.over).left W
    (Y.hom ≫ a.pair.quotient.hom) hX cover.left (fst U V.over).left (snd U V.over).left
    Y.hom π.left U.hom V.over.hom hv hn hnormal hpb hprod n inferInstance i hi hiu s hs p hp M hM
  have hpol := @isRelativelyAmple_of_trivialization Y.left a.pair.quotient.left U.left
    V.over.left (U ⊗ V.over).left S Y.hom π.left hT.isFlat hT.isSurjective inferInstance
    cover.left (fst U V.over).left (snd U V.over).left U.hom V.over.hom hpb hprod L hL M hM hrel e
  have hproj := isProjective_of_relativePolarization Y.hom a.pair.quotient.hom hB L hpol
  exact ⟨hb.1, hb.2.1, hInt, hb.2.2.1, hb.2.2.2, hproj, isProjective_comp hproj hB⟩

/-- The `n`-fold fibre product over `B` of an algebraic associated bundle `Y` for a smooth
projective `V` is integral, locally noetherian, projective over `ℂ`, and locally of finite type
over `ℂ`. -/
theorem torusBorelAssociatedBundle_fibreProduct_properties
    {r : ℕ} (V : SmoothProjectiveComplexVariety)
    [ModObj (GTor r).X V.over]
    {v d : ℤ} {c : ℕ} (hc : d - v < (c : ℤ))
    (a : Stack.EdidinGrahamStablePair (K := ℂ) r v d)
    (ha : a = Stack.mkStandardStablePair (k := ℂ) (r := r) v d c hc)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ V.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hY : IsAlgebraicAssociatedBundle
      (ModObj.smul (M := (GTor r).X) (X := a.pair.torsorObject.E))
      (ModObj.smul (M := (GTor r).X) (X := V.over))
      a.pair.torsorObject.π Y cover)
    (n : ℕ) :
    let P := (Over.map a.pair.quotient.hom).obj (∏ᶜ (fun _ : Fin n => Y))
    AlgebraicGeometry.IsIntegral P.left ∧
    AlgebraicGeometry.IsLocallyNoetherian P.left ∧
    AlgebraicGeometry.IsProjective P.hom ∧
    LocallyOfFiniteType (P.left ↘ S) := by
  let P := (Over.map a.pair.quotient.hom).obj (∏ᶜ (fun _ : Fin n => Y))
  have hB : AlgebraicGeometry.IsProjective a.pair.quotient.hom := by
    rw [ha]
    exact Stack.mkStandardStablePair_quotient_isProjective r v d c hc
  have hYp := (torusBorelAssociatedBundle_properties V hc a ha Y cover hY).2.2.2.2.2.1
  have hP : AlgebraicGeometry.IsProjective P.hom :=
    isProjective_comp (isProjective_finiteProduct (fun _ : Fin n => Y) (fun _ => hYp)) hB
  have : IsProper P.hom := Stacks.AlgebraicGeometry.isProper_of_isProjectiveMorphism P.hom
    ((isProjective_iff_isProjectiveMorphism P.hom).mp hP)
  have hft : LocallyOfFiniteType P.hom := inferInstance
  exact ⟨torusBorelAssociatedBundle_fibrePower_isIntegral V hc a ha Y cover hY n,
    LocallyOfFiniteType.isLocallyNoetherian P.hom, hP, hft⟩

end HodgeAtoms

end

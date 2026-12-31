module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.modelMapRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import StacksFrontier.AlgebraicGeometry.Flatness.QuotientBaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- A frame of the pullback of `M` along `a` restricts to a frame of its pullback along `j ≫ a`. -/
noncomputable def pullbackFrameRestrict {V W Z : Scheme.{u}} (j : V ⟶ W) (a : W ⟶ Z)
    {M : Z.Modules} (e : (pullback a).obj M ≅ 𝟙_ W.Modules) :
    (pullback (j ≫ a)).obj M ≅ 𝟙_ V.Modules :=
  ((pullbackComp j a).app M).symm ≪≫ (pullback j).mapIso e ≪≫ pullbackObjUnitIso j

/-- The structure sheaf of an affine scheme as the sheaf of the ring in the larger universe form
used by `IsSchemeAffineKoszulTrace`. -/
noncomputable def unitIsoTildeULift (B : Type u) [CommRing B] :
    𝟙_ (Spec (CommRingCat.of B)).Modules ≅ tilde (ModuleCat.of B (ULift.{u} B)) :=
  tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B)).mapIso
    (ULift.moduleEquiv.toModuleIso :
      ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm

/-- A frame of a line on the curve over `Spec A`, restricted along a map `g` of affine schemes. -/
noncomputable def lineFrameRestrict {B B' : Type u} [CommRing B] [CommRing B'] {C : Scheme.{u}}
    (g : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) (k : Spec (CommRingCat.of B) ⟶ C)
    {L : C.Modules} (ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B (ULift.{u} B))) :
    (pullback (g ≫ k)).obj L ≅ tilde (ModuleCat.of B' (ULift.{u} B')) :=
  pullbackFrameRestrict g k (ℓ ≪≫ (unitIsoTildeULift B).symm) ≪≫ unitIsoTildeULift B'

/-- A frame of the target line over `Spec A`, restricted along a map `j` of affine schemes. -/
noncomputable def targetFrameRestrict {A A' : Type u} [CommRing A] [CommRing A'] {P : Scheme.{u}}
    (j : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A)) (a : Spec (CommRingCat.of A) ⟶ P)
    {T : P.Modules} (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) :
    (pullback (j ≫ a)).obj T ≅ tilde (ModuleCat.of A' A') :=
  pullbackFrameRestrict j a (t ≪≫ tildeSelf) ≪≫ tildeSelf.symm

/-- The restricted frame of the line is the pulled back frame followed by the frame of the pullback of
the structure sheaf. -/
theorem lineFrameRestrict_eq {B B' : Type u} [CommRing B] [CommRing B'] {C : Scheme.{u}}
    (g : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B)) (k : Spec (CommRingCat.of B) ⟶ C)
    {L : C.Modules} (ℓ : (pullback k).obj L ≅ tilde (ModuleCat.of B (ULift.{u} B))) :
    lineFrameRestrict g k ℓ =
      ((pullbackComp g k).app L).symm ≪≫ (pullback g).mapIso ℓ ≪≫ affineUnitFrame g := by
  ext1
  simp only [lineFrameRestrict, pullbackFrameRestrict, affineUnitFrame_eq, unitIsoTildeULift,
    Functor.mapIso_trans, Iso.trans_assoc]
  rfl

/-- The restricted frame of the target line is the pulled back frame followed by the frame of the
pullback of the structure sheaf. -/
theorem targetFrameRestrict_eq {A A' : Type u} [CommRing A] [CommRing A'] {P : Scheme.{u}}
    (j : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A)) (a : Spec (CommRingCat.of A) ⟶ P)
    {T : P.Modules} (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)) :
    targetFrameRestrict j a t =
      ((pullbackComp j a).app T).symm ≪≫ (pullback j).mapIso t ≪≫ affineSelfFrame j := by
  ext1
  simp only [targetFrameRestrict, pullbackFrameRestrict, affineSelfFrame_eq,
    Functor.mapIso_trans, Iso.trans_assoc]

/-- The affine Koszul trace condition restricts to smaller affine opens, for the restricted
sequence and the restricted frames. -/
theorem IsSchemeAffineKoszulTrace.restrict
    {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules) (T : P.Modules) {c : ℕ}
    (τ : R[i].obj ((D[C, -1]).obj L) ⟶ (D[P, -1 - c]).obj T)
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (sq' : IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))))))) i
      (Spec.map (CommRingCat.ofHom φ) ≫ a))
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (h : IsSchemeAffineKoszulTrace i L T τ r a k sq ℓ t) :
    IsSchemeAffineKoszulTrace i L T τ (φ ∘ r) (Spec.map (CommRingCat.ofHom φ) ≫ a) _ sq'
      (lineFrameRestrict _ k ℓ) (targetFrameRestrict _ a t) := by
  have hs : Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))) =
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))).map φ := by
    rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange]
    simp only [Ideal.map_ofList, List.map_ofFn]
  have sq0 := IsPullback.of_right sq' (by
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl) sq
  have hflat : φ.Flat := Flat.SpecMap_iff.mp
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom φ)))
  have hreg' := Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat φ hflat r hreg
  obtain ⟨hm, σ, hσ, he⟩ := (isSchemeAffineKoszulTrace_iff i L T τ r a k sq ℓ t).mp h
  obtain ⟨σ', hσ', -⟩ := IsKoszulTopEvaluation.existsUnique (φ ∘ r) hreg' (ModuleCat.of A' A')
    ((-1 : A') ^ (c * (c - 1) / 2))
  have hq := quotientSheafBaseChange_isIso φ _ _ hI hs
  let e := @asIso _ _ _ _ _ hq
  have G3 := isSchemeAffineKoszulEta_restrict φ r hI sq0 e rfl
  have hK := isSchemeAffineKoszulModelMap_restrict φ r hI hreg e rfl ((-1) ^ (c * (c - 1) / 2))
    σ (by push_cast; exact hσ) σ' (by push_cast; exact hσ')
  have G2 := isSchemeAffinePullSingle_comp (Spec.map (CommRingCat.ofHom φ)) a (-1 - c) t
    (affineSelfFrame _)
  rw [← targetFrameRestrict_eq] at G2
  have G1 := isSchemeAffineBaseChangeMap_restrict i L φ r hI a k sq sq' sq0 ℓ
  rw [← lineFrameRestrict_eq] at G1
  have hs1 : IsIso (isSchemeAffinePullSingle (Spec.map (CommRingCat.ofHom φ)) (-1) e) :=
    isSchemeAffinePullSingle_isIso _ _ _
  have hE := isSchemeAffineKoszulEta_isIso r
  have hE' := isSchemeAffineKoszulEta_isIso (φ ∘ r)
  have hθ : IsIso (isSchemeAffineBaseChangeMap _ _ (φ ∘ r) _ _ sq0 (affineUnitFrame _)) := by
    have h1 := @IsIso.comp_isIso _ _ _ _ _ _ _ hs1 hE'
    rw [← G3] at h1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ hE) h1
  obtain ⟨hm', he'⟩ := trace_chase
    (Scheme.Modules.derivedPullbackComp (Spec.map (CommRingCat.ofHom φ)) a) hm hs1 hθ he G1 G2 G3 hK
  exact (isSchemeAffineKoszulTrace_iff i L T τ (φ ∘ r) _ _ sq' _ _).mpr ⟨hm', σ', hσ', he'⟩

end HodgeAtoms

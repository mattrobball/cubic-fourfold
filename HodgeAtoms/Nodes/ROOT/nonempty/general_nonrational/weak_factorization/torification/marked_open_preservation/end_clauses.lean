module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_torifying_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_torifying_open.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.marked_open_preservation.free_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.stable_image_open
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.IsoLocus
import Hironaka.Resolution.Algebraic.Kol07.Thm36.CentersOverSupport
import Hironaka.Scheme.BlowUpSequence.PullbackSnc
import StacksFrontier.AlgebraicGeometry.RestrictIso
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# The clauses of marked open preservation at one end of the cobordism
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- An ideal sheaf whose support misses an affine open is the unit ideal there. -/
theorem ideal_eq_top_of_forall_notMem_support {X : Scheme} (I : X.IdealSheafData)
    (U : X.affineOpens) (h : ∀ x ∈ U.1, x ∉ I.support) : I.ideal U = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let z : Spec Γ(X, U.1) := ⟨m, hm.isPrime⟩
  have hz : U.2.fromSpec z ∈ U.1 := by
    have h1 : U.2.fromSpec z ∈ Set.range U.2.fromSpec := ⟨z, rfl⟩
    rwa [U.2.range_fromSpec] at h1
  refine h _ hz ((Scheme.IdealSheafData.mem_support_iff_of_mem hz).2 ?_)
  rw [Scheme.mem_zeroLocus_iff]
  intro f hf hbf
  have h2 : z ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen f := hbf
  rw [U.2.fromSpec_preimage_basicOpen] at h2
  exact h2 (hle hf)

/-- A morphism which is a composite of an isomorphism, a morphism invertible over `U`, and an
isomorphism, is invertible over any open whose preimage lies in `U`. -/
private theorem isIso_restrict_of_conj {A B C D : Scheme} (e₁ : A ⟶ B) [IsIso e₁] (f : B ⟶ C)
    (e₂ : C ⟶ D) [IsIso e₂] (V : D.Opens) (U : C.Opens) (hf : IsIso (f ∣_ U))
    (hle : e₂ ⁻¹ᵁ V ≤ U) : IsIso ((e₁ ≫ f ≫ e₂) ∣_ V) := by
  have : IsIso (f ∣_ e₂ ⁻¹ᵁ V) := Stacks.RestrictIso.isIso_morphismRestrict_of_le f hle hf
  have h1 : IsIso (e₁ ∣_ (f ≫ e₂) ⁻¹ᵁ V) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) ‹IsIso e₁› _
  have h2 : IsIso (e₂ ∣_ V) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) ‹IsIso e₂› _
  rw [morphismRestrict_comp, morphismRestrict_comp]
  exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' this h2)

/-- One side of the canonical toroidal lift is an isomorphism over a smooth open which misses
the support of the pulled back ideal; no principalization center meets the inverse image of the
open, and that inverse image lies in the torifying open. -/
theorem canonicalToroidalLiftSide_over_open
    (BR : BlowUpSequenceFunctor (ReducedEquidimensionalScheme ℂ))
    {W Wtor Y Z : Over 𝐒} {Q : Scheme}
    [IsIntegral Wtor.left] [IsSeparated Wtor.hom]
    [LocallyOfFiniteType Wtor.hom] [QuasiCompact Wtor.hom]
    [IsIntegral Z.left] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (s : W.left ⟶ Q) (J : Q.IdealSheafData) (f : Wtor.left ⟶ W.left)
    (Utor : Wtor.left.Opens) (rho : Y ⟶ W) (r : Z ⟶ Y) (h : Z ⟶ Wtor)
    (hL : IsCanonicalToroidalLiftSide BR s J f Utor rho r h)
    (O : W.left.Opens) (hO : Smooth (O.ι ≫ W.hom)) (hJ : ∀ y ∈ O, y ∉ (J.comap s).support) :
    IsIso (rho.left ∣_ O) ∧ IsIso (r.left ∣_ (rho.left ⁻¹ᵁ O)) ∧
    (∀ (T : Triple ℂ) (hTX : T.X.left = Y.left)
      (_hTI : T.I = ((J.comap s).comap rho.left).comap (eqToHom hTX))
      (hZ : Z.left = (Hironaka.Sequence.BP T).last),
      T.X.hom = eqToHom hTX ≫ Y.hom →
      IsEmpty T.E.ι →
      r.left = eqToHom hZ ≫ ((Hironaka.Sequence.BP T).composite ≫ eqToHom hTX) →
      ∀ j : Fin (Hironaka.Sequence.BP T).length,
        Disjoint (Set.range ((Hironaka.Sequence.BP T).center j).subschemeι.base)
          (Set.preimage ((Hironaka.Sequence.BP T).stageMap j.castSucc ≫ eqToHom hTX).base
            (rho.left ⁻¹ᵁ O : Set Y.left))) ∧
    (r.left ≫ rho.left) ⁻¹ᵁ O ≤
      canonicalTorifyingOpen (J.comap s) (r.left ≫ rho.left) := by
  -- points of a triple over the open miss the support of its ideal
  have hmiss : ∀ (T : Triple ℂ) (hTX : T.X.left = Y.left),
      T.I = ((J.comap s).comap rho.left).comap (eqToHom hTX) →
      ∀ z : T.X.left, rho.left (eqToHom hTX z) ∈ O → z ∉ T.I.support := by
    intro T hTX hTI z hz hzI
    rw [hTI, mem_support_comap_iff_apply, mem_support_comap_iff_apply] at hzI
    exact hJ _ hz hzI
  obtain ⟨-, -, -, -, X, T, -, -, hTX, hTI, hZ, -, -, hE, -, -, hr, -, -, -, -, -, -, -, -, -,
    hiso⟩ := (isCanonicalToroidalLiftSide_iff BR s J f Utor rho r h).1 hL
  refine ⟨hiso O hO, ?_, ?_, ?_⟩
  · rw [hr]
    refine isIso_restrict_of_conj (eqToHom hZ) (Hironaka.Sequence.BP T).composite (eqToHom hTX)
      _ _ (Hironaka.Sequence.BP_isIso_restrict T) ?_
    intro z hz
    change z ∉ T.I.support ⊔ T.E.singularLocus
    have hsing : T.E.singularLocus = ⊥ := by
      have := hE
      exact iSup_of_empty _
    rw [hsing, sup_bot_eq]
    exact hmiss T hTX hTI z hz
  · intro T' hTX' hTI' hZ' _ hE' _ j
    rw [Set.disjoint_left]
    intro z hz hzO
    rw [Scheme.IdealSheafData.range_subschemeι] at hz
    have h1 := Hironaka.Resolution.stageMap_mem_support_of_mem_center_BP T' hE' j hz
    refine hmiss T' hTX' hTI' _ ?_ h1
    exact hzO
  · intro z hz
    rw [mem_canonicalTorifyingOpen]
    exact hJ _ hz

/-- At one end of a cobordism, the image in the geometric quotient of a free open is a smooth
open which misses the support of the pullback of an ideal sheaf whose pullback to the cobordism
misses the open. -/
theorem exists_smooth_open_image_of_free
    {B : Scheme} (b : B ⟶ 𝐒) [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b]
    [QuasiCompact b] [Smooth b] (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk b)]
    (Q : Over 𝐒) [IsSeparated Q.hom] (q : Over.mk b ⟶ Q) [IsAffineHom q.left]
    (hinv : γ[𝐆, Over.mk b] ≫ q = snd 𝐆 (Over.mk b) ≫ q) (e : Bool)
    {U : B.Opens} (hU : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.2.1 e U)
    (stable : let := ClosedPointAction.action b
      ∀ (u : ℂˣ) (y : closedPoints B), y.val ∈ U → (u • y).val ∈ U)
    {P : Scheme} (p : P ⟶ 𝐒) (pi : Over.mk (U.ι ≫ b) ⟶ Over.mk p)
    (geometric : (quotients b normal).2.2.1 U stable p pi)
    (W : B.Opens)
    (stableW : let := ClosedPointAction.action b
      ∀ (u : ℂˣ) (y : closedPoints B), y.val ∈ W → (u • y).val ∈ W)
    (hfree : ∀ x : closedPoints B, x.val ∈ W →
      let := ClosedPointAction.action b
      MulAction.stabilizer ℂˣ x = ⊥)
    (horb : ∀ x : closedPoints B, x.val ∈ W →
      IsClosed (Set.range (ClosedPointAction.orbit b x).left))
    (J : Q.left.IdealSheafData) (s : P ⟶ Q.left) (hs : pi.left ≫ s = U.ι ≫ q.left)
    (hJ : ∀ y ∈ W, y ∉ (J.comap q.left).support) :
    ∃ O : P.Opens, (O : Set P) = pi.left '' {x : U.toScheme | x.val ∈ W} ∧
      Smooth (O.ι ≫ p) ∧ ∀ y ∈ O, y ∉ (J.comap s).support := by
  have hopen := geometricQuotient_stable_image_isOpen b normal U stable p pi geometric W stableW
  refine ⟨⟨_, hopen⟩, rfl, ?_, ?_⟩
  · exact smooth_geometricQuotient_image_of_free b normal Q q hinv e hU stable p pi geometric W
      hfree horb _ rfl
  · rintro y ⟨u, hu, rfl⟩ hy
    rw [mem_support_comap_iff_apply] at hy
    have h1 : s (pi.left u) = q.left (U.ι u) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hs]
    rw [h1] at hy
    exact hJ _ hu ((mem_support_comap_iff_apply _ _ _).2 hy)

end HodgeAtoms

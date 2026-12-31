module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.torus_geometrically_irreducible
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.ample_dual_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.invariant_invertible_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.invariant_ideal_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.dual_linearization_exists

/-!
# An ample linearized line bundle on a resolved model

Let `Z ⟶ P` be a projective birational morphism over a closed point `z : Z ⟶ Spec ℂ`, invariant
under an action of `G_m`, that is an isomorphism over the complement of the support of an effective
Cartier ideal sheaf `K0` on `P` with relatively ample inverse class. Then `Z` carries a `G_m`-linearized
line bundle that is relatively ample for `Z ⟶ P ⟶ Y`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "𝐂" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- **A linearized ample line bundle on a resolved model.** Let `Z ⟶ P ⟶ Y` be morphisms over a
point `z : Z ⟶ Spec ℂ`, with `P` integral, regular and noetherian, `Z` integral and noetherian,
and `Z` carrying a `G_m`-action. Let `sg : Z ⟶ P` be projective, an isomorphism over the open
complement of the support of an effective Cartier ideal sheaf `K0` on `P` whose dual line bundle
class is relatively ample for `P ⟶ Y`, and whose support is not everything and is invariant under
the action on `G_m × Z`. Then there is an invertible sheaf `L` on `Z`, relatively ample for
`Z ⟶ Y`, carrying a coherent `G_m`-linearization. -/
@[blueprint "HodgeAtoms.exists_linearized_ample_of_projective_model"]
theorem exists_linearized_ample_of_projective_model
    {Z P Y : Scheme.{0}} (z : Z ⟶ 𝐂) (r : P ⟶ Y) (sg : Z ⟶ P)
    [ModObj 𝐆 (Over.mk z)] [IsIntegral Z] [IsNoetherian Z]
    [IsIntegral P] [IsLocallyNoetherian P] [CompactSpace P] [CompactSpace Y]
    [IsIntegral (𝐆 ⊗ Over.mk z).left] [IsNoetherian (𝐆 ⊗ Over.mk z).left]
    (normal : ∀ x : (𝐆 ⊗ Over.mk z).left, IsIntegrallyClosed ((𝐆 ⊗ Over.mk z).left.presheaf.stalk x))
    (hP : ∀ x : P, IsRegularLocalRing (P.presheaf.stalk x))
    [IsGrothendieckProjective sg]
    (K0 : P.IdealSheafData) (hK0 : K0.IsEffectiveCartier)
    (hsg : IsIso (sg ∣_ K0.support.compl))
    (hamp : ((LineBundleClass.mk hK0.toInvertibleSheaf)⁻¹).IsRelativelyAmple r)
    (hF : ∀ x : (𝐆 ⊗ Over.mk z).left, γ[𝐆, Over.mk z].left x ∈ sg ⁻¹' (K0.support : Set P) ↔
      (snd 𝐆 (Over.mk z)).left x ∈ sg ⁻¹' (K0.support : Set P))
    (hFne : (K0.support : Set P) ≠ Set.univ) :
    ∃ L : InvertibleSheaf Z,
      (LineBundleClass.mk L).IsRelativelyAmple (sg ≫ r) ∧
        Nonempty (CoherentLinearizationGeneral (G := 𝐆) z L.obj) := by
  -- The open complement of the support is nonempty.
  have hVne : Nonempty K0.support.compl := by
    have h : ∃ p, p ∉ (K0.support : Set P) := by
      by_contra h
      push Not at h
      apply hFne
      ext p
      exact ⟨fun _ => trivial, fun _ => h p⟩
    obtain ⟨p, hp⟩ := h
    exact ⟨⟨p, hp⟩⟩
  -- Step 1: `sg` is the blow-up of an ideal `I` with support in `K0.support`.
  let V : P.Opens := K0.support.compl
  obtain ⟨I, hIne, hIcompl, hblow⟩ :=
    exists_isBlowUp_of_isGrothendieckProjective hP sg V
  have hIK : I.support ≤ K0.support := by
    intro x hx
    by_contra hxnot
    let v : V := ⟨x, hxnot⟩
    have htop : (I.comap V.ι).support = ⊥ := by
      rw [hIcompl, Scheme.IdealSheafData.support_top]
    have h1 : I.support.preimage V.ι.continuous = (⊥ : TopologicalSpace.Closeds V) := by
      rw [← Scheme.IdealSheafData.support_comap, htop]
    have h2 : v ∈ (I.support.preimage V.ι.continuous : Set V) := by
      show V.ι v ∈ (I.support : Set P)
      simpa using hx
    rw [h1] at h2
    have h3 : (v : V) ∈ ((⊥ : TopologicalSpace.Closeds V) : Set V) := h2
    rw [TopologicalSpace.Closeds.coe_bot] at h3
    exact h3
  -- Step 2: the divisor on `Z`.
  obtain ⟨D, hD, hDsupp, hDamp⟩ :=
    exists_isEffectiveCartier_inv_isRelativelyAmple r hblow hK0 hamp hIK
  -- `sg⁻¹'(K0.support) ≠ univ`: take a point of the nonempty complement `V = K0.support.compl`.
  have hFneZ : (sg ⁻¹' (K0.support : Set P)) ≠ Set.univ := by
    intro h
    rw [Set.eq_univ_iff_forall] at h
    obtain ⟨y, hy⟩ := hVne
    have hy' : y ∈ V := hy
    let x₀ : (sg ⁻¹ᵁ V).toScheme := inv (sg ∣_ V) ⟨y, hy'⟩
    have h1 := morphismRestrict_ι sg V
    have h2 : sg ((sg ⁻¹ᵁ V).ι x₀) = V.ι ((sg ∣_ V) x₀) := by
      have := congrArg (fun f : (sg ⁻¹ᵁ V).toScheme ⟶ P => f x₀) h1
      exact this.symm
    have h3 : (sg ∣_ V) x₀ = ⟨y, hy'⟩ :=
      congrArg (fun g : V.toScheme ⟶ V.toScheme => g ⟨y, hy'⟩)
        (IsIso.inv_hom_id (sg ∣_ V))
    have h4 : sg ((sg ⁻¹ᵁ V).ι x₀) ∈ (K0.support : Set P) := h _
    rw [h2, h3, Scheme.Opens.ι_apply] at h4
    exact hy h4
  -- Step 3: `D` is invariant under the action.
  have hstrip : ∀ x : Z, x ∈ D.support → x ∈ sg ⁻¹' (K0.support : Set P) := by
    intro x hx
    exact hDsupp hx
  -- smoothness and geometric irreducibility of `G_m` over `ℂ`
  have hSmooth : Smooth (𝐆).hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g hg => by simpa using hg
  have hGeom : GeometricallyIrreducible (𝐆).hom := torus_geometricallyIrreducible
  have hinv : D.comap γ[𝐆, Over.mk z].left = D.comap (snd 𝐆 (Over.mk z)).left := by
    refine comap_smul_eq_comap_snd_of_isInvertible (F := sg ⁻¹' (K0.support : Set P))
      𝐆 (Over.mk z) normal ?_ ?_ ?_ ?_ ?_
    · exact (isEffectiveCartier_iff_isInvertible D).mp hD
    · exact (K0.support.isClosed.preimage sg.continuous)
    · exact hFneZ
    · exact hF
    · exact hstrip
  -- Step 4: `D` is linearized.
  have hlin : Nonempty (CoherentLinearizationGeneral (G := 𝐆) z hD.toInvertibleSheaf.obj) :=
    exists_linearization_of_invariant_ideal z hD hinv
  obtain ⟨lin⟩ := hlin
  -- Step 5: the dual is linearized and relatively ample.
  obtain ⟨dl, -⟩ := dualLinearization_exists z hD.toInvertibleSheaf lin
  refine ⟨hD.toInvertibleSheaf.dual, ?_, ⟨dl⟩⟩
  have h1 : ((LineBundleClass.mk hD.toInvertibleSheaf)⁻¹).IsRelativelyAmple (sg ≫ r) := hDamp
  rwa [LineBundleClass.inv_mk] at h1

end HodgeAtoms

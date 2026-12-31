module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.laurent_chart_no_extension_range_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.orbit_factor_through_affine_closed_fiber

/-!
# Closed points of a cobordism with no limit, and free closed points
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms



variable {K : Type} [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒

/-- At a closed point with trivial stabilizer, the unit germ has every character, so the
local character ideal is the unit ideal for every integer `c`. -/
theorem torificStalkCharacterIdeal_eq_top_of_trivial_stabilizer
    {B : Scheme} (b : B ⟶ 𝐒) [LocallyOfFiniteType b] [ModObj 𝐆 (Over.mk b)]
    (p : closedPoints B) (c : ℤ)
    (hfree : letI := ClosedPointAction.action b
             MulAction.stabilizer Kˣ p = ⊥) :
    torificStalkCharacterIdeal b p c = ⊤ := by
  letI := ClosedPointAction.action b
  rw [torificStalkCharacterIdeal_eq_span]
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.subset_span
  intro t ht
  have ht1 : t = 1 := by simpa [hfree] using ht
  subst t
  simp

/-- A closed point of a birational cobordism with a relatively affine action which lies in both
the source open and the target open has a closed orbit. -/
theorem isClosed_orbit_of_mem_sourceOpen_targetOpen
    {B : Scheme} (b : B ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (Q : Over 𝐒)
    [AlgebraicGeometry.IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (p : closedPoints B) (hp1 : p.val ∈ cob.sourceOpen) (hp2 : p.val ∈ cob.targetOpen) :
    IsClosed (Set.range (ClosedPointAction.orbit b p).left) := by
  obtain ⟨Z, i, f, hAff, hCI, hf⟩ :=
    orbit_factor_through_affine_closed_fiber b Q pi hpi hpi_good p
  letI := hAff
  have hno : ∀ e : Bool, ¬ ∃ g : 𝐀 ⟶ Over.mk (i ≫ b),
      (OrbitLimits.construction b normal).val.1 e ≫ g = f := by
    rintro e ⟨g, hg⟩
    have hext : Nonempty ((OrbitLimits.construction b normal).val.2.2.2.1 e p) :=
      ⟨⟨g ≫ Over.homMk i rfl, by
        calc (OrbitLimits.construction b normal).val.1 e ≫ (g ≫ (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b))
            = ((OrbitLimits.construction b normal).val.1 e ≫ g) ≫ (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b) :=
            (Category.assoc _ _ _).symm
          _ = f ≫ (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b) := by rw [hg]
          _ = ClosedPointAction.orbit b p := hf⟩⟩
    cases e with
    | false =>
      have hrep : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.1 false =
          {x : closedPoints B | x.val ∈ cob.sourceOpen} :=
        cob.sourceOpen_represents_no_limit
      have hlocus : p ∈ (OrbitLimits.construction b normal).val.2.2.2.2.2.2.1 false := by
        rw [hrep]
        exact hp1
      exact hlocus hext
    | true =>
      have hrep : (OrbitLimits.construction b normal).val.2.2.2.2.2.2.1 true =
          {x : closedPoints B | x.val ∈ cob.targetOpen} :=
        cob.targetOpen_represents_no_limit
      have hlocus : p ∈ (OrbitLimits.construction b normal).val.2.2.2.2.2.2.1 true := by
        rw [hrep]
        exact hp2
      exact hlocus hext
  have hclosedf := laurent_chart_no_extension_range_isClosed b normal (i ≫ b) f hno
  have hleft : f.left ≫ i = (ClosedPointAction.orbit b p).left := by
    have h := congrArg Over.Hom.left hf
    simpa only [Over.comp_left, Over.homMk_left] using h
  rw [← hleft]
  change IsClosed (Set.range (⇑i ∘ ⇑f.left))
  rw [Set.range_comp]
  exact hCI.isClosedEmbedding.isClosedMap _ hclosedf

end HodgeAtoms

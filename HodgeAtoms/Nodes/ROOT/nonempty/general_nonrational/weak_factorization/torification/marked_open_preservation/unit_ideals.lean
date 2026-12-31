module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.free_point_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_generators.stalk_transport
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-!
# The torific ideals are the unit ideal at free points
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ)

/-- On an open set whose closed points have trivial stabilizer and closed orbit, every
`k`-torific ideal and every torific product ideal is the unit ideal. -/
theorem torificIdeals_notMem_support_of_free
    {B : Scheme} (b : B ⟶ 𝐒)
    [IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    [Smooth b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (hQE : quasiElementary b normal)
    (Q : Over 𝐒)
    [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (hloc :
      have : IsIntegral (Over.mk b).left := ‹_›
      have : IsSeparated (Over.mk b).hom := ‹_›
      have : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      have : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction ℂ (Over.mk b) actB Q pi hpi hpi_good)
    (S : Set B) (hS : IsOpen S)
    (hfree : ∀ x : closedPoints B, x.val ∈ S →
      let := ClosedPointAction.action b
      MulAction.stabilizer ℂˣ x = ⊥)
    (horb : ∀ x : closedPoints B, x.val ∈ S →
      IsClosed (Set.range (ClosedPointAction.orbit b x).left)) :
    (∀ (k : ℤ), ∀ y ∈ S, y ∉ ((torificIdeals ℂ).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc k).support) ∧
    ∀ (n : ℕ) (c : Fin n → ℤ) (hc : (torificIdeals ℂ).2.2.1 B b n c),
      ∀ y ∈ S, y ∉ ((torificIdeals ℂ).2.2.2 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi
        hpi_good hloc n c hc).1.support := by
  have h1 : ∀ (k : ℤ), ∀ y ∈ S, y ∉ ((torificIdeals ℂ).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc k).support := by
    intro k y hy hyI
    have : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace b
    set I := (torificIdeals ℂ).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc k with hIdef
    obtain ⟨x, ⟨hxS, hxI⟩, hxc⟩ := nonempty_inter_closedPoints
      (Z := S ∩ (I.support : Set B)) ⟨y, hy, hyI⟩
      (hS.isLocallyClosed.inter I.support.isClosed.isLocallyClosed)
    refine (I.mem_support_iff_stalkIdeal_ne_top x).1 hxI ?_
    have h := (torificIdeals_character_ideal b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc k).2 ⟨x, hxc⟩
      (notMem_iUnion_nonclosed_orbits b (horb ⟨x, hxc⟩ hxS))
    exact h.trans (torificStalkCharacterIdeal_eq_top_of_trivial_stabilizer b ⟨x, hxc⟩ k
      (hfree ⟨x, hxc⟩ hxS))
  refine ⟨h1, fun n c hc y hy hyI => ?_⟩
  rw [(torificIdeals_blowup b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc n c hc).1, Scheme.IdealSheafData.support_finset_prod] at hyI
  have h2 : ∀ t : Finset (Fin n), y ∈ t.sup (fun j => ((torificIdeals ℂ).2.1 B b normal X₁ X₂ x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc (c j)).support) → False := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun h => h
    | insert a t _ ih =>
      rw [Finset.sup_insert]
      rintro (h | h)
      · exact h1 _ y hy h
      · exact ih h
  exact h2 _ hyI

end HodgeAtoms

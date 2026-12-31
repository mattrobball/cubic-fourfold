module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.open_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.SheafLevelMayerVietoris
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.slice_injectives
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import TauCeti.AlgebraicGeometry.Scheme.Opens

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Enough injectives for sheaves of modules in universe `u + 1` over the small étale ring of a
stack, from the Grothendieck-abelian instance at independent universes. -/
instance enoughInjectivesSchemeEtaleRing {X : StackInGroupoids.{u}} :
    EnoughInjectives (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) := by
  have := Stacks.SheafOfModules.isGrothendieckAbelianU.{0, u + 1, u + 1}
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
  exact IsGrothendieckAbelian.enoughInjectives

/-- Sheaves of modules over the small étale ring of a stack in universe `u + 1` have injective
resolutions. -/
instance hasInjectiveResolutionsSchemeEtaleRing {X : StackInGroupoids.{u}} :
    HasInjectiveResolutions (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
  inferInstance

section Induction

variable {Y : Scheme.{u}} {D' : Type*} [Category D'] [Abelian D']
  [HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)]
  (F : SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) ⥤ D') [F.Additive]
  (Q : ObjectProperty D') [Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass Q]
  (M : SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))

/-- All right derived functors of `j_{U,*} j_U^{-1} ⋙ F` at `M` lie in `Q`. -/
def DerivedIn (U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) : Prop :=
  ∀ n : ℕ, Q (((Stacks.CechSite.SheafLevel.directImageComp
    (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) F
    U).rightDerived n).obj M)

/-- The Mayer–Vietoris step for an arbitrary square: no concrete object is unfolded here. -/
theorem derivedIn_of_square
    (sq : Square (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor))
    [Mono sq.f₂₄] [Mono sq.f₃₄] (hpb : sq.IsPullback)
    (hcov : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈
      etaleTopology (schemeStack Y).toSchPseudofunctor sq.X₄)
    (h₁ : DerivedIn F Q M sq.X₁) (h₂ : DerivedIn F Q M sq.X₂) (h₃ : DerivedIn F Q M sq.X₃) :
    DerivedIn F Q M sq.X₄ := by
  haveI : ∀ V : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor,
      (Stacks.CechSite.SheafLevel.directImage
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
        V).PreservesInjectiveObjects :=
    fun V => preservesInjectiveObjects_directImage V
  exact Stacks.CechSite.SheafLevel.prop_rightDerived_directImage_comp_of_isPullback
    _ F hpb hcov Q M h₁ h₂ h₃

/-- `DerivedIn` at the étale object of an open of `Y`. -/
def OpenDerivedIn (V : Y.Opens) : Prop := DerivedIn F Q M (openEtaleObj (𝟙 Y) V)

omit [HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)] in
theorem openEtaleSquare_corners (V₁ V₂ : Y.Opens) :
    (openEtaleSquare (𝟙 Y) (V₁ := V₁) (V₂ := V₂)).X₁ = openEtaleObj (𝟙 Y) (V₁ ⊓ V₂) ∧
    (openEtaleSquare (𝟙 Y) (V₁ := V₁) (V₂ := V₂)).X₂ = openEtaleObj (𝟙 Y) V₁ ∧
    (openEtaleSquare (𝟙 Y) (V₁ := V₁) (V₂ := V₂)).X₃ = openEtaleObj (𝟙 Y) V₂ ∧
    (openEtaleSquare (𝟙 Y) (V₁ := V₁) (V₂ := V₂)).X₄ = openEtaleObj (𝟙 Y) (V₁ ⊔ V₂) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem openDerivedIn_sup {V₁ V₂ : Y.Opens} (h₁ : OpenDerivedIn F Q M (V₁ ⊓ V₂))
    (h₂ : OpenDerivedIn F Q M V₁) (h₃ : OpenDerivedIn F Q M V₂) :
    OpenDerivedIn F Q M (V₁ ⊔ V₂) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := openEtaleSquare_corners V₁ V₂
  haveI : Mono (openEtaleSquare (𝟙 Y) (V₁ := V₁) (V₂ := V₂)).f₂₄ :=
    openEtaleSquare_mono_f₂₄ (𝟙 Y)
  haveI : Mono (openEtaleSquare (𝟙 Y) (V₁ := V₁) (V₂ := V₂)).f₃₄ :=
    openEtaleSquare_mono_f₃₄ (𝟙 Y)
  have h := derivedIn_of_square F Q M (openEtaleSquare (𝟙 Y) (V₁ := V₁) (V₂ := V₂))
    (openEtaleSquare_isPullback (𝟙 Y)) (openEtaleSquare_cover (𝟙 Y))
    (e₁.symm ▸ h₁) (e₂.symm ▸ h₂) (e₃.symm ▸ h₃)
  have h₄ : DerivedIn F Q M (openEtaleObj (𝟙 Y) (V₁ ⊔ V₂)) := e₄ ▸ h
  exact h₄

theorem openDerivedIn_basicOpens (haff : ∀ U : Y.Opens, IsAffineOpen U → OpenDerivedIn F Q M U)
    {U : Y.Opens} (hU : IsAffineOpen U) (k : ℕ) :
    ∀ s : Finset Γ(Y, U), s.card ≤ k → OpenDerivedIn F Q M (s.sup fun f => Y.basicOpen f) := by
  classical
  induction k with
  | zero =>
    intro s hs
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
    rw [Finset.sup_empty]
    exact haff ⊥ (isAffineOpen_bot Y)
  | succ k ih =>
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
    · rw [Finset.sup_empty]
      exact haff ⊥ (isAffineOpen_bot Y)
    · have hc : (s.erase f).card ≤ k := by
        rw [Finset.card_erase_of_mem hf]
        omega
      rw [← Finset.insert_erase hf, Finset.sup_insert]
      refine openDerivedIn_sup F Q M ?_ (haff _ (hU.basicOpen f)) (ih _ hc)
      have he : Y.basicOpen f ⊓ (s.erase f).sup (fun g => Y.basicOpen g) =
          ((s.erase f).image fun g => f * g).sup fun g => Y.basicOpen g := by
        rw [Finset.sup_inf_distrib_left, Finset.sup_image]
        exact Finset.sup_congr rfl fun g _ => (Y.basicOpen_mul f g).symm
      rw [he]
      exact ih _ (Finset.card_image_le.trans hc)

theorem openDerivedIn_of_le_affine
    (haff : ∀ U : Y.Opens, IsAffineOpen U → OpenDerivedIn F Q M U)
    {U W : Y.Opens} (hU : IsAffineOpen U) (hW : IsCompact (W : Set Y)) (hWU : W ≤ U) :
    OpenDerivedIn F Q M W := by
  classical
  obtain ⟨s, hs⟩ := hU.exists_finset_sup_basicOpen_eq hW hWU
  have h := openDerivedIn_basicOpens F Q M haff hU _ (s.image Subtype.val) le_rfl
  rw [Finset.sup_image] at h
  rw [← hs]
  exact h

theorem openDerivedIn_top [CompactSpace Y] [QuasiSeparatedSpace Y]
    (haff : ∀ U : Y.Opens, IsAffineOpen U → OpenDerivedIn F Q M U) :
    OpenDerivedIn F Q M ⊤ := by
  refine compact_open_induction_on (P := fun S => OpenDerivedIn F Q M S) ⊤ isCompact_univ
    (haff ⊥ (isAffineOpen_bot Y)) fun S hS U hPS => ?_
  exact openDerivedIn_sup F Q M
    (openDerivedIn_of_le_affine F Q M haff U.2
      (QuasiSeparatedSpace.inter_isCompact _ _ S.isOpen hS U.1.isOpen U.2.isCompact) inf_le_right)
    hPS (haff _ U.2)

/-- The étale object of the open `⊤` is terminal. -/
def openEtaleTopIsTerminal (Y : Scheme.{u}) : IsTerminal (openEtaleObj (𝟙 Y) (⊤ : Y.Opens)) :=
  (schemeEtaleObjIdentityIsTerminal Y).ofIso
    ((CategoryTheory.inducedFunctor
      (fun A : SchemeChartEtaleObjectData (schemeStack Y).toSchPseudofunctor => A.object)).mapIso
      ((schemeEtaleComparisonFunctor Y).mapIso
        ((Scheme.Etale.forget Y).preimageIso
          (Over.isoMk (Scheme.topIso Y).symm (by
            show (Scheme.topIso Y).inv ≫ ((⊤ : Y.Opens).ι ≫ 𝟙 Y) = 𝟙 Y
            rw [← Scheme.topIso_hom, Category.comp_id, Iso.inv_hom_id]) :
            (Scheme.Etale.forget Y).obj (Scheme.Etale.mk (𝟙 Y)) ≅
              (Scheme.Etale.forget Y).obj (Scheme.Etale.mk ((⊤ : Y.Opens).ι ≫ 𝟙 Y))))))

theorem openDerivedIn_iff_directImageComp (V : Y.Opens) :
    OpenDerivedIn F Q M V ↔ ∀ n : ℕ, Q ((((Stacks.CechSite.SheafLevel.directImage
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))
      (openEtaleObj (𝟙 Y) V)) ⋙ F).rightDerived n).obj M) :=
  Iff.rfl

theorem rightDerived_in_of_affine [CompactSpace Y] [QuasiSeparatedSpace Y]
    (haff : ∀ U : Y.Opens, IsAffineOpen U → OpenDerivedIn F Q M U) (n : ℕ) :
    Q ((F.rightDerived n).obj M) :=
  Q.prop_of_iso
    ((Stacks.CategoryTheory.Functor.rightDerivedIsoOfNatIso
      (Functor.isoWhiskerRight
        (Stacks.CechSite.SheafLevel.directImageIsoOfIsTerminal _ (openEtaleTopIsTerminal Y)).symm F
        ≪≫ Functor.leftUnitor F) n).app M)
    (openDerivedIn_top F Q M haff n)

end Induction

end HodgeAtoms.Stack

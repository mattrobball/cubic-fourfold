module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
public import TauCeti.CategoryTheory.Comma.Presheaf.OverYoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp.space_restriction_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_lfp
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationSliceGlueing.FppfMayerVietoris
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `F` be an fppf sheaf on the schemes over `T₀`. If its restriction to every big fppf site
containing `T₀` and two given schemes is an algebraic space locally of finite presentation over
`T₀`, then `F` is represented by an algebraic space locally of finite presentation over `T₀`. -/
theorem exists_algebraicSpace_of_spaceRestriction (T₀ : Scheme.{u})
    (F : (Over T₀)ᵒᵖ ⥤ Type u) (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over T₀) F)
    (U₁ U₂ : Scheme.{u})
    (hsite : ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT₀ : B.Contains T₀),
      B.Contains U₁ → B.Contains U₂ →
      let P := (TauCeti.overYonedaEquivPresheafOver T₀).inverse.obj F
      let G := (StacksBridge.spaceRestriction B T₀ hT₀ P.left P.hom).toFunctor
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B T₀ hT₀ G ∧
        Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T₀ hT₀
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T₀ hT₀ G)) :
    ∃ (X : SchemePresheaf.{u}) (p : X ⟶ yoneda.obj T₀),
      IsAlgebraicSpace X ∧ HoldsViaSome @LocallyOfFinitePresentation p ∧
        Nonempty ((TauCeti.overYonedaEquivPresheafOver T₀).functor.obj (Over.mk p) ≅ F) := by
  let P_all : Over (yoneda.obj T₀) := (TauCeti.overYonedaEquivPresheafOver T₀).inverse.obj F
  have hP_sheaf : Presheaf.IsSheaf Scheme.fppfTopology P_all.left := by
    rw [← Over.isSheaf_fppfTopology_overYonedaEquivPresheafOver_iff]
    exact (Presheaf.isSheaf_of_iso_iff
      ((TauCeti.overYonedaEquivPresheafOver T₀).counitIso.app _).symm).1 hF
  obtain ⟨B₀, hB₀⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({T₀, U₁, U₂} : Set Scheme.{u})
  have hT₀ : B₀.Contains T₀ := hB₀ T₀ (by simp)
  have hU₁ : B₀.Contains U₁ := hB₀ U₁ (by simp)
  have hU₂ : B₀.Contains U₂ := hB₀ U₂ (by simp)
  obtain ⟨hG₀_alg, hG₀_lfp⟩ := hsite B₀ hT₀ hU₁ hU₂
  obtain ⟨X, hX, p, π, hπ, ⟨e₀⟩⟩ := StacksBridge.exists_spaceRestriction_iso B₀ T₀ hT₀
    (StacksBridge.spaceRestriction B₀ T₀ hT₀ P_all.left P_all.hom).toFunctor hG₀_alg
  have hGX_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B₀ T₀ hT₀
      (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B₀ T₀ hT₀ X hX p π hπ
  have hGX_lfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B₀ T₀ hT₀
      (Stacks.AlgebraicGeometry.Space.toYonedaId B₀ T₀ hT₀ (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor) := by
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B₀ T₀ hT₀ := Over.mk (𝟙 (B₀.obj hT₀))
    have hterm : Limits.IsTerminal (yoneda.obj termObj) :=
      (Over.mkIdTerminal (X := B₀.obj hT₀)).isTerminalObj yoneda _
    exact Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B₀ T₀ hT₀ _ _
      e₀.inv (𝟙 (yoneda.obj termObj)) (hterm.hom_ext _ _) hG₀_lfp
  have hlfpπ : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ p)) :=
    (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff B₀ T₀ hT₀ X p π hπ hGX_alg).1 hGX_lfp
  obtain ⟨Φ, ⟨hΦq, hΦagree⟩, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
    B₀ T₀ hT₀ hX.isSheaf hP_sheaf p P_all.hom π hπ e₀.hom
  have hB₀_bij : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B₀ T₀ hT₀,
      Function.Bijective (fun s : (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor.obj (op W) =>
        (⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W)) s.1, by
          rw [StacksBridge.mem_spaceRestriction_iff]
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦq (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W))) s.1
          exact h1.trans ((StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W) s.1).1 s.2)⟩ :
          (StacksBridge.spaceRestriction B₀ T₀ hT₀ P_all.left P_all.hom).toFunctor.obj (op W))) := by
    intro W
    have heq : (fun s : (StacksBridge.spaceRestriction B₀ T₀ hT₀ X p).toFunctor.obj (op W) =>
        (⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W)) s.1, by
          rw [StacksBridge.mem_spaceRestriction_iff]
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦq (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ T₀ hT₀).obj W))) s.1
          exact h1.trans ((StacksBridge.mem_spaceRestriction_iff B₀ T₀ hT₀ X p (op W) s.1).1 s.2)⟩ :
          (StacksBridge.spaceRestriction B₀ T₀ hT₀ P_all.left P_all.hom).toFunctor.obj (op W))) =
        (e₀.app (op W)).toEquiv := by
      funext s
      apply Subtype.ext
      exact (hΦagree (op W) s).symm
    rw [heq]
    exact (e₀.app (op W)).toEquiv.bijective
  have : IsIso Φ := isIso_of_spaceRestriction_lfp T₀ X P_all.left p P_all.hom
    hX hP_sheaf π hlfpπ B₀ hT₀ hπ Φ hΦq hB₀_bij (fun B hT hcont =>
      hsite B hT (hcont.1 U₁ hU₁) (hcont.1 U₂ hU₂))
  exact ⟨X, p, hX, ⟨π, hlfpπ⟩,
    ⟨(TauCeti.overYonedaEquivPresheafOver T₀).functor.mapIso (Over.isoMk (asIso Φ) hΦq) ≪≫
      (TauCeti.overYonedaEquivPresheafOver T₀).counitIso.app F⟩⟩

end HodgeAtoms.Stack

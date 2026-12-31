module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.Flat
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ProperCriteria
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp.space_restriction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space.of_site_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space.relative_hom_identifications
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space.relative_hom_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space.site_comparison
import Mathlib.CategoryTheory.ShrinkYoneda
import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismAlgebraicSpaceUnconditional
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.CategoryTheory.ShrinkSubfunctor

public section

open CategoryTheory Limits Opposite AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Stacks.AlgebraicGeometry (BigFppfSite BigFppfOver)

namespace HodgeAtoms.Stack

universe u

variable {T : Scheme.{u}} {Z X : SchemePresheaf.{u}}

set_option quotPrecheck false in
set_option hygiene false in
/-- The presheaf `V ↦ Hom_T(V ×_T Z, X)` on the category over `T`. -/
local notation "RelHom(" d ", " x ")" =>
  (Over.post (X := T) yoneda ⋙ Over.pullback d ⋙ Over.map d).op ⋙ yoneda.obj (Over.mk x)

set_option quotPrecheck false in
set_option hygiene false in
/-- The restriction to the big site of a presheaf over `T`. -/
local notation "Res(" B ", " hT ", " d ")" =>
  (StacksBridge.spaceRestriction B T hT _ d).toFunctor

/-- The morphisms `V ×_T Z ⟶ X` over `T` form a small set when `Z` has an étale presentation. -/
private theorem small_relativeHom (d : Z ⟶ yoneda.obj T) (x : X ⟶ yoneda.obj T)
    (hZ : Presheaf.IsSheaf Scheme.fppfTopology Z) (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (π : EtalePresentation Z) : FunctorToTypes.Small.{u} (RelHom(d, x)) := by
  intro V
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing ({T, π.U, V.unop.left} : Set Scheme.{u})
  have hT : B.Contains T := hB T (by simp)
  have hV : B.Contains V.unop.left := hB _ (by simp)
  obtain ⟨e, -⟩ := exists_relHom_equiv_relativeMorphism (B := B) (hT := hT) d x
    ((Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _)
    (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _)
    (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _) hZ hX π (hB _ (by simp))
  exact (small_congr (e (Stacks.AlgebraicGeometry.siteObject B T hT hV V.unop.hom))).2
    inferInstance

/-- On a big site containing `T` and a presentation of `Z`, the presheaf of morphisms
`V ×_T Z ⟶ X` restricts to the relative morphism functor of the restrictions. -/
private theorem nonempty_restriction_iso_relativeHom (d : Z ⟶ yoneda.obj T)
    (x : X ⟶ yoneda.obj T) (hZ : Presheaf.IsSheaf Scheme.fppfTopology Z)
    (hX : Presheaf.IsSheaf Scheme.fppfTopology X) (π : EtalePresentation Z)
    [FunctorToTypes.Small.{u} (RelHom(d, x))]
    (B : BigFppfSite.{u}) (hT : B.Contains T) (hπ : B.Contains π.U)
    (hZB : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT Res(B, hT, d))
    (hXB : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT Res(B, hT, x))
    (hQ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT
      (yoneda.obj (Over.mk (𝟙 (B.obj hT))))) :
    let P := (TauCeti.overYonedaEquivPresheafOver T).inverse.obj
      (FunctorToTypes.shrink.{u} (RelHom(d, x)))
    Nonempty ((StacksBridge.spaceRestriction B T hT P.left P.hom).toFunctor ≅
      Stacks.AlgebraicGeometry.Space.relativeHom B T hT Res(B, hT, d) Res(B, hT, x) _
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _) hZB hXB hQ) := by
  intro P
  obtain ⟨e, he⟩ := exists_relHom_equiv_relativeMorphism (B := B) (hT := hT) d x
    ((Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _)
    (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _)
    (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _) hZ hX π hπ
  obtain ⟨e', he'⟩ := spaceRestriction_overYoneda_equiv T
    (FunctorToTypes.shrink.{u} (RelHom(d, x))) B hT
  let sec := Stacks.AlgebraicGeometry.Space.relativeHomSections B T hT Res(B, hT, d)
    Res(B, hT, x) _ (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _)
    (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _) hZB hXB hQ
  refine ⟨NatIso.ofComponents (fun W => ((e' W.unop).trans ((equivShrink _).symm.trans
    ((e W.unop).trans (sec W.unop).symm))).toIso) ?_⟩
  intro W₁ W₂ g
  ext s
  apply (sec W₂.unop).injective
  have h1 := Stacks.AlgebraicGeometry.Space.relativeHomSections_map B T hT Res(B, hT, d)
    Res(B, hT, x) _ (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _)
    (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT _) hZB hXB hQ g.unop
    ((sec W₁.unop).symm (e W₁.unop ((equivShrink _).symm (e' W₁.unop s))))
  refine Eq.trans ?_ h1.symm
  refine (Equiv.apply_symm_apply (sec W₂.unop) _).trans ?_
  refine Eq.trans ?_ (congrArg (Stacks.AlgebraicGeometry.Space.RelativeMorphism.restrict
    (yoneda.map g.unop)) (Equiv.apply_symm_apply (sec W₁.unop) _).symm)
  refine Eq.trans ?_ (he g.unop ((equivShrink _).symm (e' W₁.unop s)))
  refine congrArg (e W₂.unop) ?_
  refine (congrArg (equivShrink _).symm (he' g.unop s)).trans ?_
  exact Equiv.symm_apply_apply _ _

/-- Let `Z` and `X` be fppf sheaves over a scheme `T`, and let `Z` have an étale presentation.
Suppose that on every big fppf site containing `T` and two given schemes, `Z` is an algebraic space
flat, proper and of finite presentation over `T`, and `X` is an algebraic space separated and of
finite presentation over `T`. Then the functor `V ↦ Hom_T(V ×_T Z, X)` is represented by an
algebraic space locally of finite presentation over `T`. -/
theorem exists_relativeHom_algebraicSpace (d : Z ⟶ yoneda.obj T) (x : X ⟶ yoneda.obj T)
    (hZ : Presheaf.IsSheaf Scheme.fppfTopology Z) (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (π : EtalePresentation Z) (U : Scheme.{u})
    (hZsite : ∀ (B : BigFppfSite.{u}) (hT : B.Contains T), B.Contains π.U → B.Contains U →
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT Res(B, hT, d) ∧
        Stacks.AlgebraicGeometry.Space.IsFinitePresentation B T hT
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT Res(B, hT, d)) ∧
        Stacks.AlgebraicGeometry.Space.IsFlat B T hT
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT Res(B, hT, d)) ∧
        Stacks.AlgebraicGeometry.Space.IsProper B T hT
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT Res(B, hT, d)))
    (hXsite : ∀ (B : BigFppfSite.{u}) (hT : B.Contains T), B.Contains π.U → B.Contains U →
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT Res(B, hT, x) ∧
        Stacks.AlgebraicGeometry.Space.IsFinitePresentation B T hT
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT Res(B, hT, x)) ∧
        Stacks.AlgebraicGeometry.Space.IsSeparated B T hT
          (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT Res(B, hT, x))) :
    ∃ H : Over (yoneda.obj T), IsAlgebraicSpace H.left ∧
      HoldsViaSome @LocallyOfFinitePresentation H.hom ∧
      Nonempty ((Over.post (X := T) yoneda).op ⋙ yoneda.obj H ≅ RelHom(d, x)) := by
  have hsmall := small_relativeHom d x hZ hX π
  have hsheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over T)
      (FunctorToTypes.shrink.{u} (RelHom(d, x))) :=
    (isSheaf_iff_isSheaf_of_type _ _).2 (Stacks.CategoryTheory.FunctorToTypes.isSheaf_shrink _
      (isSheaf_relativeHom Scheme.fppfTopology
        ((isSheaf_iff_isSheaf_of_type _ _).1 (Scheme.fppfTopology.yoneda.obj T).property) d x
        ((isSheaf_iff_isSheaf_of_type _ _).1 hX)))
  obtain ⟨F, p, hF, hp, ⟨i⟩⟩ := exists_algebraicSpace_of_spaceRestriction T
    (FunctorToTypes.shrink.{u} (RelHom(d, x))) hsheaf π.U U (fun B hT hπ hU => by
      obtain ⟨hZB, hz_fp, hz_flat, hz_proper⟩ := hZsite B hT hπ hU
      obtain ⟨hXB, hx_fp, hx_sep⟩ := hXsite B hT hπ hU
      have hQ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT
          (yoneda.obj (Over.mk (𝟙 (B.obj hT)))) :=
        Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B T hT _
      obtain ⟨halg, hlfp⟩ :=
        Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_relativeHom_and_isLocallyOfFinitePresentation
          _ _ hZB hXB hQ hx_fp hx_sep hz_fp hz_flat hz_proper
      obtain ⟨j⟩ := nonempty_restriction_iso_relativeHom d x hZ hX π B hT hπ hZB hXB hQ
      exact ⟨halg.of_iso j.symm,
        Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_arrowIso B T hT _ _ j.inv
          (𝟙 _) (((Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _).hom_ext _ _) hlfp⟩)
  obtain ⟨k⟩ := nonempty_overYoneda_iso_hom (Over.mk p)
  refine ⟨Over.mk p, hF, hp, ⟨k.symm ≪≫ Functor.isoWhiskerRight i uliftFunctor.{u + 1} ≪≫
    NatIso.ofComponents (fun V => (Equiv.ulift.trans (equivShrink _).symm).toIso) ?_⟩⟩
  intro V V' f
  ext s
  exact Equiv.symm_apply_apply _ _

end HodgeAtoms.Stack

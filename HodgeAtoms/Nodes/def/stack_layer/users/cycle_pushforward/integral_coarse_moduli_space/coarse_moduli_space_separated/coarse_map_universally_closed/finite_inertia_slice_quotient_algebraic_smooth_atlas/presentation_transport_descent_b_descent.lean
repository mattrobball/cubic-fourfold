module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_descent_b_descent_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_descent_b_descent_abstract_descent
import StacksFrontier.AlgebraicGeometry.Artin.ContractionSolutionCurveFamilyBase
import StacksFrontier.AlgebraicGeometry.Spaces.CoveringComparison
import StacksFrontier.AlgebraicGeometry.Spaces.SectionSpaceEtaleChange
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbert.LciLocusSurjective
import StacksFrontier.AlgebraicGeometry.Stacks.PointsWithinOpenSubstack
import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyComp

/-!
# Descent on `B` from cover-level data

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b`:
given, for every test point `τ` over a scheme `V` of `B` and every representing space
`C` of `a0 × τ` with flat, locally finitely presented and surjective projection to `V`,
an étale presentation `πC` of `C.space` by a scheme of `B` through which the smooth and
surjective presentations of the cover pullback `R.space ×_{h_U'} C.space` over `C.space`
factor, the restriction of `pOver` to `B` is representable by algebraic spaces, surjective
and smooth on representing algebraic spaces. The proof is descent of representability
along the fppf cover `C.space → V` (Stacks Tag 0AMP) after the cover-level identification
of `pOver ×_𝒳 τ` base-changed to `C`, followed by fppf locality at the target for
smoothness and surjectivity.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Descent to `B` from cover data: if for every `V` in `B`, every point `τ` over `V` and
every representing space `C` of `a0 × τ` with flat, locally finitely presented, surjective
projection to `V` there is a presentation of `C.space` in `B` through which smooth and
surjective presentations of the pullback `R.space ×_{h_U'} C.space` over `C.space` factor,
then the restriction of `pOver` to `B` is representable by algebraic spaces, surjective and
smooth on representing algebraic spaces. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descent
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hU' : B0.Contains U')
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (R : SpaceRep a0 pOver.left)
    (πR : EtalePresentation R.space) (hπR : B0.Contains πR.U)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B)
    (hcover : ∀ (V : Scheme.{u}) (hV : B.Contains V)
      (τ : (schemeStack V).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
      (C : SpaceRep a0 τ),
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) C.toBase →
      HoldsViaSome @Surjective C.toBase →
      ∃ πC : EtalePresentation C.space, B.Contains πC.U ∧
        (∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
          Smooth e ∧ yoneda.map e ≫ πC.a =
            πW.a ≫ pullback.snd R.toSource C.toSource) ∧
        (∃ (πW : EtalePresentation (pullback R.toSource C.toSource)) (e : πW.U ⟶ πC.U),
          Surjective e ∧ yoneda.map e ≫ πC.a =
            πW.a ≫ pullback.snd R.toSource C.toSource)) :
    ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
        B (⊤_ Scheme.{u}) hSB
        (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver).hom),
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB)
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
          hrep ∧
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B (⊤_ Scheme.{u}) hSB)
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
          hrep := by
  classical
  have key : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hSB)
      (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
      (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
        Over.map U.hom),
      ∃ (F : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u)
        (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property F),
        Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
          (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
          (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p) ∧
        Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.algebraicSpaceMap B (⊤_ Scheme.{u}) hSB U
            ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj (⊤_ Scheme.{u}) U.left.property hSB
              U.hom).obj ⟨F, hF⟩)) ∧
        Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.algebraicSpaceMap B (⊤_ Scheme.{u}) hSB U
            ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj (⊤_ Scheme.{u}) U.left.property hSB
              U.hom).obj ⟨F, hF⟩)) := by
    intro U y hy
    obtain ⟨E, F', H, a, f, g, b, sq, hH, hgRep, hgSurj, hgFlat, hgLfp, haRep, haSmooth,
      haSurj, hequiv⟩ :=
      finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCover
        U' Ua B0 hU' 𝒳 a0 ha0 ha0surj pOver R πR hπR B hSB hUa hB0B hcover U y hy
    obtain ⟨hb, hbSmooth, hbSurj⟩ :=
      finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentAbstractDescent
        B U.left.obj U.left.property a f g b sq hH hgRep hgSurj hgFlat hgLfp haRep haSmooth
        haSurj
    refine ⟨pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b, hb _ _, hequiv,
      ?_, ?_⟩
    · -- Smoothness: descend along the cover, then relocalize to the terminal base.
      have hId : Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b) =
          pullback.fst (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b :=
        (Over.mkIdTerminal.isTerminalObj yoneda _).hom_ext _ _
      have hsmV : Stacks.AlgebraicGeometry.Space.IsSmooth B U.left.obj U.left.property
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b)) := by
        rw [hId]
        exact hbSmooth _ _
      exact (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_algebraicSpaceMap_iff_toYonedaId
        _ U _ _).2 hsmV
    · -- Surjectivity: descend along the cover, then relocalize to the terminal base.
      have hId : Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b) =
          pullback.fst (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b :=
        (Over.mkIdTerminal.isTerminalObj yoneda _).hom_ext _ _
      have hsuId : Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b)) := by
        rw [hId]
        exact hbSurj _ _
      have hsuTerm : Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property
          (Limits.terminal.from
            (pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b)) := by
        have hterm : Limits.terminal.from
              (pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b) =
            Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b) ≫
            (((Over.mkIdTerminal (X := B.obj U.left.property)).isTerminalObj yoneda _).uniqueUpToIso
              Limits.terminalIsTerminal).hom := by
          rw [Stacks.AlgebraicGeometry.Space.toYonedaId_eq_terminal_from_comp, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
        rw [hterm]
        exact Stacks.AlgebraicGeometry.Space.isSurjective_comp B U.left.obj U.left.property hsuId
          (Stacks.AlgebraicGeometry.Space.isSurjective_of_isIso B U.left.obj U.left.property _)
      have hsuRel : Stacks.AlgebraicGeometry.Space.IsSurjective B (⊤_ Scheme.{u}) hSB
          (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom
            (pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b)) :=
        Stacks.AlgebraicGeometry.Space.isSurjective_relocalizeToYoneda_of_isSurjective U.hom hsuTerm
      exact (Stacks.AlgebraicGeometry.Space.prop_relocalizeToYoneda_iff B (⊤_ Scheme.{u}) hSB
        (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB) U _ _).1 hsuRel
  have hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
      B (⊤_ Scheme.{u}) hSB
      (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver).hom := by
    intro U _ _ y hy
    exact ⟨(key U y hy).choose, (key U y hy).choose_spec.choose,
      (key U y hy).choose_spec.choose_spec.1⟩
  refine ⟨hrep, ?_, ?_⟩
  · exact @Stacks.AlgebraicGeometry.Stack.hasRelativeProperty_of_exists_representing.{u, u} B (⊤_ Scheme.{u})
      hSB _ _ (Stacks.AlgebraicGeometry.Space.surjective_isLocalAtTarget_fppf.{u, u} B (⊤_ Scheme.{u}) hSB) _ _ _ hrep
      (fun U y hy => ⟨(key U y hy).choose, (key U y hy).choose_spec.choose,
        (key U y hy).choose_spec.choose_spec.1, (key U y hy).choose_spec.choose_spec.2.2⟩)
  · exact @Stacks.AlgebraicGeometry.Stack.hasRelativeProperty_of_exists_representing.{u, u} B (⊤_ Scheme.{u})
      hSB _ _ (Stacks.AlgebraicGeometry.Space.smooth_isLocalAtTarget_fppf.{u, u} B (⊤_ Scheme.{u}) hSB) _ _ _ hrep
      (fun U y hy => ⟨(key U y hy).choose, (key U y hy).choose_spec.choose,
        (key U y hy).choose_spec.choose_spec.1, (key U y hy).choose_spec.choose_spec.2.1⟩)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_closed_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_compact_toYoneda_id
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.UniversallyClosedAffineSpaceTest
import StacksFrontier.AlgebraicGeometry.Size.UniversallyClosedCutoff
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Under the hypotheses of `isProperHom_iff_isProper_spaceRestriction`, and if `q` is
separated, quasi-compact and locally of finite type, `q` is universally closed against all
schemes (`IsUniversallyClosedHom`) exactly when the structure map of the restriction of `F` to
`U`, read over `S`, is universally closed in the sense of StacksFrontier (against the algebraic
spaces of `B`). -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_universally_closed"]
theorem isUniversallyClosedHom_iff_universallyClosed_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
    (hsep : IsSeparatedHom q) (hqc : IsQuasiCompactHom q)
    (hlft : HoldsViaSome @LocallyOfFiniteType q) :
    IsUniversallyClosedHom q ↔ Stacks.AlgebraicGeometry.Space.UniversallyClosed B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨_, hG⟩)).hom := by
  -- universal closedness over `S` is universal closedness over the scheme of `U`
  have hUC : Stacks.AlgebraicGeometry.Space.UniversallyClosed B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨_, hG⟩)).hom ↔
      Stacks.AlgebraicGeometry.Space.UniversallyClosed B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor) := by
    have _ := Stacks.AlgebraicGeometry.isIso_relocalizeToYoneda_yonedaId B U.left.obj S U.left.property hS U.hom
    have _ := Stacks.AlgebraicGeometry.Space.universallyClosed_respectsIso B S hS
    have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B U.left.obj S U.left.property hS U.hom ⟨_, hG⟩
    have hcomp := (MorphismProperty.cancel_left_of_respectsIso (@Stacks.AlgebraicGeometry.Space.UniversallyClosed B S hS)
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B U.left.obj S U.left.property hS U.hom).inv.app
        ⟨_, hG⟩)
      (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
        ⟨_, hG⟩).obj.hom)).symm
    rw [heq, ← Stacks.AlgebraicGeometry.relocalizeToYoneda_eq_map_toYonedaId B U.left.obj S U.left.property hS U.hom,
      MorphismProperty.cancel_right_of_respectsIso (@Stacks.AlgebraicGeometry.Space.UniversallyClosed B S hS)] at hcomp
    exact hcomp.trans (Stacks.AlgebraicGeometry.Space.universallyClosed_relocalize_iff B U.left.obj U.left.property S hS
      U.hom hG (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda _ _ _ _) _)
  rw [hUC]
  constructor
  · -- the scheme test (Stacks 03IT), each base change read on TauCeti points
    intro huc
    exact Stacks.AlgebraicGeometry.Space.universallyClosed_of_isClosedMorphism_yoneda B U.left.obj U.left.property _
      fun Z g => (isClosedMorphism_baseChange_spaceRestriction_iff B U.left.obj U.left.property
        F hF q π hπ Z g).2 (huc Z.left.obj Z.hom.hom)
  · intro huc T s
    -- a big fppf site containing the test scheme `T`
    let S₀ : Set Scheme.{u} :=
      Set.range (fun i : Fin 3 => match i with | 0 => U.left.obj | 1 => T | 2 => π.U)
    obtain ⟨B', hB'⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing S₀
    have hU' : B'.Contains U.left.obj := hB' _ ⟨0, rfl⟩
    have hT' : B'.Contains T := hB' _ ⟨1, rfl⟩
    have hπ' : B'.Contains π.U := hB' _ ⟨2, rfl⟩
    have hG' := isAlgebraicSpace_spaceRestriction B' U.left.obj hU' F hF q π hπ'
    have hqc' : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B' U.left.obj hU'
        (Stacks.AlgebraicGeometry.Space.toYonedaId B' U.left.obj hU' (spaceRestriction B' U.left.obj hU' F q).toFunctor) :=
      (isQuasiCompact_toYonedaId_iff_isQuasiCompactHom B' U.left.obj hU'
        (Over.mk (𝟙 (B'.obj hU'))) F hF q π hπ' hG').2 hqc
    -- Stacks 0CM9 at `B'`, tested on affine spaces over the base, which also lie in `B`
    have huc' : Stacks.AlgebraicGeometry.Space.UniversallyClosed B' U.left.obj hU'
        (Stacks.AlgebraicGeometry.Space.toYonedaId B' U.left.obj hU' (spaceRestriction B' U.left.obj hU' F q).toFunctor) := by
      have h3 : ∃ (V : Stacks.AlgebraicGeometry.BigFppfOver B' U.left.obj hU')
          (g : yoneda.obj V ⟶ yoneda.obj (Over.mk (𝟙 (B'.obj hU')))),
          Stacks.AlgebraicGeometry.Space.IsSurjective B' U.left.obj hU' g ∧ Stacks.AlgebraicGeometry.Space.IsEtale B' U.left.obj hU' g ∧
            ∀ n : ℕ, ∃ (W : Stacks.AlgebraicGeometry.BigFppfOver B' U.left.obj hU') (a : W ⟶ V),
              Stacks.AlgebraicGeometry.Space.IsAffineSpaceOver B' U.left.obj hU' V W n a ∧
                Stacks.AlgebraicGeometry.Space.IsClosedMorphism B' U.left.obj hU' (pullback.fst (yoneda.map a ≫ g)
                  (Stacks.AlgebraicGeometry.Space.toYonedaId B' U.left.obj hU'
                    (spaceRestriction B' U.left.obj hU' F q).toFunctor)) := by
        refine ⟨Over.mk (𝟙 (B'.obj hU')), 𝟙 (yoneda.obj (Over.mk (𝟙 (B'.obj hU')))), ?_, ?_,
          fun n => ?_⟩
        · show Function.Surjective _
          rw [Stacks.AlgebraicGeometry.Space.pointsMap_id]
          exact Function.surjective_id
        · intro V φ hφ
          simpa using hφ
        · obtain ⟨W', a, ha⟩ := Stacks.AlgebraicGeometry.Space.exists_isAffineSpaceOver B' U.left.obj hU'
            (Over.mk (𝟙 (B'.obj hU'))) n
          refine ⟨W', a, ha, ?_⟩
          refine (isClosedMorphism_baseChange_spaceRestriction_iff B' U.left.obj hU' F hF q π hπ'
            W' (yoneda.map a ≫ 𝟙 _)).2 ?_
          obtain ⟨e, -⟩ := ha
          have hWB : B.Contains W'.left.obj :=
            (Stacks.AlgebraicGeometry.Scheme.size_le_of_mono_quasiCompact e.hom).trans_lt
              (B.contains_affineSpace U.left.property n)
          let ZB : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property :=
            Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hWB W'.hom.hom
          let gB : ZB ⟶ Over.mk (𝟙 (B.obj U.left.property)) :=
            Over.homMk (ObjectProperty.homMk W'.hom.hom) (Category.comp_id _)
          exact (isClosedMorphism_baseChange_spaceRestriction_iff B U.left.obj U.left.property F hF
            q π hπ ZB (yoneda.map gB)).1 (huc _ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda _ _ _ _) (yoneda.map gB))
      exact ((Stacks.AlgebraicGeometry.Space.universallyClosed_tfae_of_isQuasiCompact B' U.left.obj hU' hG'
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda _ _ _ _) _ hqc').out 1 3).mpr h3
    let TB : Stacks.AlgebraicGeometry.BigFppfOver B' U.left.obj hU' := Stacks.AlgebraicGeometry.siteObject B' U.left.obj hU' hT' s
    let gT : TB ⟶ Over.mk (𝟙 (B'.obj hU')) := Over.homMk (ObjectProperty.homMk s) (Category.comp_id _)
    exact (isClosedMorphism_baseChange_spaceRestriction_iff B' U.left.obj hU' F hF q π hπ'
      TB (yoneda.map gT)).1 (huc' _ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda _ _ _ _) (yoneda.map gT))

end HodgeAtoms.Stack.StacksBridge

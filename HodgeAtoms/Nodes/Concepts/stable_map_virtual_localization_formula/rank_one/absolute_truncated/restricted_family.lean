module

public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.common_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_family_of_maps
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian

/-!
# The restriction of a mixed family to an open equivariant substack
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let `Z ⟶ X` be an equivariant map which is an open immersion. A mixed family of obstruction
theories on `X` restricts to a mixed family on `Z`, defined on every pair that is stable for both;
its theories are the restrictions of those on `X`, and its virtual classes are the restrictions of
the virtual classes on `X`. -/
theorem exists_restrictedMixedFamily {k : Type} [Field k] {r : ℕ}
    (Z X : AffineEquivariantDMStack k r) (α : Z.action.action ⟶ X.action.action) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let i := coherentActionUnderlyingMap T Z.stack Z.action X.stack X.action α
    let qX := stackActionQuotientForget T X.stack X.action
    let qZ := stackActionQuotientForget T Z.stack Z.action
    let DX := absoluteEdidinGrahamMixedSpaces qX
    let DZ := absoluteEdidinGrahamMixedSpaces qZ
    representableOpenImmersion X.toStackOver.X.toSchPseudofunctor
      Z.toStackOver.X.toSchPseudofunctor i.left →
    ∀ {v w : ℤ} {r₁ r₀ : ℕ}
      (F : EdidinGrahamCompatibleObstructionTheories DX (X.comparisons v) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses F)
      (hw : ∀ b : EdidinGrahamStablePair (K := k) r w Z.toStackOver.chowDimension,
        X.toStackOver.chowDimension - v < (b.codim : ℤ)),
    ∃ (F' : EdidinGrahamCompatibleObstructionTheories DZ (Z.comparisons w) 0 r₁ r₀)
      (H' : EdidinGrahamVirtualConeHypotheses F'),
      ∀ b : EdidinGrahamStablePair (K := k) r w Z.toStackOver.chowDimension,
        let a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension :=
          ⟨b.codim, hw b, b.pair, b.classifying, b.classifies⟩
        let m : StackOver.Hom (b.mixed qZ) (a.mixed qX) := b.mixedMap Z X α
        (∃ (l : StackInGroupoids.Hom (b.mixed DZ.baseAction).X (a.mixed DX.baseAction).X)
          (_ : l.IsFiberwiseEquiv)
          (_ : Nonempty (Cell((b.mixed DZ.baseAction).X, schemeStack b.pair.quotient.left;
            l.vcomp (StackOver.twoFibreProductSnd DX.baseAction b.classifying).left,
            (StackOver.twoFibreProductSnd DZ.baseAction b.classifying).left)))
          (e : (m.left ≫ (F.diagram.stage a).left : (b.mixed qZ).X.toSchPseudofunctor ⟶
              (a.mixed DX.baseAction).X.toSchPseudofunctor) ≅ (F'.diagram.stage b).left ≫ l),
          Nonempty ((F.stage a).Pullback (F'.stage b) m.left l e)) ∧
        ∀ hm : representableOpenImmersion (a.mixed qX).X.toSchPseudofunctor
            (b.mixed qZ).X.toSchPseudofunctor m.left,
          openChowRestriction ((Z.comparisons w).mixedDM b) ((X.comparisons v).mixedDM a) m hm _
              (behrendFantechiVirtualClass ((X.comparisons v).mixedDM a) (F.stageBase a)
                (F.diagram.stage a) (F.stage a) (H.stage a)) =
            behrendFantechiVirtualClass ((Z.comparisons w).mixedDM b) (F'.stageBase b)
              (F'.diagram.stage b) (F'.stage b) (H'.stage b) := by
  intro T i qX qZ DX DZ hopen v w r₁ r₀ F H hw
  obtain ⟨e⟩ := stackActionQuotientMap_forget_iso T Z.stack X.stack Z.action X.action α
  obtain ⟨map', over', hD, ⟨θ⟩⟩ :=
    absoluteEdidinGrahamMixedSpaces_restrict qX qZ (equivariantQuotientMap Z X α) e
  have sq := fun b : EdidinGrahamStablePair (K := k) r w Z.toStackOver.chowDimension =>
    (b.mixedMap_isTwoCartesian Z X α).twoCell
  choose h θ₁ θ₂ cart₁ cart₂ using
    fun b c : EdidinGrahamStablePair (K := k) r w Z.toStackOver.chowDimension =>
      exists_commonStage_restriction Z X α b c
  exact exists_restrictedFamily_of_maps DX map' over' DZ hD (Z.comparisons w) F H hw
    (fun b => b.mixedMap Z X α)
    (fun b => representableOpenImmersion_of_twoCartesian
      (isTwoCartesian_swap (b.mixedMap_isTwoCartesian Z X α))
      (representableOpenImmersion_equivariantQuotientMap α hopen))
    (fun b => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ θ.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (sq b).some _ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _)
    (fun b => (b.mixedMap_snd Z X α).some.symm) h θ₁ θ₂ cart₁ cart₂

end HodgeAtoms

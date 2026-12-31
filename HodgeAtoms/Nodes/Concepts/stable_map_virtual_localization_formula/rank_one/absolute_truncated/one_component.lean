module

public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.is_truncated_equivariant_virtual_class
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class.lower_family
import HodgeAtoms.Nodes.Concepts.is_truncated_equivariant_virtual_class.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_descent
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map.api

/-!
# The virtual class of the restriction to an open equivariant substack
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "hPt(" k ")" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let `Z ⟶ X` be an equivariant open immersion and let a mixed family on `X` descend a truncated
obstruction arrow. Then the restricted arrow has a virtual class on `Z`, and at every pair which is
stable for both stacks its value is the restriction of the value of the virtual class on `X`. -/
theorem exists_restrictedTruncatedVirtualClass {k : Type} [Field k] {r : ℕ}
    (Z X : AffineEquivariantDMStack k r) (α : Z.action.action ⟶ X.action.action) :
    let i₀ := coherentActionUnderlyingMap Tor(k, r) Z.stack Z.action X.stack X.action α
    let i : StackInGroupoids.Hom Z.toStackOver.X X.toStackOver.X := i₀.left
    let qX := stackActionQuotientForget Tor(k, r) X.stack X.action
    let qZ := stackActionQuotientForget Tor(k, r) Z.stack Z.action
    let DX := absoluteEdidinGrahamMixedSpaces qX
    let DZ := absoluteEdidinGrahamMixedSpaces qZ
    let hGX := groupSchemeActionProduct_isDeligneMumford Tor(k, r) X.toStackOver X.isDM.1
    let hGZ := groupSchemeActionProduct_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1
    representableOpenImmersion X.toStackOver.X.toSchPseudofunctor
      Z.toStackOver.X.toSchPseudofunctor i →
    ∀ (act : DmStackGroupAction (G := Tor(k, r).X) X.toStackOver.X X.toStackOver.toBase)
      (az : DmStackGroupAction (G := Tor(k, r).X) Z.toStackOver.X Z.toStackOver.toBase)
      (_ : DmActionRealizesCoherentAction (X := Z.stack) az Z.action)
      (μi : EquivariantDmStackMorphism Z.toStackOver.X X.toStackOver.X Z.toStackOver.toBase
        X.toStackOver.toBase i az act)
      (CX : RelativeDmCotangentPresentation X.toStackOver.toBase)
      (CZ : RelativeDmCotangentPresentation Z.toStackOver.toBase)
      (cell : (i ≫ X.toStackOver.toBase : Z.toStackOver.X.toSchPseudofunctor ⟶
          (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅ Z.toStackOver.toBase ≫ 𝟙 _)
      {K : DerivedCategory (DifferentialStackModules X.toStackOver.X)}
      (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CX.cotangentObject X.isDM.1 hPt(k)))
      (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) Tor(k, r).X X.isDM.1 act K hGX
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford Tor(k, r) X.toStackOver X.isDM.1)
        (smallEtaleHasDerivedCategory _))
      (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) Tor(k, r).X Z.isDM.1 az
        ((dmStackDerivedPullback i X.isDM.1 Z.isDM.1).obj K) hGZ (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford Tor(k, r) Z.toStackOver Z.isDM.1)
        (smallEtaleHasDerivedCategory _))
      (_ : d.descentIso = fixedObstructionDescentIso i μi.onProduct
        (groupSchemeActionProjectionPseudofunctor Tor(k, r).X X.toStackOver) act.smul
        (groupSchemeActionProjectionPseudofunctor Tor(k, r).X Z.toStackOver) az.smul
        (eqToIso μi.onProduct_snd.symm) (eqToIso μi.smul_hom) X.isDM.1 Z.isDM.1 hGX hGZ K
        desc.descentIso)
      {v : ℤ} {r₁ r₀ : ℕ} (hv : v = 0 + (r₀ : ℤ) - r₁)
      (F : EdidinGrahamCompatibleObstructionTheories DX (X.comparisons v) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses F)
      (_ : IsTruncatedMixedObstructionDescent X act CX φ desc F)
      (x : EquivariantChowGroup X v)
      (_ : HEq x (tequivariantVirtualFundamentalClass hv F H)),
      ∃ z : EquivariantChowGroup Z v,
        IsTruncatedEquivariantVirtualClass Z az CZ
          (dmTruncatedPullback i X.isDM.1 Z.isDM.1 φ ≫
            (DerivedCategory.TStructure.t.truncGE (-1)).map
              (RelativeDmCotangentDescent X.isDM.1 Z.isDM.1 hPt(k) hPt(k) X.toStackOver.toBase
                Z.toStackOver.toBase i (𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) cell CX CZ).val)
          d v z ∧
        ∀ (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension)
          (ha : Z.toStackOver.chowDimension - v < (a.codim : ℤ))
          (n : StackOver.Hom (a.mixed qZ) (a.mixed qX)) (_ : n = a.mixedMap Z X α)
          (hn : representableOpenImmersion (a.mixed qX).X.toSchPseudofunctor
            (a.mixed qZ).X.toSchPseudofunctor n.left),
          openChowRestriction ((Z.comparisons v).mixedDM
              ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩)
              ((X.comparisons v).mixedDM a) n hn _ (x.val a) =
            z.val ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ := by
  intro i₀ i qX qZ DX DZ hGX hGZ hopen act az haz μi CX CZ cell K φ desc d hd v r₁ r₀ hv F H trunc x hx
  have hi : min v (v + Z.toStackOver.chowDimension - X.toStackOver.chowDimension) ≤ v :=
    min_le_left _ _
  have hw : ∀ b : EdidinGrahamStablePair (K := k) r
      (min v (v + Z.toStackOver.chowDimension - X.toStackOver.chowDimension))
      Z.toStackOver.chowDimension, X.toStackOver.chowDimension - v < (b.codim : ℤ) := by
    intro b
    have h₁ := b.stableRange
    have h₂ := min_le_right v (v + Z.toStackOver.chowDimension - X.toStackOver.chowDimension)
    omega
  obtain ⟨F', H', rel⟩ := exists_restrictedMixedFamily Z X α hopen F H hw
  have trunc' := restrictedFamily_isTruncatedMixedObstructionDescent Z X α hopen act az haz μi CX CZ
    cell φ desc d hd F F' hw trunc (fun b => (rel b).1)
  obtain ⟨z, hz, -⟩ := existsUnique_class_of_lowerFamily Z hi hv F' H'
  refine ⟨z, (isTruncatedEquivariantVirtualClass_iff Z az CZ _ d v z).mpr
    ⟨r₁, r₀, hv, _, hi, F', H', trunc', hz⟩, ?_⟩
  intro a ha n hmap hn
  have hb : Z.toStackOver.chowDimension -
      min v (v + Z.toStackOver.chowDimension - X.toStackOver.chowDimension) < (a.codim : ℤ) := by
    have h₁ := a.stableRange
    rcases min_choice v (v + Z.toStackOver.chowDimension - X.toStackOver.chowDimension) with h | h <;>
      omega
  let b : EdidinGrahamStablePair (K := k) r
      (min v (v + Z.toStackOver.chowDimension - X.toStackOver.chowDimension))
      Z.toStackOver.chowDimension := ⟨a.codim, hb, a.pair, a.classifying, a.classifies⟩
  have hmap' : n = b.mixedMap Z X α :=
    hmap.trans ((a.mixedMap_eq Z X α).trans (b.mixedMap_eq Z X α).symm)
  clear hmap
  subst hmap'
  have h₁ := hz b
  have h₂ := (rel b).2 hn
  have h₃ := equivariantChowGroup_val_of_virtualClass X hv F H x hx a
  refine (congrArg _ h₃).trans ((openChowRestriction_reindex _ _ _ hn _ _).trans ?_)
  exact (congrArg _ h₂).trans h₁.symm

end HodgeAtoms

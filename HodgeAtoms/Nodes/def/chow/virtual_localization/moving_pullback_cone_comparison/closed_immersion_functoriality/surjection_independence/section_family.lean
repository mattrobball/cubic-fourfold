module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.closed_locus
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.closed_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.section_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_combination.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points

/-!
# Two maps to a bundle whose sections span the same functions have the same pushforward
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- **Closed embeddings by equivalent sections have the same pushforward.** Let `ζ : C ⟶ W` be a map and
`e₀`, `e₁` proper maps over `W` from `C` to the total space of a bundle `N`, given by sections `σ₀`, `σ₁` of the
pullback of `N`. Suppose that near each point of `W` there is an étale chart trivializing `N` over which
both maps are closed immersions and the coordinates of each section are a matrix of functions on the chart
times the coordinates of the other. Then `e₀` and `e₁` have the same pushforward on rational Chow groups. -/
theorem chowProperPushforward_eq_of_sections {W C : StackOver S}
    (hW : IsSeparatedDMFiniteType W) (hC : IsSeparatedDMFiniteType C) {r : ℕ}
    {N : StackFiniteLocallyFreeModule W.X} (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r N)
    (hV : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 V))
    (ζ : StackOver.Hom C W)
    (σ₀ σ₁ : ((map ζ.left).op ⋙ N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections)
    (e₀ e₁ : StackOver.Hom C (bundleTotalSpace hW.1 V))
    (p₀ : IsProperMorphismDMStacks hC hV e₀) (p₁ : IsProperMorphismDMStacks hC hV e₁)
    (χ₀ : @Iso (C.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e₀.left.vcomp V.proj) ζ.left)
    (χ₁ : @Iso (C.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e₁.left.vcomp V.proj) ζ.left)
    (h₀ : ∀ y : C.X.toSchPseudofunctor.CoGrothendieck, V.universal.1 (op ((map e₀.left).obj y)) =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso χ₀).hom.app y).op (σ₀.1 (op y)))
    (h₁ : ∀ y : C.X.toSchPseudofunctor.CoGrothendieck, V.universal.1 (op ((map e₁.left).obj y)) =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso χ₁).hom.app y).op (σ₁.1 (op y)))
    -- the charts
    (charts : ∀ x : StackPoints W.X, ∃ (U : Scheme.{0}) (j : StackInGroupoids.Hom (schemeStack U) W.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) j) (u₀ : U), StackPoints.ofScheme j u₀ = x ∧
      ∃ (y : C.X.toSchPseudofunctor.CoGrothendieck)
        (m : (map ζ.left).obj y ⟶ schemePointObject j)
        (_ : Nonempty (IsTerminal (CostructuredArrow.mk m))) (I : Type) (_ : Fintype I)
        (e : N.pullback (schemePointObject j) ≅ FiniteLocallyFreeSheaf.free (schemePointObject j).base I)
        (φ₀ φ₁ : Over.mk m.base ⟶ (MorphismProperty.Over.forget _ _ (schemePointObject j).base).obj
          ((totalSpaceScheme (schemePointObject j).base).obj (N.pullback (schemePointObject j))))
        (A₀ A₁ : Matrix I I Γ((schemePointObject j).base, ⊤)),
        AlgebraicGeometry.IsClosedImmersion φ₀.left ∧ AlgebraicGeometry.IsClosedImmersion φ₁.left ∧
        σ₀.1 (op y) = bundleChartSection N m φ₀ ∧ σ₁.1 (op y) = bundleChartSection N m φ₁ ∧
        totalSpaceFreeHomEquiv I (Over.mk m.base) (φ₁ ≫ (MorphismProperty.Over.forget _ _ _).map
            ((totalSpaceScheme _).map e.hom)) =
          (A₀.map (Scheme.Hom.appTop m.base)).mulVec (totalSpaceFreeHomEquiv I (Over.mk m.base)
            (φ₀ ≫ (MorphismProperty.Over.forget _ _ _).map ((totalSpaceScheme _).map e.hom))) ∧
        totalSpaceFreeHomEquiv I (Over.mk m.base) (φ₀ ≫ (MorphismProperty.Over.forget _ _ _).map
            ((totalSpaceScheme _).map e.hom)) =
          (A₁.map (Scheme.Hom.appTop m.base)).mulVec (totalSpaceFreeHomEquiv I (Over.mk m.base)
            (φ₁ ≫ (MorphismProperty.Over.forget _ _ _).map ((totalSpaceScheme _).map e.hom))))
    (d : ℤ) (β : rationalChowGroup C.X d) :
    chowProperPushforward K d hC hV e₀ p₀ β = chowProperPushforward K d hC hV e₁ p₁ β := by
  let F := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  obtain ⟨τ, τ_map, τ_arrow, τ_obj, τ_over, τ_zero, τ_one⟩ := exists_lineCoordinate_points (K := K)
  obtain ⟨H, line, χ, hH⟩ := exists_line_map (K := K) hW.1 V ζ σ₀ σ₁ (fun z => τ z) (fun f => τ_map f)
  have Hτ := τ_over H line
  have hP := arrowHomotopyProdA1_isSeparatedDMFiniteType (K := K) (bundleTotalSpace hW.1 V) hV
  obtain ⟨T, h, cartesian, closed, lift⟩ := exists_isClosedImmersion_over_openComplement hP H
  -- the parameter seen from the other end
  let τ' : ∀ {Y : StackOver S}
      (z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) :=
    fun z => 1 - τ z
  have τ'_map : ∀ {Y : StackOver S}
      {z' z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck} (f : z' ⟶ z),
      τ' z' = (Scheme.Hom.appTop f.base) (τ' z) := fun f => by
    simp only [τ', map_sub, map_one, τ_map f]
  have τ'_arrow : ∀ {Y : StackOver S}
      {z' z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck}
      (β : (map (arrowHomotopyProdFst (K := K) Y).left).obj z' ⟶
        (map (arrowHomotopyProdFst (K := K) Y).left).obj z),
      τ' z' = (Scheme.Hom.appTop (show z'.base ⟶ z.base from β.base)) (τ' z) →
      ∃! f : z' ⟶ z, (map (arrowHomotopyProdFst (K := K) Y).left).map f = β := fun β hβ => by
    refine τ_arrow β ?_
    simp only [τ', map_sub, map_one] at hβ
    exact sub_right_injective hβ
  have τ'_obj : ∀ {Y : StackOver S} (y : Y.X.toSchPseudofunctor.CoGrothendieck)
      (t : Γ(y.base, ⊤)), ∃ (x : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.obj
          ⟨op y.base⟩)
        (i : (map (arrowHomotopyProdFst (K := K) Y).left).obj ⟨y.base, x⟩ ⟶ y),
      i.base = 𝟙 y.base ∧ τ' (⟨y.base, x⟩ :
        (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck) = t := fun y t => by
    obtain ⟨x, i, hi, hx⟩ := τ_obj y (1 - t)
    exact ⟨x, i, hi, by simp only [τ', hx, sub_sub_cancel]⟩
  have hH' : ∀ z : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck,
      V.universal.1 (op ((map (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW.1 V)).left).obj
          ((map H.left).obj z))) =
        F.map ((coGrothendieckMapIso χ).hom.app z).op
          (lineCombination N ((map ζ.left).obj
              ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ' z)
            (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
            (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))) := fun z =>
    (hH z).trans (congrArg (F.map ((coGrothendieckMapIso χ).hom.app z).op)
      (lineCombination_one_sub N ((map ζ.left).obj
          ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
        (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
        (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))).symm)
  -- the fibres over the two points
  have fib : ∀ (p : StackOver.Hom (arrowHomotopyPtStack (K := K)) (arrowHomotopyA1Stack (K := K))),
      IsDeligneMumford (StackOver.twoFibreProduct
        (arrowHomotopyProdSnd (K := K) (bundleTotalSpace hW.1 V)) p).X := by
    intro p
    exact (twoFibreProduct_dmFiniteType (arrowHomotopyPtStack_isSeparatedDMFiniteType (K := K))
      (arrowHomotopyA1Stack_isSeparatedDMFiniteType (K := K)) hP p _).1
  have cell : ∀ (p : StackOver.Hom (arrowHomotopyPtStack (K := K)) (arrowHomotopyA1Stack (K := K))),
      Nonempty (((StackOver.twoFibreProductFst
          (arrowHomotopyProdSnd (K := K) (bundleTotalSpace hW.1 V)) p).left ≫
          (arrowHomotopyProdSnd (K := K) (bundleTotalSpace hW.1 V)).left :
            (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) (bundleTotalSpace hW.1 V))
              p).X.toSchPseudofunctor ⟶ _) ≅
        (StackOver.twoFibreProductSnd (arrowHomotopyProdSnd (K := K) (bundleTotalSpace hW.1 V)) p).left ≫
          p.left) := by
    intro p
    exact ⟨TauCeti.Stack.twoFiberProduct.iso _ _⟩
  -- the two ends of the family as maps
  have ends : ∀ (e : StackOver.Hom C (bundleTotalSpace hW.1 V))
      (σ : ((map ζ.left).op ⋙ N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections)
      (χe : @Iso (C.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (e.left.vcomp V.proj) ζ.left)
      (_ : ∀ y : C.X.toSchPseudofunctor.CoGrothendieck, V.universal.1 (op ((map e.left).obj y)) =
        F.map ((coGrothendieckMapIso χe).hom.app y).op (σ.1 (op y)))
      {Q : StackOver S} (g : StackOver.Hom Q (arrowHomotopyProdA1 (K := K) C))
      (_ : ∀ q : Q.X.toSchPseudofunctor.CoGrothendieck,
        lineCombination N ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj
            ((map g.left).obj q))) (τ ((map g.left).obj q))
          (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj ((map g.left).obj q))))
          (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj ((map g.left).obj q)))) =
        σ.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj ((map g.left).obj q)))),
      Nonempty ((g.left ≫ H.left ≫ (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW.1 V)).left :
          Q.X.toSchPseudofunctor ⟶ _) ≅
        g.left ≫ (arrowHomotopyProdFst (K := K) C).left ≫ e.left) := by
    intro e σ χe he Q g hq
    obtain ⟨χb, hχb⟩ := exists_whisker_section_cell (arrowHomotopyProdFst (K := K) C).left e.left V.proj
      ζ.left χe
    have hb : ∀ z : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck,
        V.universal.1 (op ((map ((arrowHomotopyProdFst (K := K) C).left.vcomp e.left)).obj z)) =
          F.map ((coGrothendieckMapIso χb).hom.app z).op
            (σ.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z))) := fun z =>
      (he ((map (arrowHomotopyProdFst (K := K) C).left).obj z)).trans
        (congrArg (fun k => F.map (Quiver.Hom.op k)
          (σ.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))) (hχb z).symm)
    exact nonempty_iso_of_eq_sections hW.1 V g.left
      (H.left.vcomp (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW.1 V)).left)
      ((arrowHomotopyProdFst (K := K) C).left.vcomp e.left) _ χ χb _
      (fun z => σ.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z))) hH
      hb hq
  refine chowProperPushforward_eq_of_line_family hC hV e₀ e₁ p₀ p₁ H line T (T.inverseImage H.left) h
    cartesian closed ?_ ?_ ?_ ?_ d β
  · refine lift _ fun x => ?_
    refine exists_closed_schemeChart_of_line hW.1 V hP.1 ζ σ₀ σ₁ τ τ_map τ_arrow τ_obj H Hτ χ hH
      ?_ (fib _) _ (τ_zero _ _ (cell _)) x
    intro x
    obtain ⟨U, j, hj, u₀, hu₀, y, m, hm, I, hI, e, φ₀, φ₁, A₀, A₁, c₀, c₁, s₀, s₁, a₀, a₁⟩ := charts x
    exact ⟨U, j, hj, u₀, hu₀, y, m, hm, I, hI, e, φ₀, φ₁, A₀, c₀, s₀, s₁, a₀⟩
  · refine lift _ fun x => ?_
    refine exists_closed_schemeChart_of_line hW.1 V hP.1 ζ σ₁ σ₀ τ' τ'_map τ'_arrow τ'_obj H
      (fun z => congrArg (1 - ·) (Hτ z)) χ hH'
      ?_ (fib _) _ (fun q => sub_eq_zero.2 (τ_one _ _ (cell _) q).symm) x
    intro x
    obtain ⟨U, j, hj, u₀, hu₀, y, m, hm, I, hI, e, φ₀, φ₁, A₀, A₁, c₀, c₁, s₀, s₁, a₀, a₁⟩ := charts x
    exact ⟨U, j, hj, u₀, hu₀, y, m, hm, I, hI, e, φ₁, φ₀, A₁, c₁, s₁, s₀, a₁⟩
  · intro Q g z hz
    refine ends e₀ σ₀ χ₀ h₀ g fun q => ?_
    rw [τ_zero g z hz q]
    exact lineCombination_zero N _ _ _
  · intro Q g z hz
    refine ends e₁ σ₁ χ₁ h₁ g fun q => ?_
    rw [τ_one g z hz q, ← sub_zero (1 : Γ(((map g.left).obj q).base, ⊤))]
    exact (lineCombination_one_sub N _ 0 _ _).trans (lineCombination_zero N _ _ _)

end HodgeAtoms.Stack

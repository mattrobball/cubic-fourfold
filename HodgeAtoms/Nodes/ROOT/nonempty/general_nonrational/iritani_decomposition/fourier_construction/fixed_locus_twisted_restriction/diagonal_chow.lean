module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_match.product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_intersection
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinTransversal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_gysin_congr

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "ψ(" Z ", " n ")" => AddMonoidHom.comp
  (AddEquiv.toAddMonoidHom (tauCeti_chowEquiv (X := Comma.left Z) (Comma.hom Z) n))
  (chowGroupSchemeStackHom ℂ (Comma.left Z) n)

open Stacks.WeilCohomology
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
set_option backward.isDefEq.respectTransparency false

/-- For a smooth matching space, the refined diagonal of two integral
stack generators is represented by a scheme cycle whose codimension class
is the product of the two pullbacks. -/
theorem bigJFixed_diagonal_chow (Y L R : Over S₀) (a : L ⟶ Y) (b : R ⟶ Y)
    [IsProper a.left] [IsProper b.left]
    [LocallyOfFiniteType (Y.left ↘ S₀)] [LocallyOfFiniteType Y.hom] [Smooth Y.hom]
    (N D E F : ℕ) (hN : Stacks.AlgebraicGeometry.RelativeDimension Y.hom N) (hF : F + N = D + E)
    [AlgebraicGeometry.IsIntegral L.left] [IsLocallyNoetherian L.left] [IsProjective L.hom]
    [LocallyOfFiniteType (L.left ↘ S₀)] [SmoothOfRelativeDimension D L.hom]
    [AlgebraicGeometry.IsIntegral R.left] [IsLocallyNoetherian R.left] [IsProjective R.hom]
    [LocallyOfFiniteType (R.left ↘ S₀)] [SmoothOfRelativeDimension E R.hom] :
    let W : Over S₀ := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.hom))
    let T : Over S₀ := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
    ∀ [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
      [LocallyOfFiniteType W.hom] [LocallyOfFiniteType (W.left ↘ S₀)]
      [SmoothOfRelativeDimension F W.hom]
      (inc : W.left ⟶ T.left)
      (_ : inc ≫ pullback.fst L.hom R.hom = pullback.fst a.left b.left)
      (_ : inc ≫ pullback.snd L.hom R.hom = pullback.snd a.left b.left)
      (hL : IsSeparatedDMFiniteType (schemeOverStack L))
      (hR : IsSeparatedDMFiniteType (schemeOverStack R))
      (hT : IsSeparatedDMFiniteType (schemeOverStack T))
      (hW : IsSeparatedDMFiniteType (schemeOverStack W))
      (x : StackOver.Hom (schemeOverStack T) (schemeOverStack L))
      (_ : x.left = schemeStackMap (pullback.fst L.hom R.hom))
      (y : StackOver.Hom (schemeOverStack T) (schemeOverStack R))
      (_ : y.left = schemeStackMap (pullback.snd L.hom R.hom))
      (prod : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase)
      (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T))
      (_ : ι.left = schemeStackMap inc)
      (reg : IsStackRegularClosedImmersionOfCodimension N ι.left),
    let t : StackOver.Hom (schemeOverStack T) (schemeOverStack T) := 𝟙 (schemeOverStack T).toOver
    let V := StackOver.twoFibreProduct t ι
    let hV := twoFibreProduct_dmFiniteType hW hT hT ι t
    let p : StackOver.Hom V (schemeOverStack W) := StackOver.twoFibreProductSnd t ι
    ∀ (hp : IsProperMorphismDMStacks hV hW p) (i j : ℤ)
      (u : Stack.ChowGroup (schemeStack L.left) i) (v : Stack.ChowGroup (schemeStack R.left) j),
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    let c := (D : ℤ) - i
    let d := (E : ℤ) - j
    let k := i + j - (N : ℤ)
    letI : Smooth L.hom := SmoothOfRelativeDimension.smooth D _
    letI : Smooth R.hom := SmoothOfRelativeDimension.smooth E _
    letI : Smooth W.hom := SmoothOfRelativeDimension.smooth F _
    letI : IsProper l.left := inferInstanceAs (IsProper (pullback.fst a.left b.left))
    letI : IsProper r.left := inferInstanceAs (IsProper (pullback.snd a.left b.left))
    ∃ z : Stacks.Chow.chowGroup C₀ W.hom k,
      ψ(W, i + j - (N : ℤ)).toIntLinearMap.baseChange ℚ
          (chowProperPushforward ℂ _ hV hW p hp (refinedGysin hW hT hT ι t N reg (i + j)
            ((bigJFixed_chow_product hL hR hT x y prod i j).exists.choose
              ((1 : ℚ) ⊗ₜ[ℤ] u) ((1 : ℚ) ⊗ₜ[ℤ] v)))) =
        (1 : ℚ) ⊗ₜ[ℤ] z ∧
      chowGroupToCodimension W.hom k (c + d) z =
        Stacks.Chow.codimensionIntersectionProduct ℂ W.hom c d
          (Stacks.Chow.codimensionGysin W.hom L.hom (Over.w l) c
            (chowGroupToCodimension L.hom i c (tauCeti_chowEquiv L.hom i
              (chowGroupSchemeStackHom ℂ L.left i u))))
          (Stacks.Chow.codimensionGysin W.hom R.hom (Over.w r) d
            (chowGroupToCodimension R.hom j d (tauCeti_chowEquiv R.hom j
              (chowGroupSchemeStackHom ℂ R.left j v)))) := by
  intro W T _ _ _ _ _ _ inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg t V hV p hp i j u v
    l r c d k
  let hLs : Smooth L.hom := SmoothOfRelativeDimension.smooth D _
  let hRs : Smooth R.hom := SmoothOfRelativeDimension.smooth E _
  let hWs : Smooth W.hom := SmoothOfRelativeDimension.smooth F _
  let hl : IsProper l.left := inferInstanceAs (IsProper (pullback.fst a.left b.left))
  let hr : IsProper r.left := inferInstanceAs (IsProper (pullback.snd a.left b.left))
  refine ⟨_, trrScheme_product Y L R a b N D E F hN hF inc h₁ h₂ hL hR hT hW x hx y hy
    prod ι hι reg hp i j u v, ?_⟩
  let : Smooth (a.left ≫ Y.hom) := by rw [Over.w]; exact hLs
  let : Smooth (b.left ≫ Y.hom) := by rw [Over.w]; exact hRs
  let : Smooth (pullback.fst a.left b.left ≫ (a.left ≫ Y.hom)) := hWs
  have da := relativeDimension_congr (Over.w a).symm
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension D L.hom)
  have db := relativeDimension_congr (Over.w b).symm
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension E R.hom)
  have dm := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension F W.hom
  have hz := trrChow_intersection Y.hom hN a.left b.left da db dm
    (by omega) i j c d (by unfold c; omega) (by unfold d; omega)
    (tauCeti_chowEquiv (a.left ≫ Y.hom) i (chowGroupSchemeStackHom ℂ L.left i u))
    (tauCeti_chowEquiv (b.left ≫ Y.hom) j (chowGroupSchemeStackHom ℂ R.left j v))
  have changeBase {S : Scheme} [IsLocallyNoetherian S]
      {p q : S ⟶ (Stacks.Chow.fieldChowSituation ℂ).S} [Smooth p] [Smooth q] (h : p = q)
      (k m : ℤ) (v : TauCeti.AlgebraicGeometry.Chow.ChowGroup S k) :
      HEq (chowGroupToCodimension p k m (tauCeti_chowEquiv p k v))
        (chowGroupToCodimension q k m (tauCeti_chowEquiv q k v)) := by
    subst q
    rfl
  refine hz.trans ?_
  exact congrArg₂ (fun v w => Stacks.Chow.codimensionIntersectionProduct ℂ W.hom c d v w)
    (trrChow_gysin_congr (Over.w a) rfl _ (Over.w l)
      (changeBase (Over.w a) i c (chowGroupSchemeStackHom ℂ L.left i u)))
    (trrChow_gysin_congr (Over.w b) rfl _ (Over.w r)
      (changeBase (Over.w b) j d (chowGroupSchemeStackHom ℂ R.left j v)))

end HodgeAtoms

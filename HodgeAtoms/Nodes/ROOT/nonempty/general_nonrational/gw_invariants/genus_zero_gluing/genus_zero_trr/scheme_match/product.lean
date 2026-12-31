module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import StacksFrontier.AlgebraicGeometry.Chow.SmoothIntersectionProduct
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.SmoothIntersectionProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_match.gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_space
import StacksFrontier.AlgebraicGeometry.Chow.TripleIntersectionProductExterior
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinTransversal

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

/-- Applying a homomorphism over the rational numbers to an integral class. -/
theorem trrRational_integral {B C : Type*} [AddCommGroup B] [AddCommGroup C] (G : B →+ C)
    (w : ℚ ⊗[ℤ] C) (t : ℚ ⊗[ℤ] B) (b : B) (c : C) (h : w = G.toIntLinearMap.baseChange ℚ t)
    (ht : t = (1 : ℚ) ⊗ₜ[ℤ] b) (hc : c = G b) : w = (1 : ℚ) ⊗ₜ[ℤ] c := by
  subst ht hc
  exact h.trans (LinearMap.baseChange_tmul _ _ _)

/-- The intersection product over a smooth base X of classes on L and R is the Gysin pullback of
their exterior product along the inclusion of the fibre product, also when the structure maps of L
and R are only equal to the composites through X. -/
theorem trrChow_product_gysin {X L R : Scheme.{0}} (s : X ⟶ (C₀).S) [LocallyOfFiniteType s] [Smooth s]
    {N : ℕ} (hN : Stacks.AlgebraicGeometry.RelativeDimension s N)
    (a : L ⟶ X) [LocallyOfFiniteType a] (b : R ⟶ X) [LocallyOfFiniteType b]
    [IsLocallyNoetherian L] [IsLocallyNoetherian R]
    (p : L ⟶ (C₀).S) [LocallyOfFiniteType p] (r : R ⟶ (C₀).S) [LocallyOfFiniteType r]
    (hp : a ≫ s = p) (hr : b ≫ s = r)
    (inc : Limits.pullback a b ⟶ Limits.pullback p r) [LocallyOfFiniteType inc]
    (h₁ : inc ≫ pullback.fst p r = pullback.fst a b) (h₂ : inc ≫ pullback.snd p r = pullback.snd a b)
    [Smooth (pullback.fst p r ≫ p)] [Smooth (pullback.fst a b ≫ (a ≫ s))]
    (hinc : inc ≫ (pullback.fst p r ≫ p) = pullback.fst a b ≫ (a ≫ s)) (d e : ℕ)
    (hd : Stacks.AlgebraicGeometry.RelativeDimension (pullback.fst a b ≫ (a ≫ s)) d)
    (he : Stacks.AlgebraicGeometry.RelativeDimension (pullback.fst p r ≫ p) e)
    (hdim : (N : ℤ) = (e : ℤ) - d) (i j : ℤ)
    (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup L i)
    (y : TauCeti.AlgebraicGeometry.Chow.ChowGroup R j) :
    Stacks.Chow.smoothIntersectionProductBilin C₀
        (fun x _ => Stacks.Chow.fieldChowSituation_dimensionFunction ℂ x) s hN a b i j
        (tauCeti_chowEquiv (a ≫ s) i x) (tauCeti_chowEquiv (b ≫ s) j y) =
      Stacks.Chow.smoothGysinChow C₀ (pullback.fst a b ≫ (a ≫ s)) (pullback.fst p r ≫ p) hinc N (i + j)
        (Stacks.Chow.chowExteriorProduct C₀
          (fun x _ => Stacks.Chow.fieldChowSituation_dimensionFunction ℂ x) p r i j
          (tauCeti_chowEquiv p i x ⊗ₜ[ℤ] tauCeti_chowEquiv r j y)) := by
  subst hp hr
  have hu : inc = Stacks.Chow.fibreProductToExteriorProduct s a b := by
    apply pullback.hom_ext
    · exact h₁.trans (Stacks.Chow.fibreProductToExteriorProduct_fst s a b).symm
    · exact h₂.trans (Stacks.Chow.fibreProductToExteriorProduct_snd s a b).symm
  have hθ : (pullbackDiagonalMapIdIso a b s).hom ≫ inc = pullback.snd (pullback.diagonal s)
      (Stacks.Chow.exteriorToSelfProduct C₀ s a b) := by
    rw [hu]
    exact Stacks.Chow.pullbackDiagonalMapIdIso_hom_comp_fibreProductToExteriorProduct s a b
  exact trrChow_intersection_gysin s hN a b i j _ _ inc hinc hθ d e hd he hdim

/-- Two smooth projective varieties mapping to a common smooth variety Y: under the comparison of
Chow groups of scheme stacks with Chow groups of schemes, the refined Gysin map of the inclusion of
their fibre product over Y into their product sends the exterior product of two classes to their
intersection product over Y. -/
@[blueprint "HodgeAtoms.trrScheme_product"]
theorem trrScheme_product (Y L R : Over S₀) (a : L ⟶ Y) (b : R ⟶ Y)
    [LocallyOfFiniteType a.left] [LocallyOfFiniteType b.left]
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
      ψ(W, i + j - (N : ℤ)).toIntLinearMap.baseChange ℚ
          (chowProperPushforward ℂ _ hV hW p hp (refinedGysin hW hT hT ι t N reg (i + j)
            ((bigJFixed_chow_product hL hR hT x y prod i j).exists.choose
              ((1 : ℚ) ⊗ₜ[ℤ] u) ((1 : ℚ) ⊗ₜ[ℤ] v)))) =
        (1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.smoothIntersectionProductBilin C₀
          (fun x _ => Stacks.Chow.fieldChowSituation_dimensionFunction ℂ x) Y.hom hN a.left b.left i j
          (tauCeti_chowEquiv (a.left ≫ Y.hom) i (chowGroupSchemeStackHom ℂ L.left i u))
          (tauCeti_chowEquiv (b.left ≫ Y.hom) j (chowGroupSchemeStackHom ℂ R.left j v)) := by
  intro W T _ _ _ _ _ _ inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg t V hV p hp i j u v
  let l : T ⟶ L := Over.homMk (pullback.fst L.hom R.hom) rfl
  let r : T ⟶ R := Over.homMk (pullback.snd L.hom R.hom) pullback.condition.symm
  obtain ⟨hTi, hTs, hTp⟩ := trrCutProduct_space D E l r (IsPullback.of_hasPullback L.hom R.hom)
  have : IsProper L.hom := inferInstance
  have : IsProper R.hom := inferInstance
  have : IsProper T.hom := inferInstance
  have : LocallyOfFiniteType (T.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType T.hom)
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  have : Smooth T.hom := SmoothOfRelativeDimension.smooth (D + E) _
  have : Smooth W.hom := SmoothOfRelativeDimension.smooth F _
  have hinc : inc ≫ T.hom = W.hom := by
    change inc ≫ pullback.fst L.hom R.hom ≫ L.hom = pullback.fst a.left b.left ≫ a.left ≫ Y.hom
    rw [← Category.assoc, h₁, Over.w a]
  let f : W ⟶ T := Over.homMk inc hinc
  have : LocallyOfFiniteType (inc ≫ T.hom) := by rw [hinc]; infer_instance
  have : LocallyOfFiniteType inc := locallyOfFiniteType_of_comp inc T.hom
  have : LocallyOfFiniteType f.left := ‹LocallyOfFiniteType inc›
  have dW := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension F W.hom
  have dT := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension (D + E) T.hom
  have g := trrScheme_gysin W T F (D + E) f N hF hW hT ι hι reg hp (i + j)
    ((bigJFixed_chow_product hL hR hT x y prod i j).exists.choose
      ((1 : ℚ) ⊗ₜ[ℤ] u) ((1 : ℚ) ⊗ₜ[ℤ] v))
  have e := trrProduct_scheme L R hL hR hT x hx y hy prod i j u v
  have : Smooth (pullback.fst L.hom R.hom ≫ L.hom) := ‹Smooth T.hom›
  have : Smooth (pullback.fst a.left b.left ≫ (a.left ≫ Y.hom)) := ‹Smooth W.hom›
  have c := trrChow_product_gysin Y.hom hN a.left b.left L.hom R.hom (Over.w a) (Over.w b) inc h₁ h₂
    hinc F (D + E) dW dT (by omega) i j (chowGroupSchemeStackHom ℂ L.left i u)
    (chowGroupSchemeStackHom ℂ R.left j v)
  exact trrRational_integral (Stacks.Chow.smoothGysinChow C₀ W.hom T.hom (Over.w f) N (i + j))
    _ _ _ _ g e c

end HodgeAtoms

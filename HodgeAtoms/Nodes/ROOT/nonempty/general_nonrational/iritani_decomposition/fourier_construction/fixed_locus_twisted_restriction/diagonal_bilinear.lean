module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_chow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
open Stacks.WeilCohomology

set_option backward.isDefEq.respectTransparency false

/-- Transport a rational bilinear map across integral comparisons, preserving
the specified integral representatives of its values on generators. -/
theorem bigJFixed_diagonal_transport {A B C X Y Z U : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup U]
    (a : A →+ X) (b : B →+ Y) (c : C →+ Z)
    (e : A ≃+ X) (f : B ≃+ Y) (ha : a = e.toAddMonoidHom) (hb : b = f.toAddMonoidHom)
    (g : Z ≃+ U) (P : X → Y → U → Prop)
    (T : (ℚ ⊗[ℤ] A) →ₗ[ℚ] (ℚ ⊗[ℤ] B) →ₗ[ℚ] (ℚ ⊗[ℤ] C))
    (h : ∀ u v, ∃ w, (g.toAddMonoidHom.comp c).toIntLinearMap.baseChange ℚ
      (T (1 ⊗ₜ[ℤ] u) (1 ⊗ₜ[ℤ] v)) = 1 ⊗ₜ[ℤ] w ∧ P (a u) (b v) w) :
    ∃ M : (ℚ ⊗[ℤ] X) →ₗ[ℚ] (ℚ ⊗[ℤ] Y) →ₗ[ℚ] (ℚ ⊗[ℤ] Z),
      (∀ u v, M (a.toIntLinearMap.baseChange ℚ u) (b.toIntLinearMap.baseChange ℚ v) =
        c.toIntLinearMap.baseChange ℚ (T u v)) ∧
      ∀ x y, ∃ w, M (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = 1 ⊗ₜ[ℤ] g.symm w ∧ P x y w := by
  subst a b
  let G := T.compr₂ (c.toIntLinearMap.baseChange ℚ)
  let M := G.compl₁₂ (e.symm.toAddMonoidHom.toIntLinearMap.baseChange ℚ)
    (f.symm.toAddMonoidHom.toIntLinearMap.baseChange ℚ)
  refine ⟨M, ?_, ?_⟩
  · have he : M.compl₁₂ (e.toAddMonoidHom.toIntLinearMap.baseChange ℚ)
        (f.toAddMonoidHom.toIntLinearMap.baseChange ℚ) = G := by
      apply trrRational_bilinear
      intro u v
      simp [M, LinearMap.baseChange_tmul]
    exact fun u v => LinearMap.congr_fun (LinearMap.congr_fun he u) v
  · intro x y
    obtain ⟨w,hw,hP⟩ := h (e.symm x) (f.symm y)
    refine ⟨w,?_,by simpa using hP⟩
    have hw' := trrRational_descend g c c rfl (AddMonoidHom.id U) _ (1 ⊗ₜ[ℤ] w) w (g.symm w)
      (hw.trans (LinearMap.baseChange_tmul (AddMonoidHom.id U).toIntLinearMap (1 : ℚ) w).symm) rfl rfl
    simpa only [M, G, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
      LinearMap.baseChange_tmul, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coe_toIntLinearMap] using hw'

/-- The scheme operation induced by the refined stack diagonal, with its
codimension intersection formula on integral generators. -/
theorem bigJFixed_diagonal_bilinear (Y L R : Over S₀) (a : L ⟶ Y) (b : R ⟶ Y)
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
    ∀ (hp : IsProperMorphismDMStacks hV hW p) (i j : ℤ),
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
    ∃ M : (ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup L.left i) →ₗ[ℚ]
      (ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup R.left j) →ₗ[ℚ]
      (ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left k),
      (∀ u v, M ((chowGroupSchemeStackHom ℂ L.left i).toIntLinearMap.baseChange ℚ u)
          ((chowGroupSchemeStackHom ℂ R.left j).toIntLinearMap.baseChange ℚ v) =
        (chowGroupSchemeStackHom ℂ W.left k).toIntLinearMap.baseChange ℚ
          (chowProperPushforward ℂ _ hV hW p hp (refinedGysin hW hT hT ι t N reg (i + j)
            ((bigJFixed_chow_product hL hR hT x y prod i j).exists.choose u v)))) ∧
      ∀ u v, ∃ z : Stacks.Chow.chowGroup C₀ W.hom k,
        M (1 ⊗ₜ[ℤ] u) (1 ⊗ₜ[ℤ] v) = 1 ⊗ₜ[ℤ] (tauCeti_chowEquiv W.hom k).symm z ∧
        chowGroupToCodimension W.hom k (c + d) z =
          Stacks.Chow.codimensionIntersectionProduct ℂ W.hom c d
            (Stacks.Chow.codimensionGysin W.hom L.hom (Over.w l) c
              (chowGroupToCodimension L.hom i c (tauCeti_chowEquiv L.hom i u)))
            (Stacks.Chow.codimensionGysin W.hom R.hom (Over.w r) d
              (chowGroupToCodimension R.hom j d (tauCeti_chowEquiv R.hom j v))) := by
  intro W T _ _ _ _ _ _ inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg t V hV p hp i j l r c d k
  let G := (bigJFixed_chow_product hL hR hT x y prod i j).exists.choose.compr₂
    ((chowProperPushforward ℂ _ hV hW p hp).comp (refinedGysin hW hT hT ι t N reg (i + j)))
  exact bigJFixed_diagonal_transport (chowGroupSchemeStackHom ℂ L.left i)
    (chowGroupSchemeStackHom ℂ R.left j) (chowGroupSchemeStackHom ℂ W.left k)
    (exists_addEquiv_chowGroup_schemeStack ℂ L.left i).choose
    (exists_addEquiv_chowGroup_schemeStack ℂ R.left j).choose
    (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ L.left i)
    (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ R.left j)
    (tauCeti_chowEquiv W.hom k) _ G
    (bigJFixed_diagonal_chow Y L R a b N D E F hN hF inc h₁ h₂ hL hR hT hW x hx y hy prod ι hι reg hp i j)

end HodgeAtoms

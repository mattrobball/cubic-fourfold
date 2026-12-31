module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_step
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.universal_values
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "cmp" => @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))

/-- Two maps from a stack to a scheme with the same value at every object are isomorphic. -/
theorem bigJFixed_cell_of_values {N : StackInGroupoids.{0}} {Z : Scheme.{0}}
    (a b : StackInGroupoids.Hom N (schemeStack Z))
    (h : ∀ (T : Scheme.{0}) (x : N.toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj Z) (fib[a,⟨op T⟩].obj x) = pt (yoneda.obj Z) (fib[b,⟨op T⟩].obj x)) :
    Nonempty Cell(N,schemeStack Z; a,b) := by
  obtain rfl : a = b := strongTrans_eq_of_pt (P := yoneda.obj Z) (η := a) (θ := b) h
  exact ⟨Iso.refl _⟩

set_option cleanup.letToHave false in
/-- **The step of the ordered normalization, from values.** The step of the ordered
normalization holds as soon as every mark of the glued prefix has, on every object, the same
value as the mark of the piece it comes from. -/
theorem bigJFixed_ordered_step_values {X : StackOver base} (Y : SmoothProjectiveComplexVariety)
    {F : SmoothProjectiveComplexVariety} (f₀ : F.over ⟶ Y.over) (n k h : ℕ) (m : Fin (n+2) → ℕ)
    {d d' : H₂(Y)} (g : StackOver.Hom X M(Y,k,d)) (g' : StackOver.Hom X M(Y,h,d')) :
    let W := Fin.cons (n := (n+1)) (α := fun _ : Fin (n+2) => SmoothProjectiveComplexVariety) F
      (fun _ => Y)
    let f := Fin.cons (n := (n+1)) (α := fun i => (W i).over ⟶ Y.over) f₀ (fun _ => 𝟙 Y.over)
    ∀ (β : ∀ i, H₂(W i)) (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
      (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
      (x : ∀ i, StackOver.Hom X M(W i,m i,β i)),
    let M := fun i : Fin (n+1) => m i.castSucc
    let U : Fin n ↪ Fin (M 0) := ⟨fun w => u w.castSucc,
      fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
    let V : ∀ w : Fin n, Fin (M w.succ) := fun w => v w.castSucc
    ∀ (C : Fin h → Fin (n+1)) (A : ∀ j, Fin (M (C j)))
      (l : Fin h) (e : OneNodeMarks l (v (Fin.last n)) ≃ Fin k),
      -- the node of the prefix is the last node of the centre
      (⟨(C l).castSucc,A l⟩ : Σ i, Fin (m i)) = ⟨0,u (Fin.last n)⟩ →
      -- the other marks of the prefix and of the last piece are the marks of the whole
      (∀ t : {t // t ≠ l},
        (⟨(C t.val).castSucc,A t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inl t)),a (e (.inl t))⟩) →
      (∀ t : {t // t ≠ v (Fin.last n)},
        (⟨Fin.last (n+1),t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inr t)),a (e (.inr t))⟩) →
      -- the one-node gluing of the prefix with the last piece
      OneNodeCutGluing Y (β₂ := β (Fin.last (n+1))) l (v (Fin.last n)) e g'
        (x (Fin.last (n+1))) g →
      -- each mark of the glued prefix has the value of the mark of its piece
      (∀ (t : Fin h) (T : Scheme.{0}) (q : X.X.toSchPseudofunctor.obj ⟨op T⟩),
        pt (yoneda.obj Y.scheme) (fib[g'.left.vcomp ev(Y,h,d',𝟙 Y.over,t),⟨op T⟩].obj q) =
        pt (yoneda.obj Y.scheme) (fib[(x (C t).castSucc).left.vcomp
          ev(W (C t).castSucc,m (C t).castSucc,β (C t).castSucc,f (C t).castSucc,A t),
            ⟨op T⟩].obj q)) →
      bigJFixed_hasNormalization Y n h M (W := fun i => W i.castSucc) (f := fun i => f i.castSucc)
        (fun i => β i.castSucc) U V C A (fun i => x i.castSucc) g' →
      bigJFixed_hasNormalization Y (n+1) k m (W := W) (f := f) β u v c a x g := by
  intro W f β u v c a x M U V C A l e hl hinl hinr cut vals ih
  exact bigJFixed_ordered_step Y f₀ n k h m g g' β u v c a x C A l e hl hinl hinr cut
    (fun hQ j Ω hΩ => bigJFixed_prefix_values hQ _ (cmp j g'))
    (fun j t => bigJFixed_cell_of_values _ _
      (fun T q => vals t T (fib[j.left,⟨op T⟩].obj q))) ih

end HodgeAtoms.Stack

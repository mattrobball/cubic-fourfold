module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_cell
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_pasting
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
import HodgeAtoms.Nodes.«def».stack_layer.representable_morphism_faithful
public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

set_option quotPrecheck false
local infixr:80 " ≫ₛ " => @CategoryStruct.comp SchPseudofunctor _ _ _ _
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
set_option cleanup.letToHave false in
/-- The common section equation and the classifier comparison give all
six pastings for descent of the relative obstruction theory. -/
theorem mixedSectionPastings {n : ℕ}
    {G : Over (Spec (.of ℂ))} [GrpObj G] {M : StackOver (Spec (.of ℂ))}
    {B₁ B₂ B₃ C₁ C₂ C₃ M₃ P : StackInGroupoids.{0}}
    (p₂ : StackInGroupoids.Hom P B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (p₁ : StackInGroupoids.Hom M.X B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (b₁ : B₁.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (c₁ : C₁.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    (m₁ : StackInGroupoids.Hom P M.X)
    (i₁ : StackInGroupoids.Hom B₂ B₁) (k₁ : StackInGroupoids.Hom C₂ C₁)
    (z₁ : Cell(P, B₁; m₁ ≫ p₁, p₂ ≫ i₁)) (d₁ : Cell(C₂, B₁; k₁ ≫ q₁, q₂ ≫ i₁))
    (p₃ : StackInGroupoids.Hom M₃ B₃) (q₃ : StackInGroupoids.Hom C₃ B₃)
    (b₃ : B₃.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (c₃ : C₃.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e₃ : q₃ ≫ b₃ ≅ c₃ ≫ (universalPrestableCurve.{0} n).data.projection)
    (m₃ : StackInGroupoids.Hom P M₃)
    (i₃ : StackInGroupoids.Hom B₂ B₃) (k₃ : StackInGroupoids.Hom C₂ C₃)
    (z₃ : Cell(P, B₃; m₃ ≫ p₃, p₂ ≫ i₃)) (d₃ : Cell(C₂, B₃; k₃ ≫ q₃, q₂ ≫ i₃))
    (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := P.toSchPseudofunctor)
      (G := markedCurveStack.{0} n))
      (Pseudofunctor.StrongTrans.vcomp m₃ (Pseudofunctor.StrongTrans.vcomp p₃ b₃))
      (Pseudofunctor.StrongTrans.vcomp m₁ (Pseudofunctor.StrongTrans.vcomp p₁ b₁)))
    (hs : ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
        let j₁ := (cell[z₁,⟨op T⟩]).app x.fst ≪≫ fib[i₁,⟨op T⟩].mapIso x.iso ≪≫
          ((cell[d₁,⟨op T⟩]).app x.snd).symm
        let j₃ := (cell[z₃,⟨op T⟩]).app x.fst ≪≫ fib[i₃,⟨op T⟩].mapIso x.iso ≪≫
          ((cell[d₃,⟨op T⟩]).app x.snd).symm
        ((fib[c₃,⟨op T⟩].obj (fib[k₃,⟨op T⟩].obj x.snd)).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T)
            ((e₃.inv.as.app ⟨op T⟩).toNatTrans.app (fib[k₃,⟨op T⟩].obj x.snd) ≫
              fib[b₃,⟨op T⟩].map j₃.inv)).left.hom) ≫
          (MarkedCurveSections.familyHom (T := T)
            ((w.hom.as.app ⟨op T⟩).toNatTrans.app x.fst)).left.hom =
        ((fib[c₁,⟨op T⟩].obj (fib[k₁,⟨op T⟩].obj x.snd)).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T)
            ((e₁.inv.as.app ⟨op T⟩).toNatTrans.app (fib[k₁,⟨op T⟩].obj x.snd) ≫
              fib[b₁,⟨op T⟩].map j₁.inv)).left.hom))
    (r : StackInGroupoids.Hom M.X B₁) (ψ : Cell(M.X,B₁;p₁,r))
    {act : DmStackGroupAction (G := G) M.X M.toBase}
    {hi : act.smul.vcomp r = (groupSchemeActionProjectionPseudofunctor G M).vcomp r}
    (K : TwoFiberProductActionPackage (M := M) (B := B₁) (C := C₁) p₁ r q₁ ψ act hi)
    (s : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ))))
    (hb : ∀ V, (fib[b₁,V].prod' fib[s,V]).IsEquivalence)
    (hc : ∀ V, (fib[c₁,V].prod' (fib[q₁,V] ⋙ fib[s,V])).IsEquivalence) :
    let C := twoFibreProductStack p₁ q₁
    let H := twoFibreProductStack p₂ q₂
    let Y := twoFibreProductStack p₃ q₃
    let π : StackInGroupoids.Hom C M.X := TauCeti.Stack.twoFiberProduct.fst.{1,0} p₁ q₁
    let u : StackInGroupoids.Hom H P := TauCeti.Stack.twoFiberProduct.fst.{1,0} p₂ q₂
    let ρ : StackInGroupoids.Hom Y M₃ := TauCeti.Stack.twoFiberProduct.fst.{1,0} p₃ q₃
    let l : StackInGroupoids.Hom H C := twoFiberProductCubeMap p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁
    let k : StackInGroupoids.Hom H Y := twoFiberProductCubeMap p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃
    let D := twoFibreProductStack (X := H) (Z := H) k k
    let R := twoFibreProductStack m₃ m₃
    let i : StackInGroupoids.Hom D H := TauCeti.Stack.twoFiberProduct.fst.{1,0} k k
    let j : StackInGroupoids.Hom D H := TauCeti.Stack.twoFiberProduct.snd.{1,0} k k
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst m₃ m₃
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd m₃ m₃
    let W : StackOver (Spec (.of ℂ)) := ⟨C,π.vcomp M.toBase⟩
    ∀ (d : StackInGroupoids.Hom R (groupSchemeActionProduct G M).X)
      (L : Cell(R,M.X;b.vcomp m₁,d.vcomp act.smul))
      (t : Cell(R,B₁;(b.vcomp m₁).vcomp p₁,(a.vcomp m₁).vcomp p₁)),
      (∀ V (o : R.toSchPseudofunctor.obj V),
        let m := fib[act.smul,V].obj (fib[d,V].obj o)
        let x := fib[m₁,V].obj o.fst
        (∀ h : fib[r,V].obj m = fib[r,V].obj x,
          cellAt t.hom V o = fib[p₁,V].map (cellAt L.hom V o) ≫ cellAt ψ.hom V m ≫
            eqToHom h ≫ cellAt ψ.inv V x) ∧
        fib[b₁,V].map (cellAt t.inv V o) = cellAt w.inv V o.fst ≫
          (fib[p₃,V] ⋙ fib[b₃,V]).map o.iso.hom ≫ cellAt w.hom V o.snd) →
    ∀ {J : BaseHomProperty.{0}}, IsRepresentableWith J π →
    ∀ (sq : DmActionCartesianSquares (C := W) (M := M) K.projection)
      (sqY : Square[H.toSchPseudofunctor; k, u; ρ, m₃])
      (sqC : Square[H.toSchPseudofunctor; l, u; π, m₁])
      (eY : k ≫ₛ ρ = u ≫ₛ m₃) (eC : l ≫ₛ π = u ≫ₛ m₁),
      cartesianSquareCell sqY = eqToIso eY →
      cartesianSquareCell sqC = eqToIso eC →
    let s₀ := groupSchemeActionProjectionPseudofunctor G M
    let pr := groupSchemeActionProjectionPseudofunctor G W
    let v := K.projection.onProduct
    ∀ (e1 : a ≫ₛ m₁ = d ≫ₛ s₀),
      ∃ (r : StackInGroupoids.Hom D R) (t : StackInGroupoids.Hom D (groupSchemeActionProduct G W).X)
        (sa : Square[D.toSchPseudofunctor; i, r; u, a])
        (sb : Square[D.toSchPseudofunctor; j, r; u, b])
        (st : Square[D.toSchPseudofunctor; t, r; v, d])
        (U : Square[D.toSchPseudofunctor; j.vcomp k, r; ρ, b.vcomp m₃])
        (M : Square[D.toSchPseudofunctor; t.vcomp pr, r; π, d.vcomp s₀])
        (N : Square[D.toSchPseudofunctor; t.vcomp K.action.smul, r; π, d.vcomp act.smul])
        (e0 : i ≫ₛ l = t ≫ₛ pr) (β : Cell(D,C;j ≫ₛ l,t ≫ₛ K.action.smul)),
        IsNodalPasting sqY sa U (twoFibreProductComm k k) (twoFibreProductComm m₃ m₃) ∧
        IsNodalPasting sqY sb U (Iso.refl _) (Iso.refl _) ∧
        IsNodalPasting sqC sa M (eqToIso e0) (eqToIso e1) ∧
        IsNodalPasting sqC sb N β L ∧
        IsNodalPasting sq.projection st M (Iso.refl _) (Iso.refl _) ∧
        IsNodalPasting sq.action st N (Iso.refl _) (Iso.refl _) := by
  intro C H Y π u ρ l k D R i j a b W d L t ht J hj sq sqY sqC eY eC hY hC s₀ pr v e1
  have hπ : ∀ V, fib[π,V].Faithful := fun V =>
    ⟨fun {_ _ _ _} h => faithful_of_representable (V := V.as.unop) hj _ _ h⟩
  let c := cartesianSquareCell sqY
  let z : StackInGroupoids.Hom D R := twoFiberProductCubeMap m₃ m₃ k k u u ρ c.symm c.symm
  exact ⟨z, nodalKernelPastings (W := W) (X := M) (V := H) (Y := Y) K.projection rfl
    sqY sqC sq.projection sq.action eY eC hY hC sq.projection_cell sq.action_cell d L e1
    (mixedKernelActionCell p₂ q₂ p₁ q₁ b₁ c₁ e₁ m₁ i₁ k₁ z₁ d₁
      p₃ q₃ b₃ c₃ e₃ m₃ i₃ k₃ z₃ d₃ w hs r ψ K s hb hc d L t ht hπ eC eY z)⟩

end HodgeAtoms

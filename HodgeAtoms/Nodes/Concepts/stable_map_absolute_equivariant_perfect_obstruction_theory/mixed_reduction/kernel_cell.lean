module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_section
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.action_curve_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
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

set_option cleanup.letToHave false in
/-- Lift the action comparison on the kernel pair to the original curve,
with the specified component on the base. -/
theorem mixedKernelActionCell {n : ℕ}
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
      (∀ V, fib[π,V].Faithful) →
    ∀ (_hC : @Eq (H.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) (l.vcomp π) (u.vcomp m₁)) (hY : @Eq (H.toSchPseudofunctor ⟶ M₃.toSchPseudofunctor) (k.vcomp ρ) (u.vcomp m₃))
      (v : StackInGroupoids.Hom D R) (ea : @Eq (D.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (i.vcomp u) (v.vcomp a)) (eb : @Eq (D.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (j.vcomp u) (v.vcomp b)),
      (∀ V (x : D.toSchPseudofunctor.obj V),
        fib[ρ,V].map x.iso.hom ≫ cellAt (eqToIso hY).hom V x.snd =
        cellAt (eqToIso hY).hom V x.fst ≫ fib[m₃,V].map (cellAt (eqToIso ea).hom V x) ≫
        (fib[v,V].obj x).iso.hom ≫ fib[m₃,V].map (cellAt (eqToIso eb).inv V x)) →
    ∀ (z : StackInGroupoids.Hom D (groupSchemeActionProduct G W).X)
      (_ : z.vcomp (groupSchemeActionProjectionPseudofunctor G W) = i.vcomp l)
      (_ : z.vcomp K.projection.onProduct = v.vcomp d)
      (h₀ : @Eq (D.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ((j.vcomp l).vcomp π) (v.vcomp (b.vcomp m₁)))
      (h₁ : @Eq (D.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) (v.vcomp (d.vcomp act.smul)) ((z.vcomp K.action.smul).vcomp π)),
      ∃ β : Cell(D,C;j.vcomp l,z.vcomp K.action.smul),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) β π =
          eqToIso h₀ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v L ≪≫ eqToIso h₁ := by
  intro C H Y π u ρ l k D R i j a b W d L t ht hπ hC hY v ea eb hf z ez et h₀ h₁
  have e : @Eq (D.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ((z.vcomp K.projection.onProduct).vcomp act.smul) (v.vcomp (d.vcomp act.smul)) := by
    rw [et, strongTrans_vcomp_assoc]
  let E := eqToIso h₀ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v L ≪≫ eqToIso e.symm
  refine (curveActionCellLift (D := D) K b₁ s c₁ e₁ hb hc (j.vcomp l) z E
    (e.trans h₁) hπ ?_).elim fun β hβ => ⟨β, hβ.trans ?_⟩
  · intro V o
    let y := fib[v,V].obj o
    have hx := congrArg (fun f => fib[f,V].obj o) ez
    have hm := congrArg (fun f => fib[f,V].obj o) e
    have ha := congrArg (fun f => fib[f,V].obj o) ea
    have hb' := congrArg (fun f => fib[f,V].obj o) eb
    have hh := hf V o
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_strongTrans_app, eqToHom_map] at hh
    refine mixedKernelSectionLift p₂ q₂ p₁ q₁ b₁ c₁ e₁ m₁ i₁ k₁ z₁ d₁
      p₃ q₃ b₃ c₃ e₃ m₃ i₃ k₃ z₃ d₃ w hs r ψ V.as.unop
      (cellAt L.hom V y) y.iso.hom
      ⟨cellAt t.hom V y, cellAt t.inv V y, congrArg (fun f => cellAt f V y) t.hom_inv_id,
        congrArg (fun f => cellAt f V y) t.inv_hom_id⟩
      (ht V y).1 (ht V y).2 o.fst o.snd ha hb' _ _ (fib[k,V].obj o.fst)
      (fib[k,V].obj o.snd) hx rfl rfl rfl ?_ ?_ ?_ ?_ hm _ o.iso.hom ?_ hh
    · exact (congrArg (fun x : C.toSchPseudofunctor.obj V => x.fst) hx).trans
        (congrArg (fun f => fib[f,V].obj o.fst) hC)
    · exact congrArg (fun f => fib[f,V].obj o.snd) hC
    · exact congrArg (fun f => fib[f,V].obj o.fst) hY
    · exact congrArg (fun f => fib[f,V].obj o.snd) hY
    · exact congrArg₂ (fun g h => g ≫ cellAt L.hom V y ≫ h)
        (eqToHom_strongTrans_app h₀ V o) (eqToHom_strongTrans_app e.symm V o)
  · simp only [E, Iso.trans_assoc, eqToIso_trans]

end HodgeAtoms

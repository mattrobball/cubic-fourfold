module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_representative
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

set_option cleanup.letToHave false in
/-- An arrow on the mixed curve identifies the two sections along the
classifier isomorphism on the original curve. -/
theorem mixedKernelSectionLift {n : ℕ}
    {B₁ B₂ B₃ C₁ C₂ C₃ M₁ M₃ P : StackInGroupoids.{0}}
    (p₂ : StackInGroupoids.Hom P B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (b₁ : B₁.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (c₁ : C₁.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    (m₁ : StackInGroupoids.Hom P M₁)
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
    (r : StackInGroupoids.Hom M₁ B₁) (ψ : Cell(M₁,B₁;p₁,r))
    (T : Scheme.{0}) :
    let V := LocallyDiscrete.mk (op T)
    let A := fib[m₁,V]
    let Q := fib[m₃,V]
    let F := fib[p₁,V]
    let R := fib[r,V]
    let G := fib[p₃,V] ⋙ fib[b₃,V]
    let D := twoFibreProductStack p₂ q₂
    let U := twoFibreProductStack p₁ q₁
    let Y := twoFibreProductStack p₃ q₃
    let pt := fun x : U.toSchPseudofunctor.obj V =>
      (fib[c₁,V].obj x.snd).val.section_.hom ≫ (MarkedCurveSections.familyHom (T := T)
        (cellAt e₁.inv V x.snd ≫ fib[b₁,V].map x.iso.inv)).left.hom
    ∀ {a b : P.toSchPseudofunctor.obj V} {m : M₁.toSchPseudofunctor.obj V}
      (l : A.obj b ⟶ m) (f : Q.obj a ⟶ Q.obj b) (t : F.obj (A.obj b) ≅ F.obj (A.obj a)),
      (∀ h : R.obj m = R.obj (A.obj a),
        t.hom = F.map l ≫ cellAt ψ.hom V m ≫ eqToHom h ≫ cellAt ψ.inv V (A.obj a)) →
      fib[b₁,V].map t.inv = cellAt w.inv V a ≫ G.map f ≫ cellAt w.hom V b →
    ∀ (i j : D.toSchPseudofunctor.obj V) (ha : i.fst = a) (hb : j.fst = b)
      (x y : U.toSchPseudofunctor.obj V) (u v : Y.toSchPseudofunctor.obj V)
      (_ : x = fib[twoFiberProductCubeMap p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁,V].obj i)
      (_ : y = fib[twoFiberProductCubeMap p₁ q₁ p₂ q₂ m₁ k₁ i₁ z₁ d₁,V].obj j)
      (_ : u = fib[twoFiberProductCubeMap p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃,V].obj i)
      (_ : v = fib[twoFiberProductCubeMap p₃ q₃ p₂ q₂ m₃ k₃ i₃ z₃ d₃,V].obj j)
      (_ : x.fst = A.obj i.fst) (hy : y.fst = A.obj j.fst)
      (hu : u.fst = Q.obj i.fst) (hv : v.fst = Q.obj j.fst)
      {m' : M₁.toSchPseudofunctor.obj V} (hm : m' = m) (l' : y.fst ⟶ m') (f' : u ⟶ v),
      l' = eqToHom (hy.trans (congrArg A.obj hb)) ≫ l ≫ eqToHom hm.symm →
      f'.fst ≫ eqToHom hv = eqToHom hu ≫ eqToHom (congrArg Q.obj ha) ≫
        f ≫ eqToHom (congrArg Q.obj hb.symm) →
      ∃ t' : F.obj y.fst ≅ F.obj x.fst,
        (∀ h : R.obj m' = R.obj x.fst,
          t'.hom = F.map l' ≫ cellAt ψ.hom V m' ≫ eqToHom h ≫ cellAt ψ.inv V x.fst) ∧
        pt x ≫ (MarkedCurveSections.familyHom (T := T) (fib[b₁,V].map t'.inv)).left.hom =
          pt y := by
  intro V A Q F R G D U Y pt a b m l f t ht hw i j ha hb x y u v ex ey eu ev hx hy hu hv
    m' hm l' f' hl hf
  let ψ' : F ≅ R := NatIso.ofComponents (fun z =>
    ⟨cellAt ψ.hom V z, cellAt ψ.inv V z, congrArg (fun h => cellAt h V z) ψ.hom_inv_id,
      congrArg (fun h => cellAt h V z) ψ.inv_hom_id⟩)
    (fun g => (ψ.hom.as.app V).toNatTrans.naturality g)
  have h := sectionCubeRepresentative p₂ q₂ p₁ q₁ b₁ c₁ e₁ m₁ i₁ k₁ z₁ d₁
    p₃ q₃ b₃ c₃ e₃ m₃ i₃ k₃ z₃ d₃ w hs T
  exact mixedKernelPointComparison p₃ q₃ b₃ c₃ e₃ T A.obj Q.obj F R ψ' fib[b₁,V]
    (fun z => ⟨cellAt w.hom V z, cellAt w.inv V z,
      congrArg (fun h => cellAt h V z) w.hom_inv_id,
      congrArg (fun h => cellAt h V z) w.inv_hom_id⟩) l f t ht hw ha hb hx hy hm
    (u := u) (v := v) hu hv l' f' hl hf (pt x) (pt y)
    (h i x u ex eu hx hu) (h j y v ey ev hy hv)

end HodgeAtoms

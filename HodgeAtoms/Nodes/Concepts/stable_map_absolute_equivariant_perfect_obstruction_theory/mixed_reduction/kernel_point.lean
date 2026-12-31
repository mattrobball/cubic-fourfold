module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_transport
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.classifier_cast

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- A kernel pair arrow in the mixed curve gives the action formula on
the original sections, allowing both changes of projection representative. -/
theorem mixedKernelPointComparison {n : ℕ} {B C Z : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom Z B) (q₃ : StackInGroupoids.Hom C B)
    (b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e : q₃ ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
    (T : Scheme.{0}) {P M D : Type*} [Category* M] [Category* D] :
    let V := LocallyDiscrete.mk (op T)
    let U := twoFibreProductStack g q₃
    let pt := fun x : U.toSchPseudofunctor.obj V =>
      (fib[c,V].obj x.snd).val.section_.hom ≫
        (familyHom (T := T) (cellAt e.inv V x.snd ≫ fib[b,V].map x.iso.inv)).left.hom
    let r := fib[g,V] ⋙ fib[b,V]
    ∀ (p : P → M) (q : P → Z.toSchPseudofunctor.obj V) (F R : M ⥤ D) (ψ : F ≅ R)
      (d : D ⥤ (markedCurveStack.{0} n).obj V) (w : ∀ a, r.obj (q a) ≅ d.obj (F.obj (p a))),
    let L := fun x => (familyOf (T := T) (d.obj (F.obj x))).space.left.obj
    let comp := fun (a : P) (x : M) (u : U.toSchPseudofunctor.obj V)
        (hx : x = p a) (hu : u.fst = q a) =>
      eqToIso (congrArg r.obj hu) ≪≫ w a ≪≫ eqToIso (congrArg (fun z => d.obj (F.obj z)) hx.symm)
    ∀ {a₀ b₀ : P} {m : M} (l : p b₀ ⟶ m) (f : q a₀ ⟶ q b₀)
      (t : F.obj (p b₀) ≅ F.obj (p a₀)),
      (∀ h : R.obj m = R.obj (p a₀),
        t.hom = F.map l ≫ ψ.hom.app m ≫ eqToHom h ≫ ψ.inv.app (p a₀)) →
      d.map t.inv = (w a₀).inv ≫ r.map f ≫ (w b₀).hom →
    ∀ {a' b' : P} (ha : a' = a₀) (hb : b' = b₀)
      {x y m' : M} (hx : x = p a') (hy : y = p b') (hm : m' = m)
      {u v : U.toSchPseudofunctor.obj V} (hu : u.fst = q a') (hv : v.fst = q b')
      (l' : y ⟶ m') (f' : u ⟶ v),
      l' = eqToHom (hy.trans (congrArg p hb)) ≫ l ≫ eqToHom hm.symm →
      f'.fst ≫ eqToHom hv = eqToHom hu ≫ eqToHom (congrArg q ha) ≫
        f ≫ eqToHom (congrArg q hb.symm) →
    ∀ (σ : yoneda.obj T ⟶ L x) (τ : yoneda.obj T ⟶ L y),
      pt u ≫ (familyHom (T := T) (comp a' x u hx hu).hom).left.hom = σ →
      pt v ≫ (familyHom (T := T) (comp b' y v hy hv).hom).left.hom = τ →
      ∃ t' : F.obj y ≅ F.obj x,
        (∀ h : R.obj m' = R.obj x,
          t'.hom = F.map l' ≫ ψ.hom.app m' ≫ eqToHom h ≫ ψ.inv.app x) ∧
        σ ≫ (familyHom (T := T) (d.map t'.inv)).left.hom = τ := by
  intro V U pt r p q F R ψ d w L comp a₀ b₀ m l f t ht hw a' b' ha hb x y m' hx hy hm
    u v hu hv l' f' hl hf σ τ hσ hτ
  obtain ⟨t', ht', hw'⟩ := classifierTransport_congr p q F R ψ d r w l f t ht hw ha hb
    hx hy hm hu hv l' f'.fst hl hf
  exact ⟨t', ht', mixedSectionTransport g q₃ b c e T f' (comp a' x u hx hu)
    (comp b' y v hy hv) _ σ τ hσ hτ hw'⟩

end HodgeAtoms.Stack

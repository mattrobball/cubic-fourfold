module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# The pullback of a line family of maps to a bundle, at a test point
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- **The pullback of a line family at a test point.** `H : D ⟶ T` is a map over `W`, where the arrows of
test points of `T` near `z` are determined by their images in `W`, the values `val` of linear coordinates
and a parameter `tT`, and those of `D` by their images in `C` and a parameter `tD`. On a chart `u` of `W`
the values of `H` are `(1 - t) v₀ + t v₁`. If `h : Ct ⟶ Vt` is the map of schemes with the same description
and `ρ : z.base ⟶ Vt` is the map given by `z`, then the fibre product of `h` and `ρ` is the pullback of `H`
to `z`. -/
theorem exists_terminal_arrow_of_line_family {D T C W : StackInGroupoids.{u}}
    (H : StackInGroupoids.Hom D T) (q : StackInGroupoids.Hom D C) (π : StackInGroupoids.Hom T W)
    (ζ : StackInGroupoids.Hom C W)
    -- `H` is a map over `W`
    (L : ∀ d : D.toSchPseudofunctor.CoGrothendieck,
      (map π).obj ((map H).obj d) ⟶ (map ζ).obj ((map q).obj d))
    (L_iso : ∀ d, IsIso (L d)) (L_base : ∀ d, (L d).base = 𝟙 d.base)
    (L_nat : ∀ {d' d : D.toSchPseudofunctor.CoGrothendieck} (f : d' ⟶ d),
      (map π).map ((map H).map f) ≫ L d = L d' ≫ (map ζ).map ((map q).map f))
    -- the test points of `D`
    (tD : ∀ d : D.toSchPseudofunctor.CoGrothendieck, Γ(d.base, ⊤))
    (tD_map : ∀ {d' d : D.toSchPseudofunctor.CoGrothendieck} (f : d' ⟶ d),
      tD d' = (Scheme.Hom.appTop f.base) (tD d))
    (tD_arrow : ∀ {d' d : D.toSchPseudofunctor.CoGrothendieck} (β : (map q).obj d' ⟶ (map q).obj d),
      tD d' = (Scheme.Hom.appTop (show d'.base ⟶ d.base from β.base)) (tD d) →
      ∃! f : d' ⟶ d, (map q).map f = β)
    (tD_obj : ∀ (y : C.toSchPseudofunctor.CoGrothendieck) (t : Γ(y.base, ⊤)),
      ∃ (x : D.toSchPseudofunctor.obj ⟨op y.base⟩) (i : (map q).obj ⟨y.base, x⟩ ⟶ y),
        i.base = 𝟙 y.base ∧ tD (⟨y.base, x⟩ : D.toSchPseudofunctor.CoGrothendieck) = t)
    -- the chart
    {u : W.toSchPseudofunctor.CoGrothendieck} {y : C.toSchPseudofunctor.CoGrothendieck}
    (m : (map ζ).obj y ⟶ u) (hm : Nonempty (IsTerminal (CostructuredArrow.mk m)))
    -- the test points of `T`
    (tT : ∀ w : T.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤))
    (tT_map : ∀ {w' w : T.toSchPseudofunctor.CoGrothendieck} (f : w' ⟶ w),
      tT w' = (Scheme.Hom.appTop f.base) (tT w))
    {I : Type*} (val : ∀ (w : T.toSchPseudofunctor.CoGrothendieck) (_ : (map π).obj w ⟶ u),
      I → Γ(w.base, ⊤))
    (val_map : ∀ {w' w : T.toSchPseudofunctor.CoGrothendieck} (f : w' ⟶ w) (a : (map π).obj w ⟶ u),
      val w' ((map π).map f ≫ a) = (Scheme.Hom.appTop f.base) ∘ val w a)
    (z : T.toSchPseudofunctor.CoGrothendieck) (k : (map π).obj z ⟶ u)
    (T_arrow : ∀ {w : T.toSchPseudofunctor.CoGrothendieck} (δ : (map π).obj w ⟶ (map π).obj z),
      val w (δ ≫ k) = (Scheme.Hom.appTop (show w.base ⟶ z.base from δ.base)) ∘ val z k →
      tT w = (Scheme.Hom.appTop (show w.base ⟶ z.base from δ.base)) (tT z) →
      ∃! f : w ⟶ z, (map π).map f = δ)
    -- the values of `H`
    (hHt : ∀ d, tT ((map H).obj d) = tD d) (v₀ v₁ : I → Γ(y.base, ⊤))
    (hHval : ∀ (d : D.toSchPseudofunctor.CoGrothendieck) (ε : (map q).obj d ⟶ y),
      val ((map H).obj d) (L d ≫ (map ζ).map ε ≫ m) =
        (1 - tD d) • ((Scheme.Hom.appTop (show d.base ⟶ y.base from ε.base)) ∘ v₀) +
          tD d • ((Scheme.Hom.appTop (show d.base ⟶ y.base from ε.base)) ∘ v₁))
    -- the schemes
    {Ct Vt : Scheme.{u}} (fC : Ct ⟶ y.base) (tC : Γ(Ct, ⊤))
    (univC : ∀ {S : Scheme.{u}} (g : S ⟶ y.base) (t : Γ(S, ⊤)),
      ∃! k : S ⟶ Ct, k ≫ fC = g ∧ k.appTop tC = t)
    (bV : Vt ⟶ u.base) (cV : ∀ {S : Scheme.{u}}, (S ⟶ Vt) → I → Γ(S, ⊤)) (tV : Γ(Vt, ⊤))
    (cV_comp : ∀ {S S' : Scheme.{u}} (f : S' ⟶ S) (g : S ⟶ Vt), cV (f ≫ g) = f.appTop ∘ cV g)
    (extV : ∀ {S : Scheme.{u}} (g g' : S ⟶ Vt), g ≫ bV = g' ≫ bV → cV g = cV g' →
      g.appTop tV = g'.appTop tV → g = g')
    (h : Ct ⟶ Vt) (ht : h.appTop tV = tC) (hb : h ≫ bV = fC ≫ m.base)
    (hc : cV h = (1 - tC) • (fC.appTop ∘ v₀) + tC • (fC.appTop ∘ v₁))
    (ρ : z.base ⟶ Vt) (hρt : ρ.appTop tV = tT z) (hρb : ρ ≫ bV = k.base) (hρc : cV ρ = val z k)
    {P : Scheme.{u}} {gP : P ⟶ Ct} {hP : P ⟶ z.base} (hpb : IsPullback gP hP h ρ) :
    ∃ (d : D.toSchPseudofunctor.obj ⟨op P⟩)
      (c : (map H).obj (⟨P, d⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ z),
      c.base = hP ∧ Nonempty (IsTerminal (CostructuredArrow.mk c)) := by
  have app_comp : ∀ {S S' S'' : Scheme.{u}} (f : S'' ⟶ S') (g : S' ⟶ S) (t : Γ(S, ⊤)),
      (f ≫ g).appTop t = f.appTop (g.appTop t) := by
    intro S S' S'' f g t
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hm' := (terminal_arrow_iff m).1 hm
  -- the values of the map of schemes at a point of `Ct`
  have hcomb : ∀ {S : Scheme.{u}} (g : S ⟶ Ct), cV (g ≫ h) =
      (1 - g.appTop tC) • ((g ≫ fC).appTop ∘ v₀) + g.appTop tC • ((g ≫ fC).appTop ∘ v₁) := by
    intro S g
    rw [cV_comp, hc]
    funext i
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      map_sub, map_one, app_comp]
  -- the object
  let yP : C.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber (gP ≫ fC)
  let μ : yP ⟶ y := Pseudofunctor.CoGrothendieck.cartesianLift y.fiber (gP ≫ fC)
  obtain ⟨x, i, hi, hx⟩ := tD_obj yP (gP.appTop tC)
  let d : D.toSchPseudofunctor.CoGrothendieck := ⟨P, x⟩
  have hx' : tD d = gP.appTop tC := hx
  let ε : (map q).obj d ⟶ y := i ≫ μ
  have hε : (show P ⟶ y.base from ε.base) = gP ≫ fC :=
    (congrArg (· ≫ (gP ≫ fC)) hi).trans (Category.id_comp _)
  -- the arrow to `z`
  let l : (map π).obj ((map H).obj d) ⟶ u := L d ≫ (map ζ).map ε ≫ m
  have hlb : ∀ (d' : D.toSchPseudofunctor.CoGrothendieck) (ε' : (map q).obj d' ⟶ y),
      (show d'.base ⟶ u.base from (L d' ≫ (map ζ).map ε' ≫ m).base) =
        (show d'.base ⟶ y.base from ε'.base) ≫ m.base := by
    intro d' ε'
    exact (congrArg (· ≫ ((show d'.base ⟶ y.base from ε'.base) ≫ m.base)) (L_base d')).trans
      (Category.id_comp _)
  have hbase : hP ≫ k.base = (show P ⟶ u.base from l.base) := by
    refine Eq.trans ?_ (hlb d ε).symm
    rw [hε, ← hρb, ← Category.assoc, ← hpb.w, Category.assoc, hb, Category.assoc]
  obtain ⟨δ, hδb, hδ⟩ := StackBigFlatSite.factor_over W.toSchPseudofunctor W.isGroupoid
    (W := (map π).obj ((map H).obj d)) (Y := (map π).obj z) l k hP hbase
  obtain ⟨c, hcδ, -⟩ := T_arrow (w := (map H).obj d) δ (by
      rw [hδ]
      refine (hHval d ε).trans ?_
      rw [hx', hε, ← hcomb, hpb.w, cV_comp, hρc]
      exact congrArg (fun f : P ⟶ z.base => f.appTop ∘ val z k) hδb.symm) (by
      rw [hHt, hx', ← ht, ← app_comp, hpb.w, app_comp, hρt]
      exact congrArg (fun f : P ⟶ z.base => f.appTop (tT z)) hδb.symm)
  have hcb : (show P ⟶ z.base from c.base) = hP := (congrArg (fun f => f.base) hcδ).trans hδb
  refine ⟨x, c, hcb, (terminal_arrow_iff (ν := H) c).2 fun d' γ => ?_⟩
  -- the arrow to `y`
  have hiso := L_iso d'
  have hcancel : ∀ ε₁ ε₂ : (map q).obj d' ⟶ y,
      L d' ≫ (map ζ).map ε₁ ≫ m = L d' ≫ (map ζ).map ε₂ ≫ m → ε₁ = ε₂ := by
    intro ε₁ ε₂ H'
    exact (hm' _ _).unique ((cancel_epi (L d')).1 H') rfl
  obtain ⟨ε', hε', -⟩ := hm' ((map q).obj d') (inv (L d') ≫ (map π).map γ ≫ k)
  have hε'l : L d' ≫ (map ζ).map ε' ≫ m = (map π).map γ ≫ k :=
    (congrArg (L d' ≫ ·) hε').trans (IsIso.hom_inv_id_assoc _ _)
  let εb : d'.base ⟶ y.base := ε'.base
  let γb : d'.base ⟶ z.base := γ.base
  obtain ⟨g', ⟨hg'f, hg't⟩, -⟩ := univC εb (tD d')
  have hsq : g' ≫ h = γb ≫ ρ := by
    refine extV _ _ ?_ ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, hg'f, Category.assoc, hρb]
      exact (hlb d' ε').symm.trans (congrArg (fun f => f.base) hε'l)
    · rw [hcomb, hg'f, hg't, cV_comp, hρc]
      refine (hHval d' ε').symm.trans ?_
      rw [hε'l]
      exact val_map γ k
    · rw [app_comp, ht, hg't, app_comp, hρt, ← hHt]
      exact tT_map γ
  let j : d'.base ⟶ P := hpb.lift g' γb hsq
  have hjg : j ≫ gP = g' := hpb.lift_fst _ _ _
  have hjh : j ≫ hP = γb := hpb.lift_snd _ _ _
  obtain ⟨δ₁, hδ₁b, hδ₁⟩ := StackBigFlatSite.factor_over C.toSchPseudofunctor C.isGroupoid
    (W := (map q).obj d') (Y := (map q).obj d) ε' ε j (by
      refine (congrArg (j ≫ ·) hε).trans ?_
      rw [← Category.assoc, hjg]
      exact hg'f)
  obtain ⟨δ', hδ', -⟩ := tD_arrow (d' := d') (d := d) δ₁ (by
    have h1 : (show d'.base ⟶ d.base from δ₁.base) = j := hδ₁b
    rw [h1, hx', ← app_comp, hjg, hg't])
  have hδ'b : δ'.base = j := (congrArg (fun f => f.base) hδ').trans hδ₁b
  -- composites with `k`
  have hcomp : ∀ δ'' : d' ⟶ d, (map π).map ((map H).map δ'' ≫ c) ≫ k =
      L d' ≫ (map ζ).map ((map q).map δ'' ≫ ε) ≫ m := by
    intro δ''
    have h₁ : (map π).map ((map H).map δ'' ≫ c) ≫ k = (map π).map ((map H).map δ'') ≫ l := by
      rw [(map π).map_comp, Category.assoc, hcδ, hδ]
    refine h₁.trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (map ζ).map ε ≫ m) (L_nat δ'')).trans ?_
    rw [Category.assoc, ← Category.assoc ((map ζ).map _), ← (map ζ).map_comp]
  have T_faithful : ∀ {w : T.toSchPseudofunctor.CoGrothendieck} (f f' : w ⟶ z),
      (map π).map f = (map π).map f' → f = f' := by
    intro w f f' H'
    exact (T_arrow ((map π).map f') (val_map f' k) (tT_map f')).unique H' rfl
  refine ⟨δ', T_faithful _ _ (eq_of_comp_eq_of_base_eq W.toSchPseudofunctor W.isGroupoid _ _ k ?_ ?_),
    fun δ'' H' => ?_⟩
  · refine Eq.trans ?_ hjh
    exact congrArg₂ (fun (f : d'.base ⟶ P) (g : P ⟶ z.base) => f ≫ g) hδ'b hcb
  · refine (hcomp δ').trans ?_
    rw [hδ', hδ₁, hε'l]
  · have h1 : (map q).map δ'' ≫ ε = ε' :=
      hcancel _ _ ((hcomp δ'').symm.trans ((congrArg (fun f => (map π).map f ≫ k) H').trans hε'l.symm))
    let b'' : d'.base ⟶ P := δ''.base
    have hb'' : b'' = j := by
      refine hpb.hom_ext ?_ ?_
      · rw [hjg]
        refine (univC εb (tD d')).unique ⟨?_, ?_⟩ ⟨hg'f, hg't⟩
        · rw [Category.assoc, ← hε]
          exact congrArg (fun f => f.base) h1
        · rw [app_comp, ← hx']
          exact (tD_map δ'').symm
      · rw [hjh, ← hcb]
        exact congrArg (fun f => f.base) H'
    have h2 : (map q).map δ'' = (map q).map δ' := by
      refine eq_of_comp_eq_of_base_eq C.toSchPseudofunctor C.isGroupoid _ _ ε ?_ ?_
      · exact hb''.trans hδ'b.symm
      · rw [h1, hδ', hδ₁]
    exact (tD_arrow (d' := d') (d := d) ((map q).map δ') (tD_map δ')).unique h2 rfl

end HodgeAtoms.Stack

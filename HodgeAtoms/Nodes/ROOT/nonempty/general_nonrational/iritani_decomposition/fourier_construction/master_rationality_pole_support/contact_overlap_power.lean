module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_power_scalar
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_overlap_power {Y Q : StackInGroupoids.{0}} (u : StackInGroupoids.Hom Y Q)
    (L : StackFiniteLocallyFreeModule Q) (hL : ∀ y t, (L.pullback y).rank t = 1)
    {K : Type} [Field K] (x : Y.toSchPseudofunctor.obj ⟨op (pt K)⟩)
    {E : Type} [Field E] (z : Q.toSchPseudofunctor.obj ⟨op (pt E)⟩) :
    let y := (M u).obj ⟨pt K,x⟩
    let w : Q.toSchPseudofunctor.CoGrothendieck := ⟨pt E,z⟩
    ∀ (f g : w ⟶ y), f.base = g.base →
    let x' := (Y.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj x
    let y' := (M u).obj ⟨pt E,x'⟩
    (∀ t : y' ⟶ y', t.base = 𝟙 _ → ∃ (r : E) (k : ℕ), k ≠ 0 ∧ r ^ k = 1 ∧
      ∀ v, L.carrier.val.map t.op v = specSectionScalar (Q := Q) y'.fiber r • v) →
    ∀ (m : ℕ) (b : (stackLineNatPow L m).carrier.val.obj (op y)),
      ∃ (r : E) (k : ℕ), k ≠ 0 ∧ r ^ k = 1 ∧
        (stackLineNatPow L m).carrier.val.map g.op b =
          specSectionScalar (Q := Q) z r • (stackLineNatPow L m).carrier.val.map f.op b := by
  intro y w f g hfg x' y' h m b
  let a : y' ⟶ y := (M u).map ⟨f.base,𝟙 _⟩
  obtain ⟨d,hd,ed⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid f a (𝟙 (pt E)) (Category.id_comp _)
  obtain ⟨d',hd',ed'⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid g a (𝟙 (pt E))
    ((Category.id_comp _).trans hfg)
  obtain ⟨t,ht,et⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid
    (𝟙 y') d (𝟙 (pt E)) (by rw [hd]; exact Category.id_comp (𝟙 (pt E)))
  have htd : d ≫ t = 𝟙 w := by
    obtain ⟨l,_,el⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid
      (𝟙 w) t (𝟙 (pt E)) (by rw [ht]; exact Category.id_comp (𝟙 (pt E)))
    have eld : l = d := by
      calc l = l ≫ (t ≫ d) := by rw [et, Category.comp_id]
           _ = d := by rw [← Category.assoc, el, Category.id_comp]
    exact eld ▸ el
  obtain ⟨r,k,hk,hr,hs⟩ := h (t ≫ d') (by
    change t.base ≫ d'.base = _
    rw [ht, hd']; exact Category.id_comp (𝟙 (pt E)))
  have hn : r ≠ 0 := by
    intro hz
    rw [hz, zero_pow hk] at hr
    exact zero_ne_one hr
  refine ⟨r ^ m,k,hk,by rw [← pow_mul, Nat.mul_comm, pow_mul, hr, one_pow],?_⟩
  let P := stackLineNatPow L m
  have hd0 : d.base = Spec.map (CommRingCat.ofHom (RingHom.id E)) :=
    hd.trans (Spec.map_id _).symm
  have hv := contact_power_scalar L hL y'.fiber (t ≫ d')
    (by change t.base ≫ d'.base = _; rw [ht, hd']; exact Category.id_comp (𝟙 (pt E))) r hn hs m (P.carrier.val.map a.op b)
  have hg : d ≫ (t ≫ d') ≫ a = g := by rw [← Category.assoc, ← Category.assoc, htd, Category.id_comp, ed']
  rw [← hg, ← ed, ← specSectionScalar_map_comp P d ((t ≫ d') ≫ a),
    ← specSectionScalar_map_comp P (t ≫ d') a, ← specSectionScalar_map_comp P d a]
  exact (congrArg (fun v : P.carrier.val.obj (op y') => P.carrier.val.map d.op v) hv).trans
    (specSectionScalar_map P d (RingHom.id E) hd0 _ _)

end HodgeAtoms.Stack

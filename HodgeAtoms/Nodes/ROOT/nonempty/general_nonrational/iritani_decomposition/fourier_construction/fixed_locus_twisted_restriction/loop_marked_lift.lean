module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful.two_cell
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Lift a marked loop through the classifier by pairing it with the identity on the ground scheme. -/
theorem bigJFixed_loop_marked_lift {F : SchPseudofunctor.{0}}
    {B₀ C : StackInGroupoids.{0}} {n : ℕ} {q : StackInGroupoids.Hom C B₀}
    {s : StackInGroupoids.Hom B₀ (schemeStack (Spec (.of ℂ)))}
    (μ : CurveStackModel n q s) (η : F ⟶ St B₀) (e : η ≫ μ.b ≅ η ≫ μ.b) :
    ∃ ε : η ≅ η, ∀ a (x : F.obj a),
      (μ.b.app a).toFunctor.map ((ε.hom.as.app a).toNatTrans.app x) =
        (e.hom.as.app a).toNatTrans.app x := by
  let G := St B₀
  let H := markedCurveStack.{0} n
  let L := μ.b
  let P := fun a => (L.app a).toFunctor.prod' (s.app a).toFunctor
  have hP (a) : (P a).IsEquivalence := μ.base_equiv a
  have hL (a) : (L.app a).toFunctor.Faithful := by
    constructor
    intro x y f g h
    apply (P a).map_injective
    exact Prod.ext h (Discrete.hom_eq)
  have hinv (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : F.obj a) : (e.hom.as.app a).toNatTrans.app x ≫
      (e.inv.as.app a).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun t => (t.as.app a).toNatTrans.app x) e.hom_inv_id
  have hinv' (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : F.obj a) : (e.inv.as.app a).toNatTrans.app x ≫
      (e.hom.as.app a).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun t => (t.as.app a).toNatTrans.app x) e.inv_hom_id
  let k (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : F.obj a) : (η.app a).toFunctor.obj x ≅ (η.app a).toFunctor.obj x :=
    (P a).preimageIso ((Iso.mk ((e.hom.as.app a).toNatTrans.app x) ((e.inv.as.app a).toNatTrans.app x)
      (hinv a x) (hinv' a x)).prod (Iso.refl _))
  have hk (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : F.obj a) : (L.app a).toFunctor.map (k a x).hom =
      (e.hom.as.app a).toNatTrans.app x := by
    unfold k
    exact congrArg Prod.fst ((P a).map_preimage _)
  let m (a : LocallyDiscrete Scheme.{0}ᵒᵖ) : η.app a ≅ η.app a := Cat.Hom.isoMk (NatIso.ofComponents (k a) (by
    intro x y f
    apply (L.app a).toFunctor.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hk, hk]
    exact (e.hom.as.app a).toNatTrans.naturality f))
  have hm (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : F.obj a) : (L.app a).toFunctor.map ((m a).hom.toNatTrans.app x) =
      (e.hom.as.app a).toNatTrans.app x := hk a x
  refine ⟨Pseudofunctor.StrongTrans.isoMk m ?_, fun a x => hk a x⟩
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  apply (L.app b).toFunctor.map_injective
  have hnat := congrArg (fun t : Cat.Hom₂ _ _ => t.toNatTrans.app x) (e.hom.as.naturality f)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    CategoryTheory.Functor.map_comp]
  rw [hm b ((F.map f).toFunctor.obj x)]
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app] at hnat
  have hΩ : (L.app b).toFunctor.map ((G.map f).toFunctor.map ((m a).hom.toNatTrans.app x)) ≫
      (L.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) =
      (L.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
        (H.map f).toFunctor.map ((e.hom.as.app a).toNatTrans.app x) := by
    have h := ((L.naturality f).hom.toNatTrans).naturality ((m a).hom.toNatTrans.app x)
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map, hm a x] at h
    exact h
  have : IsIso ((L.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x)) :=
    ⟨(L.naturality f).inv.toNatTrans.app _,
      Cat.Hom.hom_inv_id_toNatTrans_app (L.naturality f) _,
      Cat.Hom.inv_hom_id_toNatTrans_app (L.naturality f) _⟩
  apply (cancel_mono ((L.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x))).mp
  simp only [Category.assoc] at hnat ⊢
  rw [hΩ]
  exact (Category.assoc _ _ _).trans (hnat.trans (Category.assoc _ _ _))
end HodgeAtoms.Stack

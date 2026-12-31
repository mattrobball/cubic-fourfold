module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_torsor_aut
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.twist_normal
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- For a point of a fibre product over the rank-one torus classifying stack, a natural unit and an automorphism of the gluing target, there is an orbit indexed by units over all schemes above that point. It keeps the pulled-back second component and the induced unit values are natural. At one the value is the original value, and some unit gives the value at the modified gluing. -/
theorem gluing_orbit_natural (hT : IsSplitTorusOver T)
    {X Z : SchPseudofunctor.{0}} [∀ U, IsGroupoid (X.obj U)] [∀ U, IsGroupoid (Z.obj U)]
    (f : X ⟶ (quotientStackOver (T).X (Over.mk (𝟙 S))).X.toSchPseudofunctor) (g : Z ⟶ (quotientStackOver (T).X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
    (z : ∀ U : Scheme.{0}, Fiber.{1, 0} f g (op U) → Γ(U, ⊤)ˣ)
    (hz : ∀ (U : Scheme.{0}) {x y : Fiber.{1, 0} f g (op U)}, (x ⟶ y) → z U x = z U y)
    (hk : ∀ {V U : Scheme.{0}} (k : V ⟶ U) (x : Fiber.{1, 0} f g (op U)),
        z V ((map.{1, 0} f g k.op).obj x) = Units.map k.appTop.hom.toMonoidHom (z U x))
    (U : Scheme.{0}) (x : Fiber.{1, 0} f g (op U))
    (e : (g.app _).toFunctor.obj x.snd ≅ (g.app _).toFunctor.obj x.snd) :
    ∃ r : ∀ V : Scheme.{0}, (V ⟶ U) → Γ(V, ⊤)ˣ → Fiber.{1, 0} f g (op V),
      (∀ V b u, (r V b u).snd = (Z.map b.op.toLoc).toFunctor.obj x.snd) ∧
      (∀ {W V : Scheme.{0}} (k : W ⟶ V) (b : V ⟶ U) (u : Γ(V, ⊤)ˣ),
        z W (r W (k ≫ b) (Units.map k.appTop.hom.toMonoidHom u)) =
          Units.map k.appTop.hom.toMonoidHom (z V (r V b u))) ∧
      z U (r U (𝟙 U) 1) = z U x ∧
      ∃ t, z U (r U (𝟙 U) t) = z U ⟨x.fst, x.snd, x.iso ≪≫ e⟩ := by
  obtain ⟨s, h1, -, hn, hp, hu⟩ := exists_torusTorsor_autScaling hT
  let P := TauCeti.Stack.twoFiberProduct.{1, 0} f g
  let tr (V : Scheme.{0}) (x : Fiber.{1, 0} f g (op V)) (u : Γ(V, ⊤)ˣ) :
      Fiber.{1, 0} f g (op V) :=
    ⟨x.fst, x.snd, x.iso ≪≫ s V u ((g.app _).toFunctor.obj x.snd)⟩
  have ht (V : Scheme.{0}) {x y : Fiber.{1, 0} f g (op V)} (a : x ⟶ y) (u : Γ(V, ⊤)ˣ) :
      z V (tr V x u) = z V (tr V y u) := by
    apply hz
    refine ⟨a.fst, a.snd, ?_⟩
    simp only [tr, Iso.trans_hom, ← Category.assoc, a.w]
    rw [Category.assoc, hn, Category.assoc]
  have htmap {V W : Scheme.{0}} (k : W ⟶ V) (x : Fiber.{1, 0} f g (op V)) (u : Γ(V, ⊤)ˣ) :
      (map.{1, 0} f g k.op).obj (tr V x u) =
        tr W ((map.{1, 0} f g k.op).obj x) (Units.map k.appTop.hom.toMonoidHom u) := by
    refine congrArg (fun t => (⟨_, _, t⟩ : Fiber.{1, 0} f g (op W))) (Iso.ext ?_)
    simp only [mapIso_hom, tr, Iso.trans_hom, Functor.map_comp, hp, Category.assoc]
    erw [← hn W _ ((g.naturality k.op.toLoc).inv.toNatTrans.app x.snd)]
    simp only [map_obj_iso, mapIso_hom, Category.assoc]
    rfl
  let r (V : Scheme.{0}) (b : V ⟶ U) (u : Γ(V, ⊤)ˣ) :=
    tr V ((map.{1, 0} f g b.op).obj x) u
  have hr (u : Γ(U, ⊤)ˣ) : z U (r U (𝟙 U) u) = z U (tr U x u) :=
    ht U ((P.mapId ⟨op U⟩).hom.toNatTrans.app x) u
  refine ⟨r, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro W V k b u
    unfold r
    erw [← hk, htmap k]
    exact ht W ((P.mapComp b.op.toLoc k.op.toLoc).hom.toNatTrans.app x) _
  · rw [hr]
    apply congrArg (z U)
    have hs : s U 1 ((g.app _).toFunctor.obj x.snd) = Iso.refl _ := Iso.ext (h1 U _)
    simp only [tr, hs, Iso.trans_refl]
  · obtain ⟨t, ht', -⟩ := hu U _ e.hom
    refine ⟨t, ?_⟩
    rw [hr]
    unfold tr
    rw [show s U t _ = e from Iso.ext ht']

end HodgeAtoms.Stack

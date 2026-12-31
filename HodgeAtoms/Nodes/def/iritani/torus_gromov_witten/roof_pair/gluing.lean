module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_torsor_aut
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.twist_normal
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.gluing_units
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.fixed_pair
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- An automorphism with a unique pair of scalars defines two natural units. -/
theorem gluing_unitPair_natural {H K : SchPseudofunctor.{0}}
    (scale : ∀ (U : Scheme.{0}), (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ) → ∀ P : H.obj ⟨op U⟩, P ≅ P)
    (nat : ∀ (U : Scheme.{0}) (u : (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ)) {P Q : H.obj ⟨op U⟩} (f : P ⟶ Q),
      f ≫ (scale U u Q).hom = (scale U u P).hom ≫ f)
    (pull : ∀ {U' U : Scheme.{0}} (k : U' ⟶ U) (u : (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ)) (P : H.obj ⟨op U⟩),
      (H.map k.op.toLoc).toFunctor.map (scale U u P).hom =
        (scale U' ((Units.map k.appTop.hom.toMonoidHom u.1, Units.map k.appTop.hom.toMonoidHom u.2))
          ((H.map k.op.toLoc).toFunctor.obj P)).hom)
    (uniq : ∀ (U : Scheme.{0}) (P : H.obj ⟨op U⟩) (φ : P ⟶ P),
      ∃! u : (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ), (scale U u P).hom = φ)
    [∀ U, IsGroupoid (H.obj U)] (F : K ⟶ H) (α : F ≅ F) :
    ∃ g : ∀ U : Scheme.{0}, K.obj ⟨op U⟩ → (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ),
      (∀ (U : Scheme.{0}) {x y : K.obj ⟨op U⟩}, (x ⟶ y) → g U x = g U y) ∧
      (∀ {V U : Scheme.{0}} (k : V ⟶ U) (x : K.obj ⟨op U⟩),
        g V ((K.map k.op.toLoc).toFunctor.obj x) = (Units.map k.appTop.hom.toMonoidHom (g U x).1, Units.map k.appTop.hom.toMonoidHom (g U x).2)) ∧
      ∀ (U : Scheme.{0}) (x : K.obj ⟨op U⟩),
        (scale U (g U x) ((F.app ⟨op U⟩).toFunctor.obj x)).hom =
          (α.hom.as.app ⟨op U⟩).toNatTrans.app x := by
  have hex (U : Scheme.{0}) (x : K.obj ⟨op U⟩) :=
    uniq U ((F.app ⟨op U⟩).toFunctor.obj x) ((α.hom.as.app ⟨op U⟩).toNatTrans.app x)
  let g := fun U x => (hex U x).exists.choose
  have hg := fun U x => (hex U x).exists.choose_spec
  refine ⟨g, ?_, ?_, hg⟩
  · intro U x y f
    refine (hex U y).unique ?_ (hg U y)
    let t := (F.app ⟨op U⟩).toFunctor.map f
    let : Groupoid (H.obj ⟨op U⟩) := Groupoid.ofIsGroupoid
    apply (cancel_epi t).mp
    rw [nat, hg]
    exact ((α.hom.as.app ⟨op U⟩).toNatTrans.naturality f).symm
  · intro V U k x
    let y := (K.map k.op.toLoc).toFunctor.obj x
    refine (hex V y).unique (hg V y) ?_
    let t := (F.naturality k.op.toLoc).hom.toNatTrans.app x
    let : Groupoid (H.obj ⟨op V⟩) := Groupoid.ofIsGroupoid
    apply (cancel_mono t).mp
    erw [← nat, ← pull k (g U x) ((F.app ⟨op U⟩).toFunctor.obj x), hg U x]
    have h := congrArg (fun m => m.toNatTrans.app x) (α.hom.as.naturality k.op.toLoc)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
    exact h.symm

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- An endomorphism preserving both projections over the rank-two classifying
stack is an equivalence if natural units are constant on one-parameter gluing orbits. -/
theorem isEquivalence_of_gluing_field_pair (hT : IsSplitTorusOver T₂)
    {X Z : SchPseudofunctor.{0}} [∀ U, IsGroupoid (X.obj U)] [∀ U, IsGroupoid (Z.obj U)]
    (f : X ⟶ (quotientStackOver (T₂).X (Over.mk (𝟙 S))).X.toSchPseudofunctor) (g : Z ⟶ (quotientStackOver (T₂).X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
    (τ : TauCeti.Stack.twoFiberProduct.{1, 0} f g ⟶ TauCeti.Stack.twoFiberProduct.{1, 0} f g)
    (i : τ ≫ fst.{1, 0} f g ≅ fst.{1, 0} f g)
    (j : τ ≫ snd.{1, 0} f g ≅ snd.{1, 0} f g)
    (field : ∀ z : ∀ U : Scheme.{0}, Fiber.{1, 0} f g (op U) → Γ(U, ⊤)ˣ,
      (∀ (U : Scheme.{0}) {x y : Fiber.{1, 0} f g (op U)}, (x ⟶ y) → z U x = z U y) →
      (∀ {V U : Scheme.{0}} (k : V ⟶ U) (x : Fiber.{1, 0} f g (op U)),
        z V ((map.{1, 0} f g k.op).obj x) = Units.map k.appTop.hom.toMonoidHom (z U x)) →
      ∀ (K : Type) [Field K],
        let B := Spec (CommRingCat.of K)
        ∀ (x : Fiber.{1, 0} f g (op B))
          (r : ∀ V : Scheme.{0}, (V ⟶ B) → Γ(V, ⊤)ˣ → Fiber.{1, 0} f g (op V)),
          (∀ V b u, (r V b u).snd = (Z.map b.op.toLoc).toFunctor.obj x.snd) →
          (∀ {W V : Scheme.{0}} (k : W ⟶ V) (b : V ⟶ B) (u : Γ(V, ⊤)ˣ),
            z W (r W (k ≫ b) (Units.map k.appTop.hom.toMonoidHom u)) =
              Units.map k.appTop.hom.toMonoidHom (z V (r V b u))) →
          ∀ t, z B (r B (𝟙 B) t) = z B (r B (𝟙 B) 1))
    (U : Scheme.{0}) : (τ.app ⟨op U⟩).toFunctor.IsEquivalence := by
  obtain ⟨α, ⟨e⟩⟩ := iso_twoFiberProduct_twist f g τ i j
  obtain ⟨s, h1, hm, hn, hp, hu⟩ := exists_torusTorsor_autScalingPair hT
  obtain ⟨z, hz, hk, hc⟩ := gluing_unitPair_natural (H := (quotientStackOver (T₂).X (Over.mk (𝟙 S))).X.toSchPseudofunctor) s hn hp hu (snd.{1, 0} f g ≫ g) α
  let P := TauCeti.Stack.twoFiberProduct.{1, 0} f g
  let tr (V : Scheme.{0}) (x : Fiber.{1, 0} f g (op V)) (u : (Γ(V, ⊤)ˣ × Γ(V, ⊤)ˣ)) :
      Fiber.{1, 0} f g (op V) :=
    ⟨x.fst, x.snd, x.iso ≪≫ s V u ((g.app _).toFunctor.obj x.snd)⟩
  have ht (V : Scheme.{0}) {x y : Fiber.{1, 0} f g (op V)} (a : x ⟶ y) (u : (Γ(V, ⊤)ˣ × Γ(V, ⊤)ˣ)) :
      z V (tr V x u) = z V (tr V y u) := by
    apply hz
    refine ⟨a.fst, a.snd, ?_⟩
    simp only [tr, Iso.trans_hom, ← Category.assoc, a.w]
    rw [Category.assoc, hn, Category.assoc]
  have htmap {V W : Scheme.{0}} (k : W ⟶ V) (x : Fiber.{1, 0} f g (op V)) (u : (Γ(V, ⊤)ˣ × Γ(V, ⊤)ˣ)) :
      (map.{1, 0} f g k.op).obj (tr V x u) =
        tr W ((map.{1, 0} f g k.op).obj x) ((Units.map k.appTop.hom.toMonoidHom u.1, Units.map k.appTop.hom.toMonoidHom u.2)) := by
    refine congrArg (fun t => (⟨_, _, t⟩ : Fiber.{1, 0} f g (op W))) (Iso.ext ?_)
    simp only [mapIso_hom, tr, Iso.trans_hom, Functor.map_comp, hp, Category.assoc]
    erw [← hn W _ ((g.naturality k.op.toLoc).inv.toNatTrans.app x.snd)]
    simp only [map_obj_iso, mapIso_hom, Category.assoc]
    rfl
  let E : (Γ(U, ⊤) × Γ(U, ⊤))ˣ ≃* Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ := MulEquiv.prodUnits
  let ρ (u : (Γ(U, ⊤) × Γ(U, ⊤))ˣ) : (g.app ⟨op U⟩).toFunctor ≅ (g.app ⟨op U⟩).toFunctor :=
    NatIso.ofComponents (fun x => s U (E u) _) (fun a => hn U (E u) _)
  refine @Functor.isEquivalence_of_iso _ _ _ _ _ _ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.symm ⟨op U⟩)) ?_
  refine isEquivalence_of_gluing_units ρ ?_ ?_ (fun x => (E.symm (z U x))⁻¹)
    (fun a => congrArg (fun v => (E.symm v)⁻¹) (hz U a)) ?_ _ ?_ (fun _ => ⟨HEq.rfl, HEq.rfl⟩)
  · unfold ρ
    rw [map_one]
    exact Iso.ext (NatTrans.ext (funext fun x => h1 U _))
  · intro u v
    unfold ρ
    rw [mul_comm, map_mul]
    exact Iso.ext (NatTrans.ext (funext fun x => hm U (E v) (E u) _))
  · intro x
    let r (V : Scheme.{0}) (b : V ⟶ U) (u : (Γ(V, ⊤)ˣ × Γ(V, ⊤)ˣ)) :=
      (z V (tr V ((map.{1, 0} f g b.op).obj x) u))⁻¹
    have h : ∃! u, r U (𝟙 U) u = u := by
      apply existsUnique_fixedUnitPair_of_field_constancy
      · intro V W k b u
        dsimp only [r]
        have hi (a : Γ(V, ⊤)ˣ × Γ(V, ⊤)ˣ) :
            let m := Units.map k.appTop.hom.toMonoidHom
            (m a⁻¹.1, m a⁻¹.2) = (m a.1, m a.2)⁻¹ := by
          exact Prod.ext (map_inv _ a.1) (map_inv _ a.2)
        erw [hi, ← hk, htmap k]
        exact congrArg Inv.inv (ht W ((P.mapComp b.op.toLoc k.op.toLoc).hom.toNatTrans.app x) _)
      · intro K inst b u
        let B := Spec (CommRingCat.of K)
        let y := (map.{1, 0} f g b.op).obj x
        have step (l : ∀ V : Scheme.{0}, (V ⟶ B) → Γ(V, ⊤)ˣ → Γ(V, ⊤)ˣ × Γ(V, ⊤)ˣ)
            (hl : ∀ {W V : Scheme.{0}} (k : W ⟶ V) (a : V ⟶ B) (t : Γ(V, ⊤)ˣ),
              let m := Units.map k.appTop.hom.toMonoidHom
              l W (k ≫ a) (m t) = (m (l V a t).1, m (l V a t).2))
            (t : Γ(B, ⊤)ˣ) :
            z B (tr B y (l B (𝟙 B) t)) = z B (tr B y (l B (𝟙 B) 1)) := by
          let w (V : Scheme.{0}) (a : V ⟶ B) (c : Γ(V, ⊤)ˣ) :=
            tr V ((map.{1, 0} f g a.op).obj y) (l V a c)
          have hw {V W : Scheme.{0}} (k : W ⟶ V) (a : V ⟶ B) (c : Γ(V, ⊤)ˣ) :
              let m := Units.map k.appTop.hom.toMonoidHom
              z W (w W (k ≫ a) (m c)) = (m (z V (w V a c)).1, m (z V (w V a c)).2) := by
            dsimp only [w]
            erw [← hk, htmap k, hl]
            exact ht W ((P.mapComp a.op.toLoc k.op.toLoc).hom.toNatTrans.app y) _
          have he : z B (w B (𝟙 B) t) = z B (w B (𝟙 B) 1) := by
            exact Prod.ext
              (field (fun V v => (z V v).1) (fun V {_ _} a => congrArg Prod.fst (hz V a))
                (fun {_ _} k v => congrArg Prod.fst (hk k v)) K y w (fun _ _ _ => rfl)
                (fun {_ _} k a c => congrArg Prod.fst (hw k a c)) t)
              (field (fun V v => (z V v).2) (fun V {_ _} a => congrArg Prod.snd (hz V a))
                (fun {_ _} k v => congrArg Prod.snd (hk k v)) K y w (fun _ _ _ => rfl)
                (fun {_ _} k a c => congrArg Prod.snd (hw k a c)) t)
          have hi (c) : z B (w B (𝟙 B) c) = z B (tr B y (l B (𝟙 B) c)) :=
            ht B ((P.mapId ⟨op B⟩).hom.toNatTrans.app y) _
          exact (hi t).symm.trans (he.trans (hi 1))
        have hfst := step (fun V a t => (t, Units.map a.appTop.hom.toMonoidHom u.2))
          (by
            intro W V k a t
            apply Prod.ext
            · rfl
            · dsimp only
              rw [Scheme.Hom.comp_appTop]
              apply Units.ext
              rfl) u.1
        have hsnd := step (fun V _ t => (1, t)) (by intros; simp) u.2
        simp at hfst
        exact congrArg Inv.inv (hfst.trans hsnd)
    have hru (u : (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ)) : r U (𝟙 U) u = (z U (tr U x u))⁻¹ :=
      congrArg Inv.inv (ht U ((P.mapId ⟨op U⟩).hom.toNatTrans.app x) u)
    simp only [hru] at h
    obtain ⟨u,hu,un⟩ := h
    refine ⟨E.symm u, ?_, ?_⟩
    · change (E.symm (z U (tr U x (E (E.symm u)))))⁻¹ = E.symm u
      rw [E.apply_symm_apply, ← map_inv, hu]
    · intro v hv
      change (E.symm (z U (tr U x (E v))))⁻¹ = v at hv
      apply E.injective
      rw [E.apply_symm_apply]
      apply un
      simpa only [map_inv, E.apply_symm_apply] using congrArg E hv
  · intro x
    rw [inv_inv]
    refine congrArg (fun t => (⟨x.fst, x.snd, t⟩ : Fiber.{1, 0} f g (op U))) (Iso.ext ?_)
    change x.iso.hom ≫ _ = x.iso.hom ≫ (s U (E (E.symm (z U x))) _).hom
    rw [E.apply_symm_apply]
    exact congrArg (x.iso.hom ≫ ·) (hc U x).symm

end HodgeAtoms.Stack

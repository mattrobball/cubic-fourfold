module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_target_levels
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import Mathlib.Logic.Equiv.Fin.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

open Limits

/-- Pair each of `k` indices with a boolean tag, as a bijection onto `Fin (2 * k)`:
`(i, false)` goes to `i` and `(i, true)` goes to `k + i`. -/
private def finBoolProdEquiv (k : ℕ) : Fin k × Bool ≃ Fin (2 * k) :=
  ((Equiv.prodCongr (Equiv.refl (Fin k)) finTwoEquiv.symm).trans
    (Equiv.prodComm (Fin k) (Fin 2))).trans finProdFinEquiv

section PairLifts

variable {Zb Ub : Type (u + 1)} [Category.{u} Zb] [Category.{u} Ub]

set_option backward.isDefEq.respectTransparency false in
private def pairLifts (aT : Ub ⥤ Zb) (k : ℕ) :
    RelativeCechFibre (𝟭 Zb) (CategoricalPullback.π₁ aT aT ⋙ aT) (Fin k) ⥤
      RelativeCechFibre (𝟭 Zb) aT (Fin k × Bool) where
  obj x :=
    { fst := x.fst
      snd := fun j =>
        match j with
        | (i, false) => (x.snd i).fst
        | (i, true) => (x.snd i).snd
      iso :=
        { hom := fun j =>
            match j with
            | (i, false) => x.iso.hom i
            | (i, true) => x.iso.hom i ≫ (x.snd i).iso.hom
          inv := fun j =>
            match j with
            | (i, false) => x.iso.inv i
            | (i, true) => (x.snd i).iso.inv ≫ x.iso.inv i
          hom_inv_id := by
            funext j
            match j with
            | (i, false) =>
              simpa only [Pi.comp_apply, Pi.id_apply, Functor.pi'_obj, Functor.id_obj] using
                congrFun x.iso.hom_inv_id i
            | (i, true) =>
              dsimp
              simpa only [Category.assoc, Iso.hom_inv_id_assoc, Pi.comp_apply, Pi.id_apply,
                Functor.pi'_obj, Functor.id_obj] using congrFun x.iso.hom_inv_id i
          inv_hom_id := by
            funext j
            match j with
            | (i, false) => exact congrFun x.iso.inv_hom_id i
            | (i, true) =>
              dsimp
              have h := by
                simpa only [Pi.comp_apply, Pi.id_apply, Functor.pi_obj, Functor.comp_obj] using
                  congrFun x.iso.inv_hom_id i
              rw [Category.assoc (x.snd i).iso.inv (x.iso.inv i)
                (x.iso.hom i ≫ (x.snd i).iso.hom)]
              rw [← Category.assoc (x.iso.inv i) (x.iso.hom i) ((x.snd i).iso.hom)]
              rw [h]
              exact (congrArg ((x.snd i).iso.inv ≫ ·) (Category.id_comp _)).trans
                (x.snd i).iso.inv_hom_id } }
  map {x y} φ :=
    { fst := φ.fst
      snd := fun j =>
        match j with
        | (i, false) => (φ.snd i).fst
        | (i, true) => (φ.snd i).snd
      w := by
        funext j
        match j with
        | (i, false) => exact congrFun φ.w i
        | (i, true) =>
          dsimp
          have h := by
            simpa only [Pi.comp_apply, Pi.id_apply, Functor.pi'_map, Functor.id_map,
              Functor.pi_map, Functor.comp_map, CategoricalPullback.π₁_map] using
              congrFun φ.w i
          have hw := (φ.snd i).w
          set_option backward.isDefEq.respectTransparency false in
          set_option backward.isDefEq.respectTransparency.types false in
          rw [← Category.assoc, h, Category.assoc, hw, ← Category.assoc] }
  map_id x := by
    apply CategoricalPullback.hom_ext
    · rfl
    · funext j
      match j with
      | (_, false) => rfl
      | (_, true) => rfl
  map_comp {x y z} φ ψ := by
    apply CategoricalPullback.hom_ext
    · rfl
    · funext j
      match j with
      | (_, false) => rfl
      | (_, true) => rfl

set_option backward.isDefEq.respectTransparency false in
private def unpairLifts (aT : Ub ⥤ Zb) (k : ℕ) :
    RelativeCechFibre (𝟭 Zb) aT (Fin k × Bool) ⥤
      RelativeCechFibre (𝟭 Zb) (CategoricalPullback.π₁ aT aT ⋙ aT) (Fin k) where
  obj y :=
    { fst := y.fst
      snd := fun i =>
        { fst := y.snd (i, false)
          snd := y.snd (i, true)
          iso :=
            { hom := y.iso.inv (i, false) ≫ y.iso.hom (i, true)
              inv := y.iso.inv (i, true) ≫ y.iso.hom (i, false)
              hom_inv_id := by
                have htrue := by
                  simpa only [Pi.comp_apply, Pi.id_apply] using
                    congrFun y.iso.hom_inv_id (i, true)
                have hfalse := by
                  simpa only [Pi.comp_apply, Pi.id_apply] using
                    congrFun y.iso.inv_hom_id (i, false)
                rw [Category.assoc, ← Category.assoc (y.iso.hom (i, true)), htrue,
                  Category.id_comp]
                exact hfalse
              inv_hom_id := by
                have hfalse := by
                  simpa only [Pi.comp_apply, Pi.id_apply] using
                    congrFun y.iso.hom_inv_id (i, false)
                have htrue := by
                  simpa only [Pi.comp_apply, Pi.id_apply] using
                    congrFun y.iso.inv_hom_id (i, true)
                rw [Category.assoc, ← Category.assoc (y.iso.hom (i, false)), hfalse,
                  Category.id_comp]
                exact htrue } }
      iso :=
        { hom := fun i => y.iso.hom (i, false)
          inv := fun i => y.iso.inv (i, false)
          hom_inv_id := funext fun i => congrFun y.iso.hom_inv_id (i, false)
          inv_hom_id := funext fun i => congrFun y.iso.inv_hom_id (i, false) } }
  map {x y} φ :=
    { fst := φ.fst
      snd := fun i =>
        { fst := φ.snd (i, false)
          snd := φ.snd (i, true)
          w := by
            dsimp
            have hfalse := by
              simpa only [Pi.comp_apply, Functor.pi_map, Functor.pi'_map, Functor.id_map] using
                congrFun φ.w' (i, false)
            have htrue := by
              simpa only [Pi.comp_apply, Functor.pi_map, Functor.pi'_map, Functor.id_map] using
                congrFun φ.w (i, true)
            set_option backward.isDefEq.respectTransparency false in
            set_option backward.isDefEq.respectTransparency.types false in
            rw [← Category.assoc, hfalse, Category.assoc, htrue, ← Category.assoc] }
      w := by
        funext i
        exact congrFun φ.w (i, false) }
  map_id x := by
    apply CategoricalPullback.hom_ext
    · rfl
    · funext i
      apply CategoricalPullback.hom_ext
      · rfl
      · rfl
  map_comp {x y z} φ ψ := by
    apply CategoricalPullback.hom_ext
    · rfl
    · funext i
      apply CategoricalPullback.hom_ext
      · rfl
      · rfl

/-- Cancelling the outer atlas isomorphism leaves the second factor of a paired lift. -/
private lemma pairRoundtrip_iso_hom (aT : Ub ⥤ Zb) (k : ℕ)
    (x : RelativeCechFibre (𝟭 Zb) (CategoricalPullback.π₁ aT aT ⋙ aT) (Fin k)) (i : Fin k) :
    x.iso.inv i ≫ x.iso.hom i ≫ (x.snd i).iso.hom = (x.snd i).iso.hom := by
  have h := by
    simpa only [Pi.comp_apply, Pi.id_apply, Functor.pi_obj, Functor.comp_obj] using
      congrFun x.iso.inv_hom_id i
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (x.snd i).iso.hom) h).trans (Category.id_comp _))

/-- The underlying family of lifts is unchanged by unpairing and pairing again. -/
private lemma unpairPair_snd (aT : Ub ⥤ Zb) (k : ℕ)
    (y : RelativeCechFibre (𝟭 Zb) aT (Fin k × Bool)) :
    ((unpairLifts aT k ⋙ pairLifts aT k).obj y).snd = y.snd := by
  funext j
  match j with
  | (_, false) => rfl
  | (_, true) => rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pairing the two factors of each double-cover lift is an equivalence of Čech fibres. -/
private def pairLiftsEquiv (aT : Ub ⥤ Zb) (k : ℕ) :
    RelativeCechFibre (𝟭 Zb) (CategoricalPullback.π₁ aT aT ⋙ aT) (Fin k) ≌
      RelativeCechFibre (𝟭 Zb) aT (Fin k × Bool) where
  functor := pairLifts aT k
  inverse := unpairLifts aT k
  unitIso := NatIso.ofComponents
    (fun x =>
      CategoricalPullback.mkIso (Iso.refl _)
        (CategoryTheory.Pi.isoMk fun i =>
          CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            have hdef : (((pairLifts aT k ⋙ unpairLifts aT k).obj x).snd i).iso.hom =
                x.iso.inv i ≫ x.iso.hom i ≫ (x.snd i).iso.hom := rfl
            exact (congrArg (· ≫ (((pairLifts aT k ⋙ unpairLifts aT k).obj x).snd i).iso.hom)
                (aT.map_id _)).trans
              ((Category.id_comp _).trans (hdef.trans
                ((pairRoundtrip_iso_hom aT k x i).trans
                  ((Category.comp_id _).symm.trans
                    (congrArg ((x.snd i).iso.hom ≫ ·) (aT.map_id _).symm)))))))
        (by
          funext i
          simp only [Pi.comp_apply, Functor.pi'_map, Functor.id_map, Functor.pi_map,
            Functor.comp_map, CategoricalPullback.π₁_map]
          exact (Category.id_comp _).trans
            ((show (((pairLifts aT k ⋙ unpairLifts aT k).obj x).iso.hom) i =
                x.iso.hom i from rfl).trans
              ((Category.comp_id _).symm.trans
                (congrArg (x.iso.hom i ≫ ·) (aT.map_id _).symm)))))
    (fun {x y} φ => by
      apply CategoricalPullback.hom_ext
      · change φ.fst ≫ 𝟙 (((pairLifts aT k ⋙ unpairLifts aT k).obj y).fst) = 𝟙 x.fst ≫ φ.fst
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · funext i
        apply CategoricalPullback.hom_ext
        · change (φ.snd i).fst ≫ 𝟙 (((pairLifts aT k ⋙ unpairLifts aT k).obj y).snd i).fst =
            𝟙 ((x.snd i).fst) ≫ (φ.snd i).fst
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        · change (φ.snd i).snd ≫ 𝟙 (((pairLifts aT k ⋙ unpairLifts aT k).obj y).snd i).snd =
            𝟙 ((x.snd i).snd) ≫ (φ.snd i).snd
          exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun y =>
      CategoricalPullback.mkIso (Iso.refl _)
        (CategoryTheory.Pi.isoMk fun j =>
          match j with
          | (_, false) => Iso.refl _
          | (_, true) => Iso.refl _) (by
        funext j
        match j with
        | (i, false) =>
          exact (Category.id_comp _).trans
            ((Category.comp_id _).symm.trans
              (congrArg (y.iso.hom (i, false) ≫ ·) (aT.map_id _).symm))
        | (i, true) =>
          exact (Category.id_comp _).trans
            (((CategoryTheory.Pi.isoApp y.iso (i, false)).hom_inv_id_assoc
                (y.iso.hom (i, true))).symm.trans
              ((Category.comp_id _).symm.trans
                (congrArg ((y.iso.hom (i, false) ≫ y.iso.inv (i, false) ≫
                  y.iso.hom (i, true)) ≫ ·) (aT.map_id _).symm)))))
    (fun {x y} φ => by
      apply CategoricalPullback.hom_ext
      · change φ.fst ≫ 𝟙 y.fst = 𝟙 (((unpairLifts aT k ⋙ pairLifts aT k).obj x).fst) ≫ φ.fst
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · funext j
        match j with
        | (i, false) =>
          change φ.snd (i, false) ≫ 𝟙 (y.snd (i, false)) =
            𝟙 (x.snd (i, false)) ≫ φ.snd (i, false)
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        | (i, true) =>
          change φ.snd (i, true) ≫ 𝟙 (y.snd (i, true)) =
            𝟙 (x.snd (i, true)) ≫ φ.snd (i, true)
          exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp x := by
    apply CategoricalPullback.hom_ext
    · change 𝟙 x.fst ≫ 𝟙 ((pairLifts aT k).obj x).fst =
        𝟙 ((pairLifts aT k).obj x).fst
      exact Category.id_comp _
    · funext j
      match j with
      | (i, false) =>
        change 𝟙 (((pairLifts aT k).obj x).snd (i, false)) ≫
            𝟙 (((pairLifts aT k).obj x).snd (i, false)) =
          𝟙 (((pairLifts aT k).obj x).snd (i, false))
        exact Category.id_comp _
      | (i, true) =>
        change 𝟙 (((pairLifts aT k).obj x).snd (i, true)) ≫
            𝟙 (((pairLifts aT k).obj x).snd (i, true)) =
          𝟙 (((pairLifts aT k).obj x).snd (i, true))
        exact Category.id_comp _

end PairLifts

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The structure isomorphism of an object of a relative Čech level transported along a base
morphism, componentwise: the pullback of the original structure isomorphism, conjugated by the
naturality isomorphism of the lifting map. -/
private lemma relativeCechLevelMapIsoHom {G H : SchPseudofunctor.{u}} (t : H ⟶ G) (I : Type)
    {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    (x : CategoricalPullback (((𝟙 G ≫ relativeCechPowerDiagonal I G).app X).toFunctor)
      (((relativeCechPowerHom I t).app X).toFunctor)) (j : I) :
    ((((relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 G) t).map f).toFunctor.obj x).iso.hom) j =
      (G.map f).toFunctor.map (x.iso.hom j) ≫ (t.naturality f).inv.toNatTrans.app (x.snd j) := by
  show ((((TauCeti.Stack.twoFiberProduct.{u + 1, u, u, u + 1}
      (𝟙 G ≫ relativeCechPowerDiagonal I G)
      (relativeCechPowerHom I t)).map f).toFunctor.obj x).iso.hom) j
    = (G.map f).toFunctor.map (x.iso.hom j) ≫ (t.naturality f).inv.toNatTrans.app (x.snd j)
  have h : ((((TauCeti.Stack.twoFiberProduct.{u + 1, u, u, u + 1}
      (𝟙 G ≫ relativeCechPowerDiagonal I G)
      (relativeCechPowerHom I t)).map f).toFunctor.obj x).iso.hom) =
      ((𝟙 G ≫ relativeCechPowerDiagonal I G).naturality f.as.toLoc).hom.toNatTrans.app x.fst ≫
        ((Pseudofunctor.comp G (catPower I)).map f.as.toLoc).toFunctor.map x.iso.hom ≫
        ((relativeCechPowerHom I t).naturality f.as.toLoc).inv.toNatTrans.app x.snd :=
    (congrArg (fun q : _ ≅ _ => q.hom)
      (TauCeti.Stack.twoFiberProduct.map_obj_iso'.{u + 1, u, u, u + 1}
        (α := (𝟙 G ≫ relativeCechPowerDiagonal I G)) (β := relativeCechPowerHom I t) f x)).trans
      (by rw [TauCeti.Stack.twoFiberProduct.mapIso_hom])
  rw [h]
  have hcomp : (((𝟙 G ≫ relativeCechPowerDiagonal I G).naturality f.as.toLoc).hom.toNatTrans.app x.fst ≫
      ((Pseudofunctor.comp G (catPower I)).map f.as.toLoc).toFunctor.map x.iso.hom ≫
        ((relativeCechPowerHom I t).naturality f.as.toLoc).inv.toNatTrans.app x.snd) j
      = ((𝟙 G ≫ relativeCechPowerDiagonal I G).naturality f.as.toLoc).hom.toNatTrans.app x.fst j ≫
        (((Pseudofunctor.comp G (catPower I)).map f.as.toLoc).toFunctor.map x.iso.hom j ≫
          ((relativeCechPowerHom I t).naturality f.as.toLoc).inv.toNatTrans.app x.snd j) := rfl
  rw [hcomp]
  have hDiagMap : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ) {A₀ A₁ : G.obj W}
      (k : A₀ ⟶ A₁) (i : I),
      ((relativeCechPowerDiagonal I G).app W).toFunctor.map k i = k := by
    intro W A₀ A₁ k i
    rfl
  have hDiagNat : ∀ (W W' : LocallyDiscrete Scheme.{u}ᵒᵖ) (g : W ⟶ W') (Zf : ↑(G.obj W))
      (i : I),
      ((relativeCechPowerDiagonal I G).naturality g).hom.toNatTrans.app Zf i
        = 𝟙 ((G.map g).toFunctor.obj Zf) := by
    intro W W' g Zf i
    rfl
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app (𝟙 G) (relativeCechPowerDiagonal I G)
    f.as.toLoc x.fst, Pseudofunctor.StrongTrans.id_naturality_hom_app f.as.toLoc x.fst,
    Pi.comp_apply, hDiagMap, hDiagNat]
  first
  | exact (Category.id_comp _).trans (Category.id_comp _)
  | exact (Category.assoc _ _ _).trans ((Category.id_comp _).trans (Category.id_comp _))


/-- The compatibility square for pairing lifts along a base morphism: the structure
isomorphism obtained by pairing then transporting agrees with transporting then pairing,
checked at each boolean tag. -/
private lemma pairLiftsNaturalitySquare {U G : SchPseudofunctor.{u}} (α : U ⟶ G) (k : ℕ)
    {a₀ b₀ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a₀ ⟶ b₀)
    (x : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).obj a₀) :
    let y : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 G) α).obj b₀ := ((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 G) α).map f).toFunctor.obj ((pairLifts (α.app a₀).toFunctor k).obj x)
    let z : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 G) α).obj b₀ := ((pairLifts (α.app b₀).toFunctor k).obj (((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x))
    ((((𝟙 G ≫ relativeCechPowerDiagonal (Fin k × Bool) G).app b₀).toFunctor.map
        (Iso.refl z.fst).hom ≫ y.iso.hom =
      z.iso.hom ≫
        ((relativeCechPowerHom (Fin k × Bool) α).app b₀).toFunctor.map
          ((CategoryTheory.Pi.isoMk fun j =>
              match j with
              | (i, false) => Iso.refl _
              | (i, true) => Iso.refl _) : z.snd ≅ y.snd).hom)) := by
  have hWinv : ∀ z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} α α).obj a₀,
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α).naturality f).inv.toNatTrans.app z =
        (α.naturality f).inv.toNatTrans.app z.fst := by
    intro z
    rw [Pseudofunctor.StrongTrans.comp_naturality_inv_app
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α) α f z,
      show ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α).naturality f).inv.toNatTrans.app z
          = 𝟙 (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α).app a₀ ≫
              U.map f).toFunctor.obj z) from rfl]
    erw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hMidIso : ∀ j : Fin k × Bool,
      (((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 G) α).map f).toFunctor.obj ((pairLifts (α.app a₀).toFunctor k).obj x)).iso.hom j =
        (G.map f).toFunctor.map (((pairLifts (α.app a₀).toFunctor k).obj x).iso.hom j) ≫
          (α.naturality f).inv.toNatTrans.app (((pairLifts (α.app a₀).toFunctor k).obj x).snd j) :=
    fun j => relativeCechLevelMapIsoHom α (Fin k × Bool) f _ j
  have hSrcIso : ∀ i : Fin k,
      ((((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x).iso.hom) i =
        (G.map f).toFunctor.map (x.iso.hom i) ≫
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α).naturality f).inv.toNatTrans.app (x.snd i) :=
    fun i => relativeCechLevelMapIsoHom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α) (Fin k) f x i
  have hSrcSndIso : ∀ i : Fin k,
      ((((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x).snd i).iso.hom =
        (α.naturality f).hom.toNatTrans.app (x.snd i).fst ≫
          (G.map f).toFunctor.map (x.snd i).iso.hom ≫
          (α.naturality f).inv.toNatTrans.app (x.snd i).snd := by
    intro i
    have h := congrArg (fun q : _ ≅ _ => q.hom)
      (TauCeti.Stack.twoFiberProduct.map_obj_iso'.{u + 1, u, u, u + 1}
        (α := α) (β := α) f (x.snd i))
    have h2 := TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u, u, u + 1}
      (α := α) (β := α) f.as (x.snd i)
    exact h.trans h2
  have hPairFalseHom : ∀ i : Fin k,
      (((pairLifts (α.app a₀).toFunctor k).obj x).iso.hom (i, false)) = x.iso.hom i := fun _ => rfl
  have hPairTrueHom : ∀ i : Fin k,
      (((pairLifts (α.app a₀).toFunctor k).obj x).iso.hom (i, true)) = x.iso.hom i ≫ (x.snd i).iso.hom := fun _ => rfl
  have hPairFalseSnd : ∀ i : Fin k,
      (((pairLifts (α.app a₀).toFunctor k).obj x).snd (i, false)) = (x.snd i).fst := fun _ => rfl
  have hPairTrueSnd : ∀ i : Fin k,
      (((pairLifts (α.app a₀).toFunctor k).obj x).snd (i, true)) = (x.snd i).snd := fun _ => rfl
  have hPairSrcFalseHom : ∀ i : Fin k,
      (((pairLifts (α.app b₀).toFunctor k).obj (((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x)).iso.hom (i, false)) = ((((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x).iso.hom) i := fun _ => rfl
  have hPairSrcTrueHom : ∀ i : Fin k,
      (((pairLifts (α.app b₀).toFunctor k).obj (((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x)).iso.hom (i, true)) =
        ((((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x).iso.hom) i ≫ ((((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x).snd i).iso.hom := fun _ => rfl
  funext j
  match j with
  | (i, false) =>
    show 𝟙 _ ≫ ((((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 G) α).map f).toFunctor.obj ((pairLifts (α.app a₀).toFunctor k).obj x)).iso.hom (i, false))
      = (((pairLifts (α.app b₀).toFunctor k).obj (((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x)).iso.hom (i, false)) ≫ (α.app b₀).toFunctor.map (𝟙 _)
    simp only [Category.id_comp, hMidIso, hPairFalseHom, hPairFalseSnd,
      hPairSrcFalseHom, hSrcIso, hWinv, CategoryTheory.Functor.map_id,
      Category.comp_id]
    erw [Category.id_comp, Category.comp_id]; rfl
  | (i, true) =>
    show 𝟙 _ ≫ ((((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 G) α).map f).toFunctor.obj ((pairLifts (α.app a₀).toFunctor k).obj x)).iso.hom (i, true))
      = (((pairLifts (α.app b₀).toFunctor k).obj (((relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α α ≫ α)).map f).toFunctor.obj x)).iso.hom (i, true)) ≫ (α.app b₀).toFunctor.map (𝟙 _)
    simp only [Category.id_comp, hMidIso, hPairTrueHom, hPairTrueSnd,
      CategoryTheory.Functor.map_comp, hPairSrcTrueHom, hSrcIso, hWinv,
      hSrcSndIso, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    erw [Category.id_comp, CategoryTheory.Functor.map_comp, Category.comp_id,
      Category.assoc, Category.assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app_assoc]; rfl

set_option hygiene false in
set_option quotPrecheck false in
local notation "SelfCech" t:max =>
  relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 _) t

set_option hygiene false in
set_option quotPrecheck false in
local notation "DoubleCover" a:max =>
  (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a a ≫ a)

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModelsFor" t:max M:max =>
  (∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
    ((SelfCech t).obj ⟨n⟩)
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (Spaces.AlgSpace.toPresheaf.obj (M n))))

set_option hygiene false in
set_option quotPrecheck false in
local notation "IdSquare" k:max =>
  ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) k).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) k).symm)

set_option hygiene false in
set_option quotPrecheck false in
local notation "FirstOver" a:max =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (DoubleCover a)).symm

set_option hygiene false in
set_option quotPrecheck false in
local notation "SecondOver" a:max =>
  ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a a).symm.trans (FirstOver a))

set_option hygiene false in
set_option quotPrecheck false in
local notation "PairSrc" a:max k:max =>
  (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 _) (DoubleCover a))

set_option hygiene false in
set_option quotPrecheck false in
local notation "PairMid" a:max k:max =>
  (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 _) a)

section PairLevel

variable {U G : SchPseudofunctor.{u}} (α : U ⟶ G)

/-- Pairing the two factors of every lift of `U ×_G U → G` into lifts of `α`
indexed by an index and a tag, as a map of relative Čech levels. It is defined
when the target level has at most one map between two points. -/
def relativeCechPairLevelMap (k : ℕ)
    (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α k).obj b}
      (p q : x ⟶ y), p = q) :
    PairSrc α k ⟶ PairMid α k where
  app b := (pairLifts (aT := (α.app b).toFunctor) k).toCatHom
  naturality {a₀ b₀} f := Cat.Hom.isoMk <| NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (Iso.refl _)
      (CategoryTheory.Pi.isoMk fun j => match j with
        | (_, false) => Iso.refl _
        | (_, true) => Iso.refl _)
      (pairLiftsNaturalitySquare α k f x))
    (fun φ => hThin b₀ _ _)
  naturality_naturality {a₀ b₀ f g} e₂ := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom e₂
    obtain rfl : e₂ = 𝟙 f := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    ext x
    exact hThin b₀ _ _
  naturality_id a₀ := by ext x; exact hThin a₀ _ _
  naturality_comp {a₀ b₀ c₀} f g := by ext x; exact hThin c₀ _ _

set_option backward.isDefEq.respectTransparency false in
private def relativeCechPairReindexFibre {k l : ℕ} (r : Fin l → Fin k)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (PairSrc α k).obj b) :
    (show (PairMid α l).obj b from (pairLifts (α.app b).toFunctor l).obj
        (((relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) _).app b).toFunctor.obj x)) ≅
      ((relativeCechReindex.{u + 1, u, u, u + 1} (Prod.map r (id : Bool → Bool)) (𝟙 G) α).app
        b).toFunctor.obj ((pairLifts (α.app b).toFunctor k).obj x) :=
  CategoricalPullback.mkIso (Iso.refl _)
    (CategoryTheory.Pi.isoMk fun j => match j with
      | (_, false) => Iso.refl _
      | (_, true) => Iso.refl _)
    (by
      funext j
      match j with
      | (i, false) =>
        exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (x.iso.hom (r i) ≫ ·) ((α.app b).toFunctor.map_id _).symm))
      | (i, true) =>
        exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg ((x.iso.hom (r i) ≫ (x.snd (r i)).iso.hom) ≫ ·)
            ((α.app b).toFunctor.map_id _).symm)))

/-- Pairing lifts commutes with reindexing. -/
def relativeCechPairLevelMapReindex {k l : ℕ} (r : Fin l → Fin k)
    (hk : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α k).obj b}
      (p q : x ⟶ y), p = q)
    (hl : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α l).obj b}
      (p q : x ⟶ y), p = q) :
    relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) _ ≫ relativeCechPairLevelMap α l hl ≅
      relativeCechPairLevelMap α k hk ≫
        relativeCechReindex.{u + 1, u, u, u + 1} (Prod.map r (id : Bool → Bool)) (𝟙 G) α :=
  Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => relativeCechPairReindexFibre α r b x) (fun φ => hl b _ _)))
    (by intro b c f; ext x; exact hl c _ _)

/-- Pairing lifts is an equivalence of relative Čech levels. -/
def relativeCechPairLevelEquiv (k : ℕ)
    (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α k).obj b}
      (p q : x ⟶ y), p = q) :
    Bicategory.Equivalence (PairSrc α k) (PairMid α k) :=
  haveI : ∀ b, ((relativeCechPairLevelMap α k hThin).app b).toFunctor.IsEquivalence :=
    fun b => (pairLiftsEquiv ((α.app b).toFunctor) k).isEquivalence_functor
  (relativeCechPairLevelMap α k hThin).equivalenceOfIsEquivalence

/-- The forward map of the pairing equivalence is the pairing map. -/
theorem relativeCechPairLevelEquiv_hom (k : ℕ)
    (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α k).obj b}
      (p q : x ⟶ y), p = q) :
    (relativeCechPairLevelEquiv α k hThin).hom = relativeCechPairLevelMap α k hThin := by
  haveI : ∀ b, ((relativeCechPairLevelMap α k hThin).app b).toFunctor.IsEquivalence :=
    fun b => (pairLiftsEquiv ((α.app b).toFunctor) k).isEquivalence_functor
  exact Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom _

set_option backward.isDefEq.respectTransparency false in
private theorem relativeCechIdSquare_app (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : G.obj W) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (IdSquare (𝟙 G)) W)).hom.app v =
      𝟙 v := by
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  exact Category.id_comp (𝟙 v)

set_option backward.isDefEq.respectTransparency false in
/-- The identity square has identity components. -/
theorem relativeCechIdSquare_hom_app (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : G.obj W) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (IdSquare (𝟙 G)) W)).hom.app v =
      𝟙 v :=
  relativeCechIdSquare_app W v

set_option backward.isDefEq.respectTransparency false in
/-- The lifts tagged `false` of a paired point are the first projection of the
relative Čech square applied to the point. -/
theorem relativeCechPair_first (k : ℕ)
    (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α k).obj b}
      (p q : x ⟶ y), p = q)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : (PairSrc α k).obj W) :
    Nonempty (((relativeCechReindex.{u + 1, u, u, u + 1} (fun i : Fin k => (i, false)) (𝟙 G)
          α).app W).toFunctor.obj (((relativeCechPairLevelMap α k hThin).app W).toFunctor.obj y) ≅
      relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare (𝟙 G)) (FirstOver α)
        (Fin k) W y) := by
  rw [relativeCechSquarePoint_eq]
  refine ⟨CategoricalPullback.mkIso (Iso.refl _) (CategoryTheory.Pi.isoMk fun _ => Iso.refl _) ?_⟩
  funext i
  have h2 : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (FirstOver α) W)).inv.app
      (y.snd i) = 𝟙 (((DoubleCover α).app W).toFunctor.obj (y.snd i)) := by
    rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    rfl
  change 𝟙 y.fst ≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (IdSquare (𝟙 G)) W)).hom.app
      y.fst ≫ y.iso.hom i ≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (FirstOver α) W)).inv.app (y.snd i)) =
      y.iso.hom i ≫ (α.app W).toFunctor.map (𝟙 (y.snd i).fst)
  rw [relativeCechIdSquare_app, h2]
  exact ((Category.id_comp _).trans (Category.id_comp _)).trans
    (congrArg (y.iso.hom i ≫ ·) ((α.app W).toFunctor.map_id _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The lifts tagged `true` of a paired point are the second projection of the
relative Čech square applied to the point. -/
theorem relativeCechPair_second (k : ℕ)
    (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α k).obj b}
      (p q : x ⟶ y), p = q)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : (PairSrc α k).obj W) :
    Nonempty (((relativeCechReindex.{u + 1, u, u, u + 1} (fun i : Fin k => (i, true)) (𝟙 G)
          α).app W).toFunctor.obj (((relativeCechPairLevelMap α k hThin).app W).toFunctor.obj y) ≅
      relativeCechSquarePoint.{u + 1, u, u, u + 1} (IdSquare (𝟙 G)) (SecondOver α)
        (Fin k) W y) := by
  rw [relativeCechSquarePoint_eq]
  refine ⟨CategoricalPullback.mkIso (Iso.refl _) (CategoryTheory.Pi.isoMk fun _ => Iso.refl _) ?_⟩
  funext i
  have h2 : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (SecondOver α) W)).inv.app
      (y.snd i) = (y.snd i).iso.hom := by
    rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    exact Category.id_comp _
  change 𝟙 y.fst ≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (IdSquare (𝟙 G)) W)).hom.app
      y.fst ≫ y.iso.hom i ≫ (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (SecondOver α) W)).inv.app (y.snd i)) =
      (y.iso.hom i ≫ (y.snd i).iso.hom) ≫ (α.app W).toFunctor.map (𝟙 (y.snd i).snd)
  rw [relativeCechIdSquare_app, h2, (α.app W).toFunctor.map_id]
  exact ((Category.id_comp _).trans (Category.id_comp _)).trans (Category.comp_id _).symm

end PairLevel

/-- The Čech levels of the doubled smooth atlas have algebraic-space models. -/
@[blueprint "relative_cech_double_cover_models"]
theorem relativeCechDoubleCoverModels {Z : StackInGroupoids.{u}}
    (hZ : IsAlgebraicStack Z) (a : SmoothAtlas Z.toSchPseudofunctor) :
    ∃ M : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u},
      Nonempty (ModelsFor (DoubleCover a.map) M) := by
  classical
  -- Degree `n` of `U ×_Z U → Z` has `n + 1` factors. Pairing each factor into its
  -- two projections to `U` matches the ordinary atlas Čech degree of length `2 * n + 1`.
  let doubled : SemiSimplexCategoryᵒᵖ → SemiSimplexCategoryᵒᵖ :=
    fun n => Opposite.op (SemiSimplexCategory.mk (2 * n.unop.len + 1))
  let ordinary :=
    relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 Z.toSchPseudofunctor) a.map
  let spec (n : SemiSimplexCategoryᵒᵖ) := relativeCechTargetLevels hZ a (doubled n)
  let M : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u} := fun n => Classical.choose (spec n)
  refine ⟨M, ⟨fun n => ?_⟩⟩
  let eLevel := Classical.choice (Classical.choose_spec (spec n))
  let Gpf := Z.toSchPseudofunctor
  let α := a.map
  let kN := n.unop.len + 1
  let mid := relativeCechLevel.{u + 1, u, u, u + 1} (Fin kN × Bool) (𝟙 Gpf) α
  let e := finBoolProdEquiv kN
  have hIdxL : (e.symm ∘ e) = id := funext fun j => Equiv.symm_apply_apply e j
  have hIdxR : (e ∘ e.symm) = id := funext fun j => Equiv.apply_symm_apply e j
  let od := ordinary.obj ⟨doubled n⟩
  let re' : mid ⟶ od := relativeCechReindex.{u + 1, u, u, u + 1} e.symm (𝟙 Gpf) α
  let re : od ⟶ mid := relativeCechReindex.{u + 1, u, u, u + 1} e (𝟙 Gpf) α
  have hRTmid : re' ≫ re ≅ 𝟙 mid :=
    (relativeCechReindexComp.{u + 1, u, u, u + 1} e.symm e (𝟙 Gpf) α).symm ≪≫
      eqToIso (congrArg (fun r => relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 Gpf) α) hIdxL) ≪≫
      relativeCechReindexId.{u + 1, u, u, u + 1} (Fin kN × Bool) (𝟙 Gpf) α
  have hRTod : re ≫ re' ≅ 𝟙 od :=
    (relativeCechReindexComp.{u + 1, u, u, u + 1} e e.symm (𝟙 Gpf) α).symm ≪≫
      eqToIso (congrArg (fun r => relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 Gpf) α) hIdxR) ≪≫
      relativeCechReindexId.{u + 1, u, u, u + 1} (Fin (2 * kN)) (𝟙 Gpf) α
  let E : mid ≌ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (Spaces.AlgSpace.toPresheaf.obj (M n)) :=
    (Bicategory.Equivalence.mkOfAdjointifyCounit hRTmid.symm hRTod).trans eLevel
  have hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : mid.obj b}, ∀ (u v : x ⟶ y), u = v := by
    intro b x y u v
    haveI hEq := E.isEquivalence_hom_app b
    haveI hFaith : ((E.hom.app b).toFunctor).Faithful := Functor.IsEquivalence.faithful
    rcases b with ⟨⟨T⟩⟩
    exact (E.hom.app _).toFunctor.map_injective (Subsingleton.elim _ _)
  exact (relativeCechPairLevelEquiv α kN hThin).trans E

end HodgeAtoms.Stack

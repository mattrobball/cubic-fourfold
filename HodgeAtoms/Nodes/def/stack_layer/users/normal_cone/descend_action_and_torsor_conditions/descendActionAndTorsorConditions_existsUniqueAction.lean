module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_smul
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForced.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForcedMap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForcedAction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForcedEquivariant
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]

/-! ### Descent of torsor actions along a covering sieve: auxiliaries -/

/-- The canonical `J.over U`-covering sieve on `W : Over U` attached to a sieve `R` on `U`:
an arrow `g : Z ⟶ W` belongs to it exactly when the structure map of `Z` lies in `R`. -/
private theorem mem_descCov_iff (J : GrothendieckTopology C) {U : C} (R : Sieve U)
    {W Z : Over U} (g : Z ⟶ W) :
    ((Sieve.overEquiv W).symm (R.pullback W.hom)) g ↔ R.arrows Z.hom := by
  rw [Sieve.overEquiv_symm_iff]
  constructor
  · intro h
    have h' : R.arrows (g.left ≫ W.hom) := h
    rwa [Over.w g] at h'
  · intro h
    rw [← Over.w g] at h
    exact h

/-- Naturality of a morphism of presheaves of types, elementwise. -/
private theorem descNat_apply {D : Type*} [Category D] {F G : Dᵒᵖ ⥤ Type w} (α : F ⟶ G)
    {Y₁ Y₂ : D} (φ : Y₁ ⟶ Y₂) (x : F.obj (op Y₂)) :
    G.map φ.op (α.app (op Y₂) x) = α.app (op Y₁) (F.map φ.op x) :=
  (NatTrans.naturality_apply α φ.op x).symm

/-- The pullback sheaf's restriction maps are those of the carrier. -/
private theorem descPull_map (J : GrothendieckTopology C) {U V : C} (h : V ⟶ U)
    (carrier : Sheaf (J.over U) (Type w)) {Y₁ Y₂ : Over V} (φ : Y₁ ⟶ Y₂)
    (x : carrier.obj.obj (op ((Over.map h).obj Y₂))) :
    ((J.overMapPullback (Type w) h).obj carrier).obj.map φ.op x =
      carrier.obj.map (op ((Over.map h).map φ)) x := by
  rfl

/-- Naturality of the inverse of a carrier identification, elementwise. -/
private theorem descCarrierIso_inv_nat (J : GrothendieckTopology C) {U V : C} (h : V ⟶ U)
    (carrier : Sheaf (J.over U) (Type w)) (P : Sheaf (J.over V) (Type w))
    (τ : (J.overMapPullback (Type w) h).obj carrier ≅ P)
    {Y₁ Y₂ : Over V} (φ : Y₁ ⟶ Y₂)
    (y : P.obj.obj (op Y₂)) :
    carrier.obj.map (op ((Over.map h).map φ)) ((τ.inv.hom).app (op Y₂) y) =
      (τ.inv.hom).app (op Y₁) (P.obj.map φ.op y) :=
  descNat_apply τ.inv.hom φ y

/-- Naturality of a carrier identification, elementwise. -/
private theorem descCarrierIso_hom_nat (J : GrothendieckTopology C) {U V : C} (h : V ⟶ U)
    (carrier : Sheaf (J.over U) (Type w)) (P : Sheaf (J.over V) (Type w))
    (τ : (J.overMapPullback (Type w) h).obj carrier ≅ P)
    {Y₁ Y₂ : Over V} (φ : Y₁ ⟶ Y₂)
    (x : carrier.obj.obj (op ((Over.map h).obj Y₂))) :
    P.obj.map φ.op ((τ.hom.hom).app (op Y₂) x) =
      (τ.hom.hom).app (op Y₁) (carrier.obj.map (op ((Over.map h).map φ)) x) :=
  descNat_apply τ.hom.hom φ x

/-- Two sections of the carrier agreeing on a covering sieve of the slice site are equal. -/
private theorem descEqOfRestrict (J : GrothendieckTopology C) {U : C}
    (carrier : Sheaf (J.over U) (Type w)) {W : Over U} (S : Sieve W) (hS : S ∈ (J.over U) W)
    {x y : carrier.obj.obj (op W)}
    (h : ∀ ⦃T : Over U⦄ (k : T ⟶ W), S k → carrier.obj.map k.op x = carrier.obj.map k.op y) :
    x = y := by
  have hcompat : (Presieve.FamilyOfElements.Compatible
      (P := carrier.obj) (R := (S : Presieve W))
      (fun {T} (k : T ⟶ W) (_ : S k) => carrier.obj.map k.op x)) := by
    intro Y₁ Y₂ T u₁ u₂ f₁ f₂ h₁ h₂ heq
    rw [← Functor.map_comp_apply carrier.obj f₁.op u₁.op x, ← Functor.map_comp_apply carrier.obj f₂.op u₂.op x,
      ← op_comp, ← op_comp, heq]
  obtain ⟨t, ht, huniq⟩ := (carrier.property.isSheafFor S hS)
      (fun {T} (k : T ⟶ W) (hk : S k) => carrier.obj.map k.op x) hcompat
  exact (huniq x (fun {T} k hk => rfl)).trans (huniq y (fun {T} k hk => (h k hk).symm)).symm

/-- Compatible local torsors determine a unique restriction-compatible unital associative action on their common carrier, with the carrier identifications equivariant. -/
@[blueprint "def.stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descended_action_unique"]
theorem descendActionAndTorsorConditions_existsUniqueAction
    (J : GrothendieckTopology C)
    (A : Sheaf J AddCommGrpCat.{w})
    {U : C} (R : Sieve U) (hR : R ∈ J U)
    (carrier : Sheaf (J.over U) (Type w))
    (localTorsor : ∀ (f : R.arrows.category),
      Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (localTorsor f).sheaf)
    (comparison : ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        (J.overMapPullback (Type w) f₁).obj (localTorsor i₁).sheaf ≅
          (J.overMapPullback (Type w) f₂).obj (localTorsor i₂).sheaf)
    (comparison_equivariant :
      ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q)
        (W : Over Y) (a : (A.over Y).obj.obj (op W))
        (p : (localTorsor i₁).sheaf.obj.obj (op ((Over.map f₁).obj W))),
        (comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over i₁.obj.left) (op ((Over.map f₁).obj W))
              (Multiplicative.ofAdd a) • p) =
          @HSMul.hSMul _ ((localTorsor i₂).sheaf.obj.obj (op ((Over.map f₂).obj W))) _ instHSMul
            (abelianSheafToGrpSheafObjEquiv (A.over i₂.obj.left) (op ((Over.map f₂).obj W))
              (Multiplicative.ofAdd a))
            ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W) p))
    (carrierIso_compatible :
      ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app carrier).inv ≫
            (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
            (comparison q f₁ f₂ hf₁ hf₂).hom ≫
            (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
            ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app carrier).hom =
          ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app carrier)) :
    ∃! act : ∀ W : Over U,
        (A.over U).obj.obj (op W) → carrier.obj.obj (op W) → carrier.obj.obj (op W),
      (∀ {W W' : Over U} (g : W ⟶ W')
          (a : (A.over U).obj.obj (op W')) (p : carrier.obj.obj (op W')),
        carrier.obj.map g.op (act W' a p) =
          act W ((A.over U).obj.map g.op a) (carrier.obj.map g.op p)) ∧
      (∀ (W : Over U) (p : carrier.obj.obj (op W)), act W 0 p = p) ∧
      (∀ (W : Over U) (a b : (A.over U).obj.obj (op W)) (p : carrier.obj.obj (op W)),
        act W (a + b) p = act W a (act W b p)) ∧
      (∀ (f : R.arrows.category) (W : Over f.obj.left)
          (a : (A.over f.obj.left).obj.obj (op W))
          (p : ((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.obj (op W)),
        (carrierIso f).hom.hom.app (op W) (act ((Over.map f.obj.hom).obj W) a p) =
          abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W) (Multiplicative.ofAdd a) •
            (carrierIso f).hom.hom.app (op W) p)
:= by
  classical
  have hCov : ∀ W : Over U, ((Sieve.overEquiv W).symm (R.pullback W.hom)) ∈ (J.over U) W := by
    intro W
    exact J.overEquiv_symm_mem_over W (R.pullback W.hom) (J.pullback_stable W.hom hR)
  have hMem : ∀ {W Z : Over U} (g : Z ⟶ W),
      ((Sieve.overEquiv W).symm (R.pullback W.hom)) g ↔ R.arrows Z.hom :=
    fun g => mem_descCov_iff J R g
  have hAmap_comp : ∀ {X Y Z : Over U} (γ₁ : Y ⟶ X) (γ₂ : Z ⟶ Y)
      (a : (A.over U).obj.obj (op X)),
      (A.over U).obj.map (γ₁.op ≫ γ₂.op) a =
        (A.over U).obj.map γ₂.op ((A.over U).obj.map γ₁.op a) := by
    intro X Y Z γ₁ γ₂ a
    rw [Functor.map_comp]; rfl
  have hGlue : ∀ (W : Over U) (a : (A.over U).obj.obj (op W)) (p : carrier.obj.obj (op W)),
      ∃ t : carrier.obj.obj (op W),
        ∀ ⦃T : Over U⦄ (k : T ⟶ W)
          (hk : ((Sieve.overEquiv W).symm (R.pullback W.hom)) k),
          carrier.obj.map k.op t =
            descendedForced J A R carrier localTorsor carrierIso ((hMem k).mp hk)
              ((A.over U).obj.map k.op a) (carrier.obj.map k.op p) := by
    intro W a p
    set S := (Sieve.overEquiv W).symm (R.pullback W.hom) with hSdef
    have hS : S ∈ (J.over U) W := hCov W
    let fam : ∀ ⦃T : Over U⦄ (k : T ⟶ W), S k → carrier.obj.obj (op T) :=
      fun {T} k hk => descendedForced J A R carrier localTorsor carrierIso ((hMem k).mp hk)
        ((A.over U).obj.map k.op a) (carrier.obj.map k.op p)
    have hcompat : (Presieve.FamilyOfElements.Compatible
        (P := carrier.obj) (R := (S : Presieve W)) fam) := by
      intro Y₁ Y₂ T u₁ u₂ f₁ f₂ h₁ h₂ heq
      have hY₁ : R.arrows Y₁.hom := (hMem f₁).mp h₁
      have hY₂ : R.arrows Y₂.hom := (hMem f₂).mp h₂
      have hT : R.arrows T.hom := by
        have hcomp1 : ((Sieve.overEquiv W).symm (R.pullback W.hom)) (u₁ ≫ f₁) :=
          S.downward_closed h₁ u₁
        exact (hMem (u₁ ≫ f₁)).mp hcomp1
      have hmap1 := descendedForcedMap J A R carrier localTorsor carrierIso comparison
        comparison_equivariant carrierIso_compatible u₁ hY₁ hT
        ((A.over U).obj.map f₁.op a) (carrier.obj.map f₁.op p)
      have hmap2 := descendedForcedMap J A R carrier localTorsor carrierIso comparison
        comparison_equivariant carrierIso_compatible u₂ hY₂ hT
        ((A.over U).obj.map f₂.op a) (carrier.obj.map f₂.op p)
      rw [show fam f₁ h₁ =
        descendedForced J A R carrier localTorsor carrierIso hY₁
          ((A.over U).obj.map f₁.op a) (carrier.obj.map f₁.op p) from rfl,
        show fam f₂ h₂ =
        descendedForced J A R carrier localTorsor carrierIso hY₂
          ((A.over U).obj.map f₂.op a) (carrier.obj.map f₂.op p) from rfl,
        hmap1, hmap2]
      have hp1 : carrier.obj.map u₁.op (carrier.obj.map f₁.op p) =
          carrier.obj.map (u₁ ≫ f₁).op p := by
        rw [op_comp, Functor.map_comp_apply]
      have hp2 : carrier.obj.map u₂.op (carrier.obj.map f₂.op p) =
          carrier.obj.map (u₂ ≫ f₂).op p := by
        rw [op_comp, Functor.map_comp_apply]
      have hp_eq : carrier.obj.map (u₁ ≫ f₁).op p = carrier.obj.map (u₂ ≫ f₂).op p := by
        rw [heq]
      rw [hp1, hp2, hp_eq]
      congr 1
      have hA1 : ((A.over Y₁.left).obj.map
          (Over.homMk (U := Over.mk u₁.left) (V := Over.mk (𝟙 Y₁.left)) u₁.left (by simp)).op
          ((A.over U).obj.map f₁.op a)) =
          (A.over U).obj.map (u₁ ≫ f₁).op a := by
        simp [Functor.map_comp]
        rfl
      have hA2 : ((A.over Y₂.left).obj.map
          (Over.homMk (U := Over.mk u₂.left) (V := Over.mk (𝟙 Y₂.left)) u₂.left (by simp)).op
          ((A.over U).obj.map f₂.op a)) =
          (A.over U).obj.map (u₂ ≫ f₂).op a := by
        simp [Functor.map_comp]
        rfl
      have hAcomp : (A.over U).obj.map (u₁ ≫ f₁).op a = (A.over U).obj.map (u₂ ≫ f₂).op a := by
        rw [heq]
      rw [hA1, hA2, hAcomp]
    obtain ⟨t, ht, _⟩ := (carrier.property.isSheafFor S hS) fam hcompat
    exact ⟨t, ht⟩
  choose act hAct using hGlue
  refine ⟨act, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro W W' g a p
      apply descEqOfRestrict J carrier ((Sieve.overEquiv W).symm (R.pullback W.hom)) (hCov W)
      intro T k hk
      have hT : R.arrows T.hom := (hMem k).mp hk
      have hkg : ((Sieve.overEquiv W').symm (R.pullback W'.hom)) (k ≫ g) :=
        (hMem (k ≫ g)).mpr hT
      have hL := hAct W' a p (k ≫ g) hkg
      have hRt := hAct W ((A.over U).obj.map g.op a) (carrier.obj.map g.op p) k hk
      have hCkg : carrier.obj.map (k ≫ g).op p = carrier.obj.map k.op (carrier.obj.map g.op p) := by
        rw [op_comp, Functor.map_comp_apply]
      have hAkg : (A.over U).obj.map (k ≫ g).op a =
          (A.over U).obj.map k.op ((A.over U).obj.map g.op a) := by
        rw [op_comp]
        exact hAmap_comp g k a
      have hL' : carrier.obj.map k.op (carrier.obj.map g.op (act W' a p)) =
          descendedForced J A R carrier localTorsor carrierIso ((hMem (k ≫ g)).mp hkg)
            ((A.over U).obj.map (k ≫ g).op a) (carrier.obj.map (k ≫ g).op p) := by
        calc carrier.obj.map k.op (carrier.obj.map g.op (act W' a p))
            = carrier.obj.map (k ≫ g).op (act W' a p) := by
              rw [op_comp, Functor.map_comp_apply]
        _ = _ := hL
      have hR' : carrier.obj.map k.op (act W ((A.over U).obj.map g.op a) (carrier.obj.map g.op p)) =
          descendedForced J A R carrier localTorsor carrierIso ((hMem k).mp hk)
            ((A.over U).obj.map k.op ((A.over U).obj.map g.op a))
            (carrier.obj.map k.op (carrier.obj.map g.op p)) := hRt
      rw [hL', hR', hAkg, hCkg]
    · intro W p
      apply descEqOfRestrict J carrier ((Sieve.overEquiv W).symm (R.pullback W.hom)) (hCov W)
      intro T k hk
      have hRt := hAct W 0 p k hk
      have h0 : (A.over U).obj.map k.op 0 = 0 := by simp
      have hU := (descendedForcedAction J A R carrier localTorsor carrierIso ((hMem k).mp hk)
        0 0 (carrier.obj.map k.op p)).1
      rw [hRt, h0]
      erw [hU]
    · intro W a b p
      apply descEqOfRestrict J carrier ((Sieve.overEquiv W).symm (R.pullback W.hom)) (hCov W)
      intro T k hk
      have hL := hAct W (a + b) p k hk
      have hR1 := hAct W a (act W b p) k hk
      have hR2 := hAct W b p k hk
      have hadd : (A.over U).obj.map k.op (a + b) =
          (A.over U).obj.map k.op a + (A.over U).obj.map k.op b := by simp
      have hA := (descendedForcedAction J A R carrier localTorsor carrierIso ((hMem k).mp hk)
        ((A.over U).obj.map k.op a) ((A.over U).obj.map k.op b) (carrier.obj.map k.op p)).2
      rw [hL, hR1, hR2, hadd]
      erw [hA]
    · intro f W a p
      have hS' : ((Sieve.overEquiv W).symm (R.pullback (W.hom ≫ f.obj.hom))) ∈ (J.over f.obj.left) W :=
        J.overEquiv_symm_mem_over W (R.pullback (W.hom ≫ f.obj.hom))
          (J.pullback_stable (W.hom ≫ f.obj.hom) hR)
      have hMem' : ∀ {T : Over f.obj.left} (k : T ⟶ W),
          ((Sieve.overEquiv W).symm (R.pullback (W.hom ≫ f.obj.hom))) k ↔
            R.arrows ((Over.map f.obj.hom).obj T).hom := by
        intro T k
        simp [Sieve.overEquiv_symm_iff]
      apply ((localTorsor f).sheaf.property.isSheafFor _ hS').isSeparatedFor.ext
      intro T k hk
      have hT' : R.arrows ((Over.map f.obj.hom).obj T).hom := (hMem' k).mp hk
      have hm : ((Sieve.overEquiv ((Over.map f.obj.hom).obj W)).symm
          (R.pullback ((Over.map f.obj.hom).obj W).hom)) ((Over.map f.obj.hom).map k) :=
        (hMem _).mpr hT'
      erw [descCarrierIso_hom_nat J f.obj.hom carrier (localTorsor f).sheaf (carrierIso f) k
        (act ((Over.map f.obj.hom).obj W) a p)]
      erw [hAct ((Over.map f.obj.hom).obj W) a p ((Over.map f.obj.hom).map k) hm]
      erw [(localTorsor f).map_smul (k.op)
        (abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W) (Multiplicative.ofAdd a))
        ((carrierIso f).hom.hom.app (op W) p)]
      erw [descCarrierIso_hom_nat J f.obj.hom carrier (localTorsor f).sheaf (carrierIso f) k p]
      erw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over f.obj.left)
        (k.op) (Multiplicative.ofAdd a)]
      let comparisonIso {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
          (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
          (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q) :
          Torsor.pullback J A f₁ (localTorsor i₁) ≅ Torsor.pullback J A f₂ (localTorsor i₂) :=
        Sheaf.Torsor.isoMk (comparison q f₁ f₂ hf₁ hf₂) (by
          intro W g s
          obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over Y) W).surjective g
          let compare := (comparison q f₁ f₂ hf₁ hf₂).hom.hom.app W
          have h₁ := Torsor.pullback_smul J A f₁ (localTorsor i₁) W.unop (Multiplicative.toAdd a) s
          have h₂ := Torsor.pullback_smul J A f₂ (localTorsor i₂) W.unop (Multiplicative.toAdd a)
            (compare s)
          exact (congrArg compare h₁).trans
            ((comparison_equivariant q f₁ f₂ hf₁ hf₂ W.unop (Multiplicative.toAdd a) s).trans h₂.symm))
      erw [descendedForcedEquivariant J A R carrier localTorsor carrierIso comparisonIso
        (by
          intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
          dsimp only [comparisonIso]
          erw [Sheaf.Torsor.isoMk_hom_hom
            (P := Torsor.pullback J A f₁ (localTorsor i₁))
            (Q := Torsor.pullback J A f₂ (localTorsor i₂))]
          exact carrierIso_compatible q f₁ f₂ hf₁ hf₂) f T hT'
        ((A.over f.obj.left).obj.map k.op a)
        (((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.map k.op p)]
      rfl
  · intro act' hact'
    obtain ⟨hmap', hzero', hadd', hequiv'⟩ := hact'
    funext W a p
    apply descEqOfRestrict J carrier ((Sieve.overEquiv W).symm (R.pullback W.hom)) (hCov W)
    intro T k hk
    have hmapT := hmap' k a p
    have hActT := hAct W a p k hk
    have hForced : act' T ((A.over U).obj.map k.op a) (carrier.obj.map k.op p) =
        descendedForced J A R carrier localTorsor carrierIso ((hMem k).mp hk)
          ((A.over U).obj.map k.op a) (carrier.obj.map k.op p) := by
      classical
      set fT := R.arrows.categoryMk T.hom ((hMem k).mp hk) with hfT
      set isoT : (Over.map T.hom).obj (Over.mk (𝟙 T.left)) ≅ T :=
        Over.isoMk (Iso.refl _) rfl with hisoT
      have hEq := hequiv' fT (Over.mk (𝟙 T.left)) ((A.over U).obj.map k.op a)
        (carrier.obj.map isoT.hom.op (carrier.obj.map k.op p))
      have hNat := hmap' isoT.hom ((A.over U).obj.map k.op a) (carrier.obj.map k.op p)
      have hAiso : (A.over U).obj.map isoT.hom.op ((A.over U).obj.map k.op a) =
          ((A.over U).obj.map k.op a) := by
        simp [hisoT]
        rfl
      have hCancel : ∀ y, (carrierIso fT).inv.hom.app (op (Over.mk (𝟙 T.left)))
            ((carrierIso fT).hom.hom.app (op (Over.mk (𝟙 T.left))) y) = y := by
        intro y
        have hNat : (carrierIso fT).hom.hom ≫ (carrierIso fT).inv.hom = 𝟙 _ :=
          congrArg (fun α : ((J.overMapPullback (Type w) fT.obj.hom).obj carrier ⟶
            (J.overMapPullback (Type w) fT.obj.hom).obj carrier) => α.hom)
          (Iso.hom_inv_id (carrierIso fT))
        have hApp := congrArg (fun β : _ => β.app (op (Over.mk (𝟙 T.left)))) hNat
        calc (carrierIso fT).inv.hom.app (op (Over.mk (𝟙 T.left)))
              ((carrierIso fT).hom.hom.app (op (Over.mk (𝟙 T.left))) y)
            = (((carrierIso fT).hom.hom ≫ (carrierIso fT).inv.hom).app
                (op (Over.mk (𝟙 T.left)))) y := by
                rw [NatTrans.comp_app_apply]
        _ = y := by
                rw [hApp]
                rfl
      have hAct' : act' ((Over.map T.hom).obj (Over.mk (𝟙 T.left)))
            ((A.over U).obj.map k.op a)
            (carrier.obj.map isoT.hom.op (carrier.obj.map k.op p)) =
          (carrierIso fT).inv.hom.app (op (Over.mk (𝟙 T.left)))
            (abelianSheafToGrpSheafObjEquiv (A.over fT.obj.left) (op (Over.mk (𝟙 T.left)))
              (Multiplicative.ofAdd ((A.over U).obj.map k.op a)) •
              (carrierIso fT).hom.hom.app (op (Over.mk (𝟙 T.left)))
                (carrier.obj.map isoT.hom.op (carrier.obj.map k.op p))) := by
        have h1 := congrArg ((carrierIso fT).inv.hom.app (op (Over.mk (𝟙 T.left)))) hEq
        erw [hCancel] at h1
        exact h1
      have hMid : carrier.obj.map isoT.hom.op
            (act' T ((A.over U).obj.map k.op a) (carrier.obj.map k.op p)) =
          (carrierIso fT).inv.hom.app (op (Over.mk (𝟙 T.left)))
            (abelianSheafToGrpSheafObjEquiv (A.over fT.obj.left) (op (Over.mk (𝟙 T.left)))
              (Multiplicative.ofAdd ((A.over U).obj.map k.op a)) •
              (carrierIso fT).hom.hom.app (op (Over.mk (𝟙 T.left)))
                (carrier.obj.map isoT.hom.op (carrier.obj.map k.op p))) := by
        rw [hNat, hAiso, hAct']
      calc act' T ((A.over U).obj.map k.op a) (carrier.obj.map k.op p)
          = carrier.obj.map isoT.inv.op
              (carrier.obj.map isoT.hom.op
                (act' T ((A.over U).obj.map k.op a) (carrier.obj.map k.op p))) := by
            rw [← Functor.map_comp_apply carrier.obj isoT.hom.op isoT.inv.op, ← op_comp,
              Iso.inv_hom_id]
            simp
      _ = carrier.obj.map isoT.inv.op
              ((carrierIso fT).inv.hom.app (op (Over.mk (𝟙 T.left)))
                (abelianSheafToGrpSheafObjEquiv (A.over fT.obj.left) (op (Over.mk (𝟙 T.left)))
                  (Multiplicative.ofAdd ((A.over U).obj.map k.op a)) •
                  (carrierIso fT).hom.hom.app (op (Over.mk (𝟙 T.left)))
                    (carrier.obj.map isoT.hom.op (carrier.obj.map k.op p)))) := by
            rw [hMid]
      _ = descendedForced J A R carrier localTorsor carrierIso ((hMem k).mp hk)
              ((A.over U).obj.map k.op a) (carrier.obj.map k.op p) := by
            have hDef := descendedForced_def J A R carrier localTorsor carrierIso
              ((hMem k).mp hk) ((A.over U).obj.map k.op a) (carrier.obj.map k.op p)
            rw [hDef]
            rfl
    rw [hmapT, hActT, hForced]

end HodgeAtoms.Stack

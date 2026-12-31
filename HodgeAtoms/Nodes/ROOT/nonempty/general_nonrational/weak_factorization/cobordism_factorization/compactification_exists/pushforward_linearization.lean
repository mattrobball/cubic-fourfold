module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.base_change_test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.base_change_laws
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- The square comparing the projections of `G × G × Z` and `G × G × W` along an `S`-morphism
`i : Z ⟶ W` is cartesian, and the projection of `G × G × W` is flat when `G` is. -/
private theorem doubleProjection_square {S : Scheme.{0}} {G : Over S} [GrpObj G] [Flat G.hom]
    {Z W : Over S} (i : Z ⟶ W) :
    IsPullback
        ((Over.forget S).map ((α_ G G Z).hom ≫ snd G (G ⊗ Z)) ≫ (Over.forget S).map (snd G Z))
        ((Over.forget S).map ((G ⊗ G) ◁ i)) ((Over.forget S).map i)
        ((Over.forget S).map ((α_ G G W).hom ≫ snd G (G ⊗ W)) ≫
          (Over.forget S).map (snd G W)) ∧
      Flat ((Over.forget S).map ((α_ G G W).hom ≫ snd G (G ⊗ W)) ≫
        (Over.forget S).map (snd G W)) := by
  have hsq : IsPullback ((G ⊗ G) ◁ i) (snd (G ⊗ G) Z) (snd (G ⊗ G) W) i := by
    refine ⟨⟨whiskerLeft_snd _ _⟩, ⟨Limits.PullbackCone.IsLimit.mk _
      (fun s => lift (s.fst ≫ fst (G ⊗ G) W) s.snd) ?_ ?_ ?_⟩⟩
    · intro s
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
        exact s.condition.symm
    · intro s
      rw [lift_snd]
    · intro s n h₁ h₂
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, ← h₁, Category.assoc, whiskerLeft_fst]
      · rw [lift_snd]
        exact h₂
  have hrq : ∀ V : Over S, ((α_ G G V).hom ≫ snd G (G ⊗ V)) ≫ snd G V = snd (G ⊗ G) V :=
    fun V => by rw [Category.assoc, associator_hom_snd_snd]
  have hq : ∀ V : Over S, Flat ((Over.forget S).map (snd G V)) := fun V => by
    change Flat (Limits.pullback.snd G.hom V.hom)
    infer_instance
  refine ⟨?_, ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, hrq, hrq]
    exact (hsq.map (Over.forget S)).flip
  · have : IsIso ((Over.forget S).map (α_ G G W).hom) := inferInstance
    have h₁ : Flat ((Over.forget S).map ((α_ G G W).hom ≫ snd G (G ⊗ W))) := by
      rw [Functor.map_comp]
      exact MorphismProperty.comp_mem @Flat _ _ inferInstance (hq (G ⊗ W))
    exact MorphismProperty.comp_mem @Flat _ _ h₁ (hq W)

/-- Over plain schemes: a linearization-shaped isomorphism upstairs, satisfying the unit and
cocycle laws, descends through flat base change to one on the direct image with the same laws. -/
private theorem exists_laws_of_baseChange {X Y P Q V W : Scheme.{0}} (π : X ⟶ Y)
    [QuasiCompact π] [QuasiSeparated π] (a q : P ⟶ Y) (a' q' : Q ⟶ X) (kP : Q ⟶ P)
    (HA : IsPullback a' kP π a) (HQ : IsPullback q' kP π q) [Flat a] [Flat q]
    (u : Y ⟶ P) (u' : X ⟶ Q) (hu : u' ≫ kP = π ≫ u) (hua : u ≫ a = 𝟙 Y) (huq : u ≫ q = 𝟙 Y)
    (hua' : u' ≫ a' = 𝟙 X) (huq' : u' ≫ q' = 𝟙 X) (m b r : V ⟶ P) (m' b' r' : W ⟶ Q)
    (k : W ⟶ V) (hm : m' ≫ kP = k ≫ m) (hb : b' ≫ kP = k ≫ b) (hr : r' ≫ kP = k ≫ r)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (hma' : m' ≫ a' = b' ≫ a') (hbq' : b' ≫ q' = r' ≫ a') (hmq' : m' ≫ q' = r' ≫ q')
    (H : IsPullback (r' ≫ q') k π (r ≫ q)) [Flat (r ≫ q)] (M : X.Modules) [M.IsQuasicoherent]
    (φ : (pullback a').obj M ≅ (pullback q').obj M)
    (unit : (pullbackId X).inv.app M ≫ (pullbackCongr hua'.symm).hom.app M ≫
      (pullbackComp u' a').inv.app M ≫ (pullback u').map φ.hom ≫
      (pullbackComp u' q').hom.app M ≫ (pullbackCongr huq').hom.app M ≫
      (pullbackId X).hom.app M = 𝟙 M)
    (cocycle : (pullbackComp m' a').inv.app M ≫ (pullback m').map φ.hom ≫
        (pullbackComp m' q').hom.app M ≫ (pullbackCongr hmq').hom.app M =
      (pullbackCongr hma').hom.app M ≫ (pullbackComp b' a').inv.app M ≫
        (pullback b').map φ.hom ≫ (pullbackComp b' q').hom.app M ≫
        (pullbackCongr hbq').hom.app M ≫ (pullbackComp r' a').inv.app M ≫
        (pullback r').map φ.hom ≫ (pullbackComp r' q').hom.app M) :
    ∃ θ : (pullback a).obj ((pushforward π).obj M) ≅ (pullback q).obj ((pushforward π).obj M),
      (∀ (s : a' ≫ π = kP ≫ a) (t : kP ≫ q = q' ≫ π),
        ((pullbackComp a' π).hom.app ((pushforward π).obj M) ≫
            (pullbackCongr s).hom.app ((pushforward π).obj M) ≫
            (pullbackComp kP a).inv.app ((pushforward π).obj M) ≫
            (pullback kP).map θ.hom ≫
            (pullbackComp kP q).hom.app ((pushforward π).obj M) ≫
            (pullbackCongr t).hom.app ((pushforward π).obj M) ≫
            (pullbackComp q' π).inv.app ((pushforward π).obj M)) ≫
          (pullback q').map ((pullbackPushforwardAdjunction π).counit.app M) =
        (pullback a').map ((pullbackPushforwardAdjunction π).counit.app M) ≫ φ.hom) ∧
      ((pullbackId Y).inv.app ((pushforward π).obj M) ≫
        (pullbackCongr hua.symm).hom.app ((pushforward π).obj M) ≫
        (pullbackComp u a).inv.app ((pushforward π).obj M) ≫ (pullback u).map θ.hom ≫
        (pullbackComp u q).hom.app ((pushforward π).obj M) ≫
        (pullbackCongr huq).hom.app ((pushforward π).obj M) ≫
        (pullbackId Y).hom.app ((pushforward π).obj M) = 𝟙 ((pushforward π).obj M)) ∧
      ((pullbackComp m a).inv.app ((pushforward π).obj M) ≫ (pullback m).map θ.hom ≫
          (pullbackComp m q).hom.app ((pushforward π).obj M) ≫
          (pullbackCongr hmq).hom.app ((pushforward π).obj M) =
        (pullbackCongr hma).hom.app ((pushforward π).obj M) ≫
          (pullbackComp b a).inv.app ((pushforward π).obj M) ≫
          (pullback b).map θ.hom ≫ (pullbackComp b q).hom.app ((pushforward π).obj M) ≫
          (pullbackCongr hbq).hom.app ((pushforward π).obj M) ≫
          (pullbackComp r a).inv.app ((pushforward π).obj M) ≫
          (pullback r).map θ.hom ≫ (pullbackComp r q).hom.app ((pushforward π).obj M)) := by
  obtain ⟨θ, hθ⟩ := exists_iso_of_baseChange HA HQ M φ
  refine ⟨θ, ?_, ?_, ?_⟩
  · intro s t
    refine Eq.trans (congrArg (· ≫ _) ?_) hθ
    rw [pullbackCompIsoOfCommSq_hom_app, pullbackCompIsoOfCommSq_inv_app]
    simp [pullbackCongr]
  · exact unitLaw_of_baseChange π a q a' q' kP HA.toCommSq HQ.toCommSq u u' hu hua huq
      hua' huq' M θ.hom φ.hom hθ unit
  · exact cocycleLaw_of_baseChange π a q a' q' kP HA.toCommSq HQ.toCommSq m b r m' b' r'
      k hm hb hr hma hbq hmq hma' hbq' hmq' H M θ.hom φ.hom hθ cocycle

/-- `exists_pushforward_linearization`, with the two schemes written as underlying schemes of
objects over `S`, the form in which the action maps live. -/
private theorem pushforward_linearization_aux
    {S : Scheme.{0}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X Y : Scheme.{0}} (pX : X ⟶ S) (pY : Y ⟶ S) [ModObj G (Over.mk pX)] [ModObj G (Over.mk pY)]
    (π : (Over.forget S).obj (Over.mk pX) ⟶ (Over.forget S).obj (Over.mk pY)) (hπ : π ≫ pY = pX) [QuasiCompact π] [QuasiSeparated π]
    (Gπ : (Over.forget S).obj (G ⊗ Over.mk pX) ⟶ (Over.forget S).obj (G ⊗ Over.mk pY))
    (hjA : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX)) ≫ π =
      Gπ ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))
    (hjQ : Gπ ≫ (Over.forget S).map (snd G (Over.mk pY)) =
      (Over.forget S).map (snd G (Over.mk pX)) ≫ π)
    (hjF : Gπ ≫ (fst G (Over.mk pY)).left = (fst G (Over.mk pX)).left)
    (M : ((Over.forget S).obj (Over.mk pX)).Modules) [M.IsQuasicoherent]
    (lin : CoherentLinearizationGeneral (G := G) pX M)
    (hE : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward π).obj M)) :
    ∃ linE : CoherentLinearizationGeneral (G := G) pY ((Scheme.Modules.pushforward π).obj M),
      ((Scheme.Modules.pullbackComp
            ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX))) π).hom.app
              ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullbackComp Gπ
            ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))).inv.app
              ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullback Gπ).map linE.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp Gπ
            ((Over.forget S).map (snd G (Over.mk pY)))).hom.app
              ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullbackComp
            ((Over.forget S).map (snd G (Over.mk pX))) π).inv.app
              ((Scheme.Modules.pushforward π).obj M)) ≫
        (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pX)))).map
          ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M) =
      (Scheme.Modules.pullback
          ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX)))).map
          ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M) ≫
        lin.pullbackIso.hom := by
  let i : Over.mk pX ⟶ Over.mk pY := Over.homMk π hπ
  have hGπ : Gπ ≫ (G ⊗ Over.mk pY).hom = (G ⊗ Over.mk pX).hom := by
    calc Gπ ≫ (G ⊗ Over.mk pY).hom
        = Gπ ≫ (snd G (Over.mk pY)).left ≫ pY :=
          congrArg (Gπ ≫ ·) (Over.w (snd G (Over.mk pY))).symm
      _ = (Gπ ≫ (snd G (Over.mk pY)).left) ≫ pY := (Category.assoc _ _ _).symm
      _ = ((snd G (Over.mk pX)).left ≫ π) ≫ pY := congrArg (· ≫ pY) hjQ
      _ = (snd G (Over.mk pX)).left ≫ pX := by
          rw [Category.assoc]; exact congrArg ((snd G (Over.mk pX)).left ≫ ·) hπ
      _ = (G ⊗ Over.mk pX).hom := Over.w (snd G (Over.mk pX))
  have hG : (G ◁ i).left = Gπ := by
    have h : (Over.homMk Gπ hGπ : G ⊗ Over.mk pX ⟶ G ⊗ Over.mk pY) = G ◁ i := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerLeft_fst]
        apply Over.OverMorphism.ext
        exact hjF
      · rw [whiskerLeft_snd]
        apply Over.OverMorphism.ext
        exact hjQ
    exact (congrArg CommaMorphism.left h).symm
  have hsm : ModObj.smul (M := G) (X := Over.mk pX) ≫ i =
      (G ◁ i) ≫ ModObj.smul (M := G) (X := Over.mk pY) := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, hG]
    exact hjA
  have : IsModHom G i := ⟨hsm⟩
  obtain ⟨sqQ, sqA, flatQ, flatA⟩ := equivariantActionSquares (G := G) i
  rw [hG] at sqQ sqA
  -- the maps of both actions, as variables with their defining equations
  obtain ⟨a, ha⟩ : ∃ a : (Over.forget S).obj (G ⊗ Over.mk pY) ⟶ (Over.forget S).obj (Over.mk pY),
      a = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (Over.forget S).obj (G ⊗ Over.mk pY) ⟶ (Over.forget S).obj (Over.mk pY),
      q = (Over.forget S).map (snd G (Over.mk pY)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : (Over.forget S).obj (Over.mk pY) ⟶ (Over.forget S).obj (G ⊗ Over.mk pY),
      u = (Over.forget S).map ((λ_ (Over.mk pY)).inv ≫ (η[G] ▷ (Over.mk pY))) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pY) ⟶
      (Over.forget S).obj (G ⊗ Over.mk pY),
      m = (Over.forget S).map (μ[G] ▷ (Over.mk pY)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pY) ⟶
      (Over.forget S).obj (G ⊗ Over.mk pY),
      b = (Over.forget S).map
        ((α_ G G (Over.mk pY)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk pY))) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pY) ⟶
      (Over.forget S).obj (G ⊗ Over.mk pY),
      r = (Over.forget S).map ((α_ G G (Over.mk pY)).hom ≫ snd G (G ⊗ (Over.mk pY))) :=
    ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : (Over.forget S).obj (G ⊗ Over.mk pX) ⟶
      (Over.forget S).obj (Over.mk pX),
      a' = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX)) := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : (Over.forget S).obj (G ⊗ Over.mk pX) ⟶
      (Over.forget S).obj (Over.mk pX),
      q' = (Over.forget S).map (snd G (Over.mk pX)) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : (Over.forget S).obj (Over.mk pX) ⟶
      (Over.forget S).obj (G ⊗ Over.mk pX),
      u' = (Over.forget S).map ((λ_ (Over.mk pX)).inv ≫ (η[G] ▷ (Over.mk pX))) := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pX) ⟶
      (Over.forget S).obj (G ⊗ Over.mk pX),
      m' = (Over.forget S).map (μ[G] ▷ (Over.mk pX)) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pX) ⟶
      (Over.forget S).obj (G ⊗ Over.mk pX),
      b' = (Over.forget S).map
        ((α_ G G (Over.mk pX)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk pX))) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r' : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pX) ⟶
      (Over.forget S).obj (G ⊗ Over.mk pX),
      r' = (Over.forget S).map ((α_ G G (Over.mk pX)).hom ≫ snd G (G ⊗ (Over.mk pX))) :=
    ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pX) ⟶
      (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pY),
      k = (Over.forget S).map ((G ⊗ G) ◁ i) := ⟨_, rfl⟩
  -- the group action identities on each side
  have hua : u ≫ a = 𝟙 ((Over.forget S).obj (Over.mk pY)) := by
    rw [hu, ha, ← Functor.map_comp, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  have huq : u ≫ q = 𝟙 ((Over.forget S).obj (Over.mk pY)) := by
    rw [hu, hq, ← Functor.map_comp, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd,
      CategoryTheory.Functor.map_id]
  have hua' : u' ≫ a' = 𝟙 ((Over.forget S).obj (Over.mk pX)) := by
    rw [hu', ha', ← Functor.map_comp, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  have huq' : u' ≫ q' = 𝟙 ((Over.forget S).obj (Over.mk pX)) := by
    rw [hu', hq', ← Functor.map_comp, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd,
      CategoryTheory.Functor.map_id]
  have hma : m ≫ a = b ≫ a := by
    rw [hm, ha, hb, ← Functor.map_comp, ← Functor.map_comp, ModObj.mul_smul_self, Category.assoc]
  have hbq : b ≫ q = r ≫ a := by
    rw [hb, hq, hr, ha, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, whiskerLeft_snd,
      Category.assoc]
  have hmq : m ≫ q = r ≫ q := by
    rw [hm, hq, hr, ← Functor.map_comp, ← Functor.map_comp, whiskerRight_snd, Category.assoc,
      associator_hom_snd_snd]
  have hma' : m' ≫ a' = b' ≫ a' := by
    rw [hm', ha', hb', ← Functor.map_comp, ← Functor.map_comp, ModObj.mul_smul_self,
      Category.assoc]
  have hbq' : b' ≫ q' = r' ≫ a' := by
    rw [hb', hq', hr', ha', ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
      whiskerLeft_snd, Category.assoc]
  have hmq' : m' ≫ q' = r' ≫ q' := by
    rw [hm', hq', hr', ← Functor.map_comp, ← Functor.map_comp, whiskerRight_snd, Category.assoc,
      associator_hom_snd_snd]
  -- the action maps of the two sides are compatible with `π`
  have eu : u' ≫ Gπ = π ≫ u := by
    have h : ((λ_ (Over.mk pX)).inv ≫ (η[G] ▷ Over.mk pX)) ≫ (G ◁ i) =
        i ≫ (λ_ (Over.mk pY)).inv ≫ (η[G] ▷ Over.mk pY) := by
      rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
    rw [hu', hu, ← hG]
    exact congrArg CommaMorphism.left h
  have em : m' ≫ Gπ = k ≫ m := by
    have h : (μ[G] ▷ Over.mk pX) ≫ (G ◁ i) = ((G ⊗ G) ◁ i) ≫ (μ[G] ▷ Over.mk pY) :=
      (whisker_exchange μ[G] i).symm
    rw [hm', hm, hk, ← hG]
    exact congrArg CommaMorphism.left h
  have eb : b' ≫ Gπ = k ≫ b := by
    have h : ((α_ G G (Over.mk pX)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk pX))) ≫
          (G ◁ i) =
        ((G ⊗ G) ◁ i) ≫ (α_ G G (Over.mk pY)).hom ≫
          (G ◁ ModObj.smul (M := G) (X := Over.mk pY)) := by
      rw [Category.assoc, ← whiskerLeft_comp, hsm, whiskerLeft_comp,
        associator_naturality_right_assoc]
    rw [hb', hb, hk, ← hG]
    exact congrArg CommaMorphism.left h
  have er : r' ≫ Gπ = k ≫ r := by
    have h : ((α_ G G (Over.mk pX)).hom ≫ snd G (G ⊗ Over.mk pX)) ≫ (G ◁ i) =
        ((G ⊗ G) ◁ i) ≫ (α_ G G (Over.mk pY)).hom ≫ snd G (G ⊗ Over.mk pY) := by
      rw [Category.assoc, ← whiskerLeft_snd, associator_naturality_right_assoc]
    rw [hr', hr, hk, ← hG]
    exact congrArg CommaMorphism.left h
  -- the cartesian squares and flatness
  have HQ : IsPullback q' Gπ π q := by
    rw [hq', hq]
    exact sqQ.flip
  have HA : IsPullback a' Gπ π a := by
    rw [ha', ha]
    exact sqA.flip
  have : Flat q := by
    rw [hq]
    exact flatQ
  have : Flat a := by
    rw [ha]
    exact flatA
  have H : IsPullback (r' ≫ q') k π (r ≫ q) := by
    rw [hr', hq', hr, hq, hk]
    exact (doubleProjection_square (G := G) i).1
  have : Flat (r ≫ q) := by
    rw [hr, hq]
    exact (doubleProjection_square (G := G) i).2
  -- the linearization of `M` over the variables
  obtain ⟨φ, hφ, unit, cocycle⟩ :=
    CoherentLinearizationGeneral.laws_of_eq pX ha' hq' hu' hm' hb' hr' hua' huq' hma' hbq' hmq'
      lin
  have eφ : HEq φ lin.pullbackIso :=
    hφ (fun _ _ ψ => HEq ψ lin.pullbackIso) HEq.rfl
  obtain ⟨θ, hθ, unitθ, cocycleθ⟩ := exists_laws_of_baseChange π a q a' q' Gπ HA HQ u u' eu
    hua huq hua' huq' m b r m' b' r' k em eb er hma hbq hmq hma' hbq' hmq' H M φ unit cocycle
  obtain ⟨linE, hlinE⟩ := CoherentLinearizationGeneral.exists_of_laws pY ha hq hu hm hb hr
    hua huq hma hbq hmq hE θ unitθ cocycleθ
  refine ⟨linE, ?_⟩
  have compat := hlinE (fun a₁ q₁ ψ =>
    ∀ (s : a' ≫ π = Gπ ≫ a₁) (t : Gπ ≫ q₁ = q' ≫ π),
      ((pullbackComp a' π).hom.app ((pushforward π).obj M) ≫
          (pullbackCongr s).hom.app ((pushforward π).obj M) ≫
          (pullbackComp Gπ a₁).inv.app ((pushforward π).obj M) ≫
          (pullback Gπ).map ψ.hom ≫
          (pullbackComp Gπ q₁).hom.app ((pushforward π).obj M) ≫
          (pullbackCongr t).hom.app ((pushforward π).obj M) ≫
          (pullbackComp q' π).inv.app ((pushforward π).obj M)) ≫
        (pullback q').map ((pullbackPushforwardAdjunction π).counit.app M) =
      (pullback a').map ((pullbackPushforwardAdjunction π).counit.app M) ≫ φ.hom) hθ
  subst ha'
  subst hq'
  obtain rfl := eq_of_heq eφ
  exact compat hjA hjQ

/-- **Pushforward of a linearization.** For an equivariant quasi-compact quasi-separated morphism
`π : X ⟶ Y` and a linearized quasi-coherent sheaf `M` on `X` with coherent direct image, the
direct image `π_* M` is linearized, and the counit `π^* π_* M ⟶ M` is compatible with the two
linearizations. -/
theorem exists_pushforward_linearization
    {S : Scheme.{0}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X Y : Scheme.{0}} (pX : X ⟶ S) (pY : Y ⟶ S) [ModObj G (Over.mk pX)] [ModObj G (Over.mk pY)]
    (π : X ⟶ Y) (hπ : π ≫ pY = pX) [QuasiCompact π] [QuasiSeparated π]
    (Gπ : (Over.forget S).obj (G ⊗ Over.mk pX) ⟶ (Over.forget S).obj (G ⊗ Over.mk pY))
    (hjA : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX)) ≫ π =
      Gπ ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))
    (hjQ : Gπ ≫ (Over.forget S).map (snd G (Over.mk pY)) =
      (Over.forget S).map (snd G (Over.mk pX)) ≫ π)
    (hjF : Gπ ≫ (fst G (Over.mk pY)).left = (fst G (Over.mk pX)).left)
    (M : X.Modules) [M.IsQuasicoherent]
    (lin : CoherentLinearizationGeneral (G := G) pX M)
    (hE : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward π).obj M)) :
    ∃ linE : CoherentLinearizationGeneral (G := G) pY ((Scheme.Modules.pushforward π).obj M),
      ((Scheme.Modules.pullbackComp
            ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX))) π).hom.app
              ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullbackComp Gπ
            ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))).inv.app
              ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullback Gπ).map linE.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp Gπ
            ((Over.forget S).map (snd G (Over.mk pY)))).hom.app
              ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app ((Scheme.Modules.pushforward π).obj M) ≫
          (Scheme.Modules.pullbackComp
            ((Over.forget S).map (snd G (Over.mk pX))) π).inv.app
              ((Scheme.Modules.pushforward π).obj M)) ≫
        (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pX)))).map
          ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M) =
      (Scheme.Modules.pullback
          ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX)))).map
          ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M) ≫
        lin.pullbackIso.hom := by
  exact pushforward_linearization_aux pX pY π hπ Gπ hjA hjQ hjF M lin hE

end HodgeAtoms

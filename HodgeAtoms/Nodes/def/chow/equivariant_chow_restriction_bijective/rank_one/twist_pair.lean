module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.algebraic_roof_helpers
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- A torsor stays a torsor when the group acts through an isomorphism of groups. -/
theorem isFppfGTorsor_scalarRestriction {S : Scheme.{u}} {G H : Grp (Over S)} (φ : G ≅ H)
    {T E : Over S} [ModObj H.X E] (π : E ⟶ T) [IsFppfGTorsor (G := H.X) π] :
    @IsFppfGTorsor S G.X T E _ (Mod.scalarRestriction φ.hom.hom.hom E) π := by
  let act : ModObj G.X E := Mod.scalarRestriction φ.hom.hom.hom E
  have hs : γ[G.X, E] = φ.hom.hom.hom ▷ E ≫ γ[H.X, E] := rfl
  have h : γ[G.X, E] ≫ π = snd G.X E ≫ π := by
    rw [hs, Category.assoc, IsFppfGTorsor.actOver (G := H.X) (π := π), ← Category.assoc,
      whiskerRight_snd]
  have hφ : IsIso (φ.hom.hom.hom ▷ E) := by
    have : IsIso φ.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget (Over S)).map φ.hom))
    infer_instance
  have hl : IsIso (φ.hom.hom.hom ▷ E).left := by
    exact inferInstanceAs (IsIso ((Over.forget S).map (φ.hom.hom.hom ▷ E)))
  have e : fppfTorsorMap π h = (φ.hom.hom.hom ▷ E).left ≫
      fppfTorsorMap (G := H.X) π (IsFppfGTorsor.actOver (G := H.X) (π := π)) := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc]
      unfold fppfTorsorMap
      rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst, ← Over.comp_left, hs]
    · rw [Category.assoc]
      unfold fppfTorsorMap
      rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd, ← Over.comp_left, whiskerRight_snd]
  exact
    { actOver := h
      isFlat := IsFppfGTorsor.isFlat (G := H.X)
      isSurjective := IsFppfGTorsor.isSurjective (G := H.X)
      locallyOfFinitePresentation := IsFppfGTorsor.locallyOfFinitePresentation (G := H.X)
      isTorsorIso := by
        rw [e]
        infer_instance }

variable {K : Type u} [Field K] {r : ℕ}

local notation "S" => Spec (CommRingCat.of K)
local notation "T" => TauCeti.SplitTorus.groupScheme K (ULift (Fin r))

/-- A stable pair for a split torus, with the action twisted by an automorphism of the torus,
is again a stable pair, for any degree and dimension within its codimension. -/
theorem exists_twistedStablePair (φ : T ≅ T) {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := K) r v d) (hc : d' - v' < a.codim) :
    ∃ (c : EdidinGrahamStablePair (K := K) r v' d')
      (l : c.pair.torsorObject.E ≅ a.pair.torsorObject.E)
      (q : c.pair.quotient ≅ a.pair.quotient),
      letI := a.pair.torsorObject.act
      letI := c.pair.torsorObject.act
      c.codim = a.codim ∧ c.pair.dimension = a.pair.dimension ∧
      c.pair.torsorObject.π ≫ q.hom = l.hom ≫ a.pair.torsorObject.π ∧
      γ[(T).X, c.pair.torsorObject.E] ≫ l.hom =
        (φ.hom.hom.hom ⊗ₘ l.hom) ≫ γ[(T).X, a.pair.torsorObject.E] := by
  let V : Over S := Over.mk ((AffineSpace (ULift (Fin a.pair.dimension)) S) ↘ S)
  let P : @QuotientStackObj S (T).X V a.pair.quotient _ a.pair.action := a.pair.openTorsor
  letI actV : ModObj (T).X V := a.pair.action
  letI actE : ModObj (T).X P.E := P.act
  have torE : IsFppfGTorsor (G := (T).X) P.π := P.isTorsor
  have eqv : IsModHom (T).X P.eps := P.isEquivariant
  have torE' := isFppfGTorsor_scalarRestriction φ P.π
  have eqv' := Mod.scalarRestriction_hom φ.hom.hom.hom P.E V P.eps
  let p : EdidinGrahamGoodPair (T).X a.codim :=
    { dimension := a.pair.dimension
      action := Mod.scalarRestriction φ.hom.hom.hom V
      linear := edidinGrahamLinearAction_scalarRestriction T T φ.hom _ a.pair.action a.pair.linear
      quotient := a.pair.quotient
      separated := a.pair.separated
      finiteType := a.pair.finiteType
      quasiCompact := a.pair.quasiCompact
      openTorsor := @QuotientStackObj.mk S (T).X V a.pair.quotient _
        (Mod.scalarRestriction φ.hom.hom.hom V) P.E P.π
        (Mod.scalarRestriction φ.hom.hom.hom P.E) torE' P.eps eqv'
      isOpen := a.pair.isOpen
      codimension := a.pair.codimension }
  have : IsAffineHom (T).X.hom := inferInstance
  obtain ⟨b, hb⟩ := torsor_classifyingMap_exists (T).X p.quotient p.torsorObject
  refine ⟨⟨a.codim, hc, p, b, hb⟩, Iso.refl P.E, Iso.refl a.pair.quotient, rfl, rfl, ?_, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.comp_id _).trans ?_
    change φ.hom.hom.hom ▷ _ ≫ _ = (φ.hom.hom.hom ⊗ₘ 𝟙 _) ≫ _
    rw [tensorHom_id]
    rfl

end HodgeAtoms.Stack

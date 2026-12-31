module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.translation_equation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.transpose
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces_affine_flat
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.affine_base_change
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.action_projection_affine
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Coinduction of modules along the action of a flat affine group scheme
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Φ(" f ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism f hX hY

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackInGroupoids.{u}}
  {tB : StackInGroupoids.Hom X (schemeStack S)} (hX : IsDeligneMumford X)
  (a : DmStackGroupAction (G := G) X tB)
  (hU : IsDeligneMumford (groupSchemeActionProduct G (StackOver.mk X tB)).X)
  (hT : IsDeligneMumford (tripDom (G := G) tB))

set_option quotPrecheck false in
local notation "pr" => (groupSchemeActionProjectionPseudofunctor G (StackOver.mk X tB) :
  StackInGroupoids.Hom (groupSchemeActionProduct G (StackOver.mk X tB)).X X)

/-- The faces `(g h, x)` and `(h, x)` of the triple product have the same projection to `X`. -/
theorem actionFaces_proj : a.mulWhisker ≫ₛ pr = a.faceDrop ≫ₛ pr :=
  a.mulWhisker_snd.trans a.faceDrop_snd.symm

/-- The projection of the face `(g, h x)` of the triple product is the action on the face
`(h, x)`. -/
theorem actionFaces_mid : (a.assoc ≫ₛ a.actWhisker) ≫ₛ pr = a.faceDrop ≫ₛ a.smul :=
  equivariantLinearization_hbq S G a

/-- The action takes the same value on the faces `(g h, x)` and `(g, h x)` of the triple product. -/
theorem actionFaces_smul : a.mulWhisker ≫ₛ a.smul = (a.assoc ≫ₛ a.actWhisker) ≫ₛ a.smul :=
  a.mul_smul

/-- The translation equation: the map `ev : p^* J ⟶ a^* N` is equivariant for the map
`x : p^* J ⟶ a^* J`. -/
def IsActionTranslation {J N : Mod(X)}
    (x : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj J)
    (ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N) : Prop :=
  IsTranslationEquation hX hU hT (p := pr) (a := a.smul) (q := a.faceDrop)
    (b := a.assoc ≫ₛ a.actWhisker) (m := a.mulWhisker) rfl rfl (actionFaces_mid a) rfl
    (actionFaces_proj a) (actionFaces_smul a) x ev

theorem isActionTranslation_iff {J N : Mod(X)}
    (x : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj J)
    (ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N) :
    IsActionTranslation hX a hU hT x ev ↔
      IsTranslationEquation hX hU hT (p := pr) (a := a.smul) (q := a.faceDrop)
        (b := a.assoc ≫ₛ a.actWhisker) (m := a.mulWhisker) rfl rfl (actionFaces_mid a) rfl
        (actionFaces_proj a) (actionFaces_smul a) x ev := by
  unfold IsActionTranslation
  exact Iff.rfl

/-- The map `ev : p^* J ⟶ a^* N` on `G ×_S X` presents `J` as the module coinduced from `N`, with
respect to some choice of the quadruple product and its faces. -/
def IsActionCoinducedEvaluation {J N : Mod(X)}
    (ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N) : Prop :=
  ∃ (Q : StackInGroupoids.{u}) (hQ : IsDeligneMumford Q)
    (r m' b' n : StackInGroupoids.Hom Q (tripDom (G := G) tB))
    (c : StackInGroupoids.Hom Q (groupSchemeActionProduct G ⟨X, tB⟩).X)
    (h₂ : r ≫ₛ ((a.assoc ≫ₛ a.actWhisker) ≫ₛ a.smul) = c ≫ₛ pr),
    (r ≫ₛ (a.assoc ≫ₛ a.actWhisker) = b' ≫ₛ a.faceDrop ∧
      r ≫ₛ a.mulWhisker = m' ≫ₛ a.faceDrop ∧
      m' ≫ₛ (a.assoc ≫ₛ a.actWhisker) = b' ≫ₛ (a.assoc ≫ₛ a.actWhisker) ∧
      b' ≫ₛ a.mulWhisker = n ≫ₛ (a.assoc ≫ₛ a.actWhisker) ∧
      n ≫ₛ a.faceDrop = r ≫ₛ a.faceDrop ∧ n ≫ₛ a.mulWhisker = m' ≫ₛ a.mulWhisker ∧
      m' ≫ₛ (a.assoc ≫ₛ a.actWhisker) = c) ∧
    IsCoinducedModuleEvaluation hX hU hT hQ (q := a.faceDrop) (b := a.assoc ≫ₛ a.actWhisker)
      (r := r) (c := c) rfl rfl (actionFaces_mid a) rfl rfl h₂ rfl rfl ev

variable {hX a hU hT}

/-- A module isomorphic to a coinduced module is coinduced. -/
theorem IsActionCoinducedEvaluation.of_iso {J J' N : Mod(X)}
    {ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N}
    (h : IsActionCoinducedEvaluation hX a hU hT ev) (i : J' ≅ J) :
    IsActionCoinducedEvaluation hX a hU hT ((dmModulePullback pr hX hU).map i.hom ≫ ev) := by
  obtain ⟨Q, hQ, r, m', b', n, c, h₂, hf, hc⟩ := h
  exact ⟨Q, hQ, r, m', b', n, c, h₂, hf, hc.of_iso i⟩

/-- A module coinduced from `N` is coinduced from every module isomorphic to `N`. -/
theorem IsActionCoinducedEvaluation.comp_iso {J N N' : Mod(X)}
    {ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N}
    (h : IsActionCoinducedEvaluation hX a hU hT ev) (j : N ≅ N') :
    IsActionCoinducedEvaluation hX a hU hT (ev ≫ (dmModulePullback a.smul hX hU).map j.hom) := by
  obtain ⟨Q, hQ, r, m', b', n, c, h₂, hf, hc⟩ := h
  exact ⟨Q, hQ, r, m', b', n, c, h₂, hf, hc.comp_iso j⟩

/-- Maps to a coinduced module are maps from the pullback along the projection. -/
theorem IsActionCoinducedEvaluation.transpose {J N : Mod(X)}
    {ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N}
    (h : IsActionCoinducedEvaluation hX a hU hT ev) (M : Mod(X)) :
    Function.Bijective fun g : M ⟶ J => (dmModulePullback pr hX hU).map g ≫ ev := by
  obtain ⟨Q, hQ, r, m', b', n, c, h₂, hf, hc⟩ := h
  exact hc.transpose M

/-- Maps to the pullback of a coinduced module along the action are detected on the triple
product. -/
theorem IsActionCoinducedEvaluation.face {J N : Mod(X)}
    {ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N}
    (h : IsActionCoinducedEvaluation hX a hU hT ev) (M : Mod(X)) :
    Function.Bijective
      fun z : (dmModulePullback pr hX hU).obj M ⟶ (dmModulePullback a.smul hX hU).obj J =>
        dmModulePullbackHomTo hT hU hX a.faceDrop rfl rfl z ≫
          dmModulePullbackHomTo hT hU hX (a.assoc ≫ₛ a.actWhisker) (actionFaces_mid a) rfl ev := by
  obtain ⟨Q, hQ, r, m', b', n, c, h₂, hf, hc⟩ := h
  exact hc.face M

/-- A coinduced module carries a linearization for which the evaluation is equivariant. -/
theorem IsActionCoinducedEvaluation.exists_linearization {J N : Mod(X)}
    {ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N}
    (h : IsActionCoinducedEvaluation hX a hU hT ev) :
    ∃ x : DmStackModuleLinearization S G hX a hU hT J,
      IsActionTranslation hX a hU hT x.lin.hom ev := by
  obtain ⟨Q, hQ, r, m', b', n, c, h₂, ⟨hrb, hrm, hmb, hbm, hnq, hnm, hc'⟩, hc⟩ := h
  obtain ⟨s₀, s₁, s₂, i, ⟨h₀q, h₀b, h₀m⟩, ⟨h₁q, h₁b, h₁m⟩, ⟨h₂q, h₂b, h₂m⟩, hip, hia⟩ :=
    exists_actionDegeneracies a
  obtain ⟨x, hx, hu, hcoc⟩ := hc.exists_translation
    (actionFaces_proj a) (actionFaces_smul a) m' b' n hrb hrm hmb hbm hnq hnm hc'
    a.unitMap a.unitMap_snd a.one_smul s₀ s₁ s₂ i h₀q h₀b h₀m h₁q h₁b h₁m h₂q h₂b h₂m hip hia
  refine ⟨⟨x, ?_, ?_⟩, (isActionTranslation_iff hX a hU hT _ _).mpr
    ((isTranslationEquation_iff hX hU hT _ _ _ _ _ _ _ _).mpr hx)⟩
  · exact twoTermUnitLaw_of_pullbackHom_heq_id hX a hU x
      ((dmModulePullbackHomTo_heq hX hU hX a.unitMap a.unitMap_snd a.one_smul x.hom).symm.trans
        (heq_of_eq hu))
  · exact twoTermCocycleLaw_of_pullbackHom_heq hX a hU hT x rfl rfl rfl rfl rfl
      (actionFaces_mid a) HEq.rfl
      (dmModulePullbackHom_heq_of_homTo hT hU hX (actionFaces_smul a) (actionFaces_proj a) rfl
        (actionFaces_mid a) rfl rfl (actionFaces_mid a) x.inv hcoc)

/-- The linearizations of coinduced modules are natural for maps which come from maps of the
modules being coinduced. -/
theorem IsActionCoinducedEvaluation.naturality {J J' N N' : Mod(X)}
    {ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N}
    {ev' : (dmModulePullback pr hX hU).obj J' ⟶ (dmModulePullback a.smul hX hU).obj N'}
    (h : IsActionCoinducedEvaluation hX a hU hT ev')
    (x : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj J)
    (x' : (dmModulePullback pr hX hU).obj J' ⟶ (dmModulePullback a.smul hX hU).obj J')
    (hx : IsActionTranslation hX a hU hT x ev) (hx' : IsActionTranslation hX a hU hT x' ev')
    (δ : J ⟶ J') (d : N ⟶ N')
    (hδ : (dmModulePullback pr hX hU).map δ ≫ ev' =
      ev ≫ (dmModulePullback a.smul hX hU).map d) :
    (dmModulePullback pr hX hU).map δ ≫ x' = x ≫ (dmModulePullback a.smul hX hU).map δ := by
  obtain ⟨Q, hQ, r, m', b', n, c, h₂, hf, hc⟩ := h
  exact hc.translation_naturality (actionFaces_proj a) (actionFaces_smul a) x x'
    ((isTranslationEquation_iff hX hU hT _ _ _ _ _ _ _ _).mp
      ((isActionTranslation_iff hX a hU hT _ _).mp hx))
    ((isTranslationEquation_iff hX hU hT _ _ _ _ _ _ _ _).mp
      ((isActionTranslation_iff hX a hU hT _ _).mp hx'))
    δ d hδ

/-- For a coinduced module at most one map satisfies the translation equation. -/
theorem IsActionCoinducedEvaluation.translation_unique {J N : Mod(X)}
    {ev : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj N}
    (h : IsActionCoinducedEvaluation hX a hU hT ev)
    {x x' : (dmModulePullback pr hX hU).obj J ⟶ (dmModulePullback a.smul hX hU).obj J}
    (hx : IsActionTranslation hX a hU hT x ev) (hx' : IsActionTranslation hX a hU hT x' ev) :
    x = x' := by
  obtain ⟨Q, hQ, r, m', b', n, c, h₂, hf, hc⟩ := h
  exact hc.translation_unique ((isActionTranslation_iff hX a hU hT _ _).mp hx)
    ((isActionTranslation_iff hX a hU hT _ _).mp hx')

variable (hX a hU hT)

/-- The direct image along the projection of the pullback along the action, with the counit of the
adjunction, is the module coinduced from a quasi-coherent module. -/
theorem isActionCoinducedEvaluation_counit [Flat G.hom] [IsAffineHom G.hom]
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hN : N.IsQuasicoherent) :
    IsActionCoinducedEvaluation hX a hU hT
      (J := (Sheaf.moduleDirectImage Φ(pr, hX, hU)).obj ((dmModulePullback a.smul hX hU).obj N))
      (N := N)
      (by exact (dmModulePullbackAdj pr hX hU).counit.app
              ((dmModulePullback a.smul hX hU).obj N)) := by
  obtain ⟨r, m', b', n, c, comm, hf, hs₂, hr, hc⟩ := exists_quadruple_flat_square a
  obtain ⟨hs₁, hq, hb⟩ := action_flat_square a
  have hQ := groupSchemeActionProduct_isDeligneMumford ⟨G⟩
    ⟨_, ((a.assoc ≫ₛ a.actWhisker) ≫ₛ a.smul) ≫ₛ tB⟩ hT
  have hp : IsRepresentableWith affineOverTest.{u} (pr) := groupSchemeActionProjection_affineOverTest
  have hN' := dmModulePullback_isQuasicoherent a.smul hX hU N hN
  refine ⟨_, hQ, r, m', b', n, c, comm, hf, ⟨fun M => ?_, fun M => ?_, fun M => ?_⟩⟩
  · have e : (fun h : M ⟶ (Sheaf.moduleDirectImage Φ(pr, hX, hU)).obj
        ((dmModulePullback a.smul hX hU).obj N) => (dmModulePullback pr hX hU).map h ≫
          (dmModulePullbackAdj pr hX hU).counit.app ((dmModulePullback a.smul hX hU).obj N)) =
        ((dmModulePullbackAdj pr hX hU).homEquiv M ((dmModulePullback a.smul hX hU).obj N)).symm := by
      funext h
      rw [Adjunction.homEquiv_counit]
    rw [e]
    exact Equiv.bijective _
  · exact dmModulePullbackHomTo_transpose_bijective hX hU hU hT rfl rfl
      (actionFaces_mid a) rfl (actionFaces_mid a).symm _
      (affine_dmModulePullbackSquare_counit_bijective hU hX hT hU
        (actionFaces_mid a).symm hs₁ hp hq (actionMap_flat a) hb _ hN' _)
  · exact (dmModulePullbackHomTo_transpose_bijective hX hT hU hQ rfl comm rfl rfl comm _
      (affine_dmModulePullbackSquare_counit_bijective hU hX hQ hT comm hs₂ hp hr
        (representableFlat_vcomp _ _ hb (actionMap_flat a)) hc _ hN' _)).1

end HodgeAtoms

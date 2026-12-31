module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.isom_space_presentation

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Small Isom chart: over a scheme `D` in a big fppf site `B`, two objects of an algebraic
stack `𝒳` (given by `pointTrans`) have a universal isomorphism over a scheme `Z` in `B`
mapping to `D`, obtained from an étale presentation of the Isom space of a representation
of `h_D ×_{𝒳} h_D` supplied by the algebraic diagonal; every isomorphism over `M → D`
pulls back from the universal one after an étale surjective `c : M' → M` via `r : M' → Z`. -/
@[blueprint "def.stack_layer.stacks_bridge.small_isom_chart"]
theorem exists_small_isom_chart (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {Sbase : Scheme.{u}}
    (𝒳 : StackOver Sbase) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hAS : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    {D : Scheme.{u}} (hD : B.Contains D)
    (β₁ β₂ : 𝒳.X.toSchPseudofunctor.obj ⟨op D⟩) :
    ∃ (Z : Scheme.{u}) (_ : B.Contains Z) (w : Z ⟶ D)
      (γ : ((pointTrans 𝒳.X.toSchPseudofunctor D β₁).app ⟨op Z⟩).toFunctor.obj
            (mapObj w) ≅
          ((pointTrans 𝒳.X.toSchPseudofunctor D β₂).app ⟨op Z⟩).toFunctor.obj
            (mapObj w)),
      ∀ (M : Scheme.{u}) (q : M ⟶ D)
        (i : ((pointTrans 𝒳.X.toSchPseudofunctor D β₁).app ⟨op M⟩).toFunctor.obj
              (mapObj q) ≅
            ((pointTrans 𝒳.X.toSchPseudofunctor D β₂).app ⟨op M⟩).toFunctor.obj
              (mapObj q)),
        ∃ (M' : Scheme.{u}) (c : M' ⟶ M), Etale c ∧ Surjective c ∧
          ∃ r : M' ⟶ Z, r ≫ w = c ≫ q ∧ HEq (transpIso c i) (transpIso r γ) := by
  set a := pointTrans 𝒳.X.toSchPseudofunctor D β₁ with ha
  set b := pointTrans 𝒳.X.toSchPseudofunctor D β₂ with hb
  obtain ⟨R, -⟩ := (h𝒳.diagonal D a).2.2 D b
  obtain ⟨π, hπZ⟩ := exists_etalePresentation_isomSpace_contains B 𝒳 hAS hD a b R
  obtain ⟨iso, hisoHom, hisoInvBase⟩ := isomSpace_iso_isomPointwise R
  set u : R.isomSpace.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U) with hu
  set w : π.U ⟶ D := R.isomToBase.app (op π.U) u with hw
  obtain ⟨γ, hγ⟩ := hisoHom (op π.U) u
  refine ⟨π.U, hπZ, w, γ, ?_⟩
  intro M q i
  set t : R.isomSpace.obj (op M) :=
    iso.inv.app (op M) (⟨q, i⟩ : (isomPointwise a b).obj (op M)) with ht
  have htbase : R.isomToBase.app (op M) t = q := hisoInvBase (op M) q i
  have htiso : iso.hom.app (op M) t =
      (⟨q, i⟩ : (isomPointwise a b).obj (op M)) := by
    simp [ht]
  set g : yoneda.obj M ⟶ R.isomSpace := yonedaEquiv.symm t with hg
  have hgt : yonedaEquiv g = t := by rw [hg]; exact Equiv.apply_symm_apply _ _
  set hr := π.isEtaleAtlas.relativelyRepresentable with hhr
  set P := hr.pullback g with hP
  set c : P ⟶ M := hr.snd g with hc
  set r : P ⟶ π.U := yonedaEquiv (hr.fst g) with hrdef
  set s' : R.isomSpace.obj (op P) := π.a.app (op P) r with hs'
  have hs'r : s' = R.isomSpace.map r.op u := by
    have h := map_yonedaEquiv π.a r
    rw [yonedaEquiv_apply] at h
    exact h.symm
  have hs'c : s' = R.isomSpace.map c.op t := by
    have hw' := congrArg yonedaEquiv (hr.w g)
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map] at hw'
    have hgapp : g.app (op P) c = R.isomSpace.map c.op t := by
      rw [← hgt]
      exact (map_yonedaEquiv g c).symm
    rw [hgapp, ← hrdef] at hw'
    exact hw'
  have hbase' : R.isomToBase.app (op P) s' = r ≫ w := by
    simp [hs'r, ← hw]
  have hbase'' : R.isomToBase.app (op P) s' = c ≫ q := by
    simp [hs'c, htbase]
  have hwq : r ≫ w = c ≫ q := hbase'.symm.trans hbase''
  have e1 : iso.hom.app (op P) s' =
      (⟨r ≫ w, transpIso r γ⟩ : (isomPointwise a b).obj (op P)) := by
    have hnat := NatTrans.naturality_apply iso.hom r.op u
    rw [hγ] at hnat
    rw [hs'r]
    exact hnat
  have e2 : iso.hom.app (op P) s' =
      (⟨c ≫ q, transpIso c i⟩ : (isomPointwise a b).obj (op P)) := by
    have hnat := NatTrans.naturality_apply iso.hom c.op t
    rw [htiso] at hnat
    rw [hs'c]
    exact hnat
  have hpair : (⟨r ≫ w, transpIso r γ⟩ : (isomPointwise a b).obj (op P)) =
      (⟨c ≫ q, transpIso c i⟩ : (isomPointwise a b).obj (op P)) :=
    e1.symm.trans e2
  refine ⟨P, c, π.isEtaleAtlas.etale_snd g, π.isEtaleAtlas.surjective_snd g, r, hwq, ?_⟩
  exact (Sigma.ext_iff.mp hpair).2.symm

end HodgeAtoms.Stack.StacksBridge

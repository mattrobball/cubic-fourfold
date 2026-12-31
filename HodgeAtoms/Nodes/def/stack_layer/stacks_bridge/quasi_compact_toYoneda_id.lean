module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etale_points_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactPointSpace
import StacksFrontier.AlgebraicGeometry.Spaces.PointsOfPullback
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresentable
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import StacksFrontier.AlgebraicGeometry.Descent.ClosedImmersionEtaleDescent
public import Mathlib.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.api
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

/-- The common refinement can be taken at an actual point of the fibre product.
The two field maps are those induced by the canonical residue-field point. -/
@[blueprint "HodgeAtoms.Stack.StacksBridge.exists_field_common_tau"]
private theorem exists_field_common_residue {K L M : Type u} [Field K] [Field L] [Field M]
    (a : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of M))
    (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of M)) :
    ∃ x : ↥(pullback a b),
      let e := (pullback a b).fromSpecResidueField x
      (e ≫ pullback.fst a b) ≫ a = (e ≫ pullback.snd a b) ≫ b := by
  have hsurj : Surjective a :=
    ⟨fun _ ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  obtain ⟨x, -⟩ := (inferInstance : Surjective (pullback.snd a b)).surj
    (Classical.arbitrary (Spec (CommRingCat.of L)))
  refine ⟨x, ?_⟩
  simp only [Category.assoc, pullback.condition]

/-- Sections of an fppf sheaf are determined by restriction along a surjective étale
morphism. -/
private theorem injective_map_of_isSheaf_isEtaleSurjective {F : SchemePresheaf.{u}}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) {X Y : Scheme.{u}} (g : Y ⟶ X)
    [Etale g] [Surjective g] :
    Function.Injective (F.map g.op) := by
  have h2 := (isSheaf_iff_isSheaf_of_type _ _).mp hF
  have h3 := h2.isSheafFor _ (Precoverage.generate_mem_toGrothendieck
    g.singleton_mem_fppfPrecoverage)
  exact Presieve.isSeparatedFor_singleton.mp h3.isSeparatedFor

/-- Sections of an algebraic space over a field spectrum are determined by base change
along any field extension: descent along an étale atlas reduces to injectivity of
restriction of sections of schemes along field extensions. The map `Spec L ⟶ Spec K`
need not be fppf. -/
@[blueprint "field_triple_restriction_injective"]
theorem injective_map_specMap_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) (π : EtalePresentation F)
    {K L : Type u} [Field K] [Field L] (incl : K →+* L) :
    Function.Injective (F.map (Spec.map (CommRingCat.ofHom incl)).op) := by
  intro s t hst
  have hFsh : Presheaf.IsSheaf Scheme.fppfTopology F := hF.isSheaf
  set ts := yonedaEquiv.symm s with htsdef
  set tt := yonedaEquiv.symm t with httdef
  set Rs := π.isEtaleAtlas.relativelyRepresentable.pullback ts with hRsdef
  set snds := π.isEtaleAtlas.relativelyRepresentable.snd ts with hsndsdef
  set fsts := π.isEtaleAtlas.relativelyRepresentable.fst' ts with hfstsdef
  have hrep' : IsPullback (yoneda.map fsts) (yoneda.map snds) π.a ts :=
    π.isEtaleAtlas.relativelyRepresentable.isPullback' ts
  have hsurjs : Surjective snds := π.isEtaleAtlas.surjective_snd ts
  have hets : Etale snds := π.isEtaleAtlas.etale_snd ts
  set Rt := π.isEtaleAtlas.relativelyRepresentable.pullback tt with hRtdef
  set sndt := π.isEtaleAtlas.relativelyRepresentable.snd tt with hsndtdef
  set fstt := π.isEtaleAtlas.relativelyRepresentable.fst' tt with hfsttdef
  have hrep'' : IsPullback (yoneda.map fstt) (yoneda.map sndt) π.a tt :=
    π.isEtaleAtlas.relativelyRepresentable.isPullback' tt
  have hsurjt : Surjective sndt := π.isEtaleAtlas.surjective_snd tt
  have hett : Etale sndt := π.isEtaleAtlas.etale_snd tt
  set W := Limits.pullback snds sndt with hWdef
  have hinj1 : Function.Injective (F.map snds.op) := by
    haveI : Etale snds := hets
    haveI : Surjective snds := hsurjs
    exact injective_map_of_isSheaf_isEtaleSurjective hFsh snds
  have hinj2 : Function.Injective (F.map (Limits.pullback.fst snds sndt).op) := by
    haveI : Etale snds := hets
    haveI : Etale sndt := hett
    haveI : Surjective snds := hsurjs
    haveI : Surjective sndt := hsurjt
    exact injective_map_of_isSheaf_isEtaleSurjective hFsh (Limits.pullback.fst snds sndt)
  apply hinj1
  apply hinj2
  have happ : ∀ {X : Scheme.{u}} (h : X ⟶ Spec (CommRingCat.of K))
      (u : yoneda.obj (Spec (CommRingCat.of K)) ⟶ F),
      u.app _ h = F.map h.op (yonedaEquiv u) := by
    intro X h u
    rw [show yonedaEquiv u = u.app (op (Spec (CommRingCat.of K)))
        (𝟙 (Spec (CommRingCat.of K))) from rfl,
      ← NatTrans.naturality_apply u h.op (𝟙 (Spec (CommRingCat.of K)))]
    congr 1
  have e1 : ∀ {X : Scheme.{u}} (h : X ⟶ π.U), yonedaEquiv (yoneda.map h) = h := by
    intro X h
    rw [show yonedaEquiv (yoneda.map h) = (yoneda.map h).app (op X) (𝟙 X) from rfl,
      yoneda_map_app]
    exact Category.id_comp h
  have hL : F.map (Limits.pullback.fst snds sndt ≫ snds).op s
      = π.a.app _ (Limits.pullback.fst snds sndt ≫ fsts) := by
    have hs_eq : s = yonedaEquiv ts := (Equiv.apply_symm_apply yonedaEquiv s).symm
    rw [hs_eq, ← happ]
    calc ts.app _ (Limits.pullback.fst snds sndt ≫ snds)
        = yonedaEquiv (yoneda.map (Limits.pullback.fst snds sndt ≫ snds) ≫ ts) := by
          simp [yonedaEquiv_comp, yonedaEquiv, yoneda_map_app]
      _ = yonedaEquiv (yoneda.map (Limits.pullback.fst snds sndt ≫ fsts) ≫ π.a) := by
          congr 1
          simp only [yoneda.map_comp, Category.assoc, ← hrep'.w]
      _ = π.a.app _ (Limits.pullback.fst snds sndt ≫ fsts) := by
          simp [yonedaEquiv_comp, yonedaEquiv, yoneda_map_app]
  have hR : F.map (Limits.pullback.snd snds sndt ≫ sndt).op t
      = π.a.app _ (Limits.pullback.snd snds sndt ≫ fstt) := by
    have ht_eq : t = yonedaEquiv tt := (Equiv.apply_symm_apply yonedaEquiv t).symm
    rw [ht_eq, ← happ]
    calc tt.app _ (Limits.pullback.snd snds sndt ≫ sndt)
        = yonedaEquiv (yoneda.map (Limits.pullback.snd snds sndt ≫ sndt) ≫ tt) := by
          simp [yonedaEquiv_comp, yonedaEquiv, yoneda_map_app]
      _ = yonedaEquiv (yoneda.map (Limits.pullback.snd snds sndt ≫ fstt) ≫ π.a) := by
          congr 1
          simp only [yoneda.map_comp, Category.assoc, ← hrep''.w]
      _ = π.a.app _ (Limits.pullback.snd snds sndt ≫ fstt) := by
          simp [yonedaEquiv_comp, yonedaEquiv, yoneda_map_app]
  have hchart : π.a.app (op W) (Limits.pullback.fst snds sndt ≫ fsts)
      = π.a.app (op W) (Limits.pullback.snd snds sndt ≫ fstt) := by
    set WL := Limits.pullback (Limits.pullback.fst snds sndt ≫ snds)
      (Spec.map (CommRingCat.ofHom incl)) with hWLdef
    set bc := Limits.pullback.fst (Limits.pullback.fst snds sndt ≫ snds)
      (Spec.map (CommRingCat.ofHom incl)) with hbcdef
    set bcL := Limits.pullback.snd (Limits.pullback.fst snds sndt ≫ snds)
      (Spec.map (CommRingCat.ofHom incl)) with hbcLdef
    have happL1 : π.a.app (op WL) (bc ≫ (Limits.pullback.fst snds sndt ≫ fsts))
        = F.map bcL.op (F.map (Spec.map (CommRingCat.ofHom incl)).op s) := by
      calc π.a.app _ (bc ≫ (Limits.pullback.fst snds sndt ≫ fsts))
          = yonedaEquiv (yoneda.map (bc ≫ (Limits.pullback.fst snds sndt ≫ fsts)) ≫ π.a) := by
            simp [hWLdef, yonedaEquiv_comp, yonedaEquiv, yoneda_map_app]
        _ = yonedaEquiv (yoneda.map (bc ≫ (Limits.pullback.fst snds sndt ≫ snds)) ≫ ts) := by
            congr 1
            simp only [yoneda.map_comp, Category.assoc, ← hrep'.w]
        _ = ts.app _ (bc ≫ (Limits.pullback.fst snds sndt ≫ snds)) := by
            simp [yonedaEquiv_comp, yonedaEquiv, yoneda_map_app]
        _ = F.map (bc ≫ (Limits.pullback.fst snds sndt ≫ snds)).op s := by
            rw [happ]
            congr 1
            exact Equiv.apply_symm_apply yonedaEquiv s
        _ = F.map bcL.op (F.map (Spec.map (CommRingCat.ofHom incl)).op s) := by
            rw [show bc ≫ (Limits.pullback.fst snds sndt ≫ snds)
                = bcL ≫ Spec.map (CommRingCat.ofHom incl) from Limits.pullback.condition]
            simp only [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp,
              types_comp_apply]
    have happL2 : π.a.app (op WL) (bc ≫ (Limits.pullback.snd snds sndt ≫ fstt))
        = F.map bcL.op (F.map (Spec.map (CommRingCat.ofHom incl)).op t) := by
      calc π.a.app _ (bc ≫ (Limits.pullback.snd snds sndt ≫ fstt))
          = yonedaEquiv (yoneda.map (bc ≫ (Limits.pullback.snd snds sndt ≫ fstt)) ≫ π.a) := by
            simp [hWLdef, yonedaEquiv_comp, yonedaEquiv, yoneda_map_app]
        _ = yonedaEquiv (yoneda.map (bc ≫ (Limits.pullback.snd snds sndt ≫ sndt)) ≫ tt) := by
            congr 1
            simp only [yoneda.map_comp, Category.assoc, ← hrep''.w]
        _ = tt.app _ (bc ≫ (Limits.pullback.snd snds sndt ≫ sndt)) := by
            simp [yonedaEquiv_comp, yonedaEquiv, yoneda_map_app]
        _ = F.map (bc ≫ (Limits.pullback.snd snds sndt ≫ sndt)).op t := by
            rw [happ]
            congr 1
            exact Equiv.apply_symm_apply yonedaEquiv t
        _ = F.map bcL.op (F.map (Spec.map (CommRingCat.ofHom incl)).op t) := by
            rw [show bc ≫ (Limits.pullback.snd snds sndt ≫ sndt)
                = bcL ≫ Spec.map (CommRingCat.ofHom incl) from
              (congrArg (fun h => bc ≫ h)
                (Limits.pullback.condition (f := snds) (g := sndt))).symm.trans
                Limits.pullback.condition]
            simp only [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp,
              types_comp_apply]
    have happL : π.a.app (op WL) (bc ≫ (Limits.pullback.fst snds sndt ≫ fsts))
        = π.a.app (op WL) (bc ≫ (Limits.pullback.snd snds sndt ≫ fstt)) := by
      rw [happL1, hst]
      exact happL2.symm
    have hmor : yoneda.map (bc ≫ (Limits.pullback.fst snds sndt ≫ fsts)) ≫ π.a
        = yoneda.map (bc ≫ (Limits.pullback.snd snds sndt ≫ fstt)) ≫ π.a := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv, yoneda_map_app, Category.id_comp]
      exact happL
    set Rpair := π.isEtaleAtlas.relativelyRepresentable.pullback π.a with hRpairdef
    set fstp := π.isEtaleAtlas.relativelyRepresentable.fst' π.a with hfstpdef
    set sndp := π.isEtaleAtlas.relativelyRepresentable.snd π.a with hsndpdef
    have hrepp : IsPullback (yoneda.map fstp) (yoneda.map sndp) π.a π.a :=
      π.isEtaleAtlas.relativelyRepresentable.isPullback' π.a
    set γL : WL ⟶ Rpair := yoneda.preimage (hrepp.lift
      (yoneda.map (bc ≫ (Limits.pullback.fst snds sndt ≫ fsts)))
      (yoneda.map (bc ≫ (Limits.pullback.snd snds sndt ≫ fstt))) hmor) with hγLdef
    have hγLfst : γL ≫ fstp = bc ≫ (Limits.pullback.fst snds sndt ≫ fsts) := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, hrepp.lift_fst]
    have hγLsnd : γL ≫ sndp = bc ≫ (Limits.pullback.snd snds sndt ≫ fstt) := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, hrepp.lift_snd]
    haveI : Surjective (Spec.map (CommRingCat.ofHom incl)) :=
      ⟨fun x => ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim _ _⟩⟩
    haveI : QuasiCompact bc := by infer_instance
    haveI : Flat bc := by infer_instance
    haveI : Surjective bc := by infer_instance
    have hsh : Presieve.IsSheafFor (yoneda.obj Rpair) (.singleton bc) :=
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
        (Precoverage.generate_mem_toGrothendieck bc.singleton_mem_fpqcPrecoverage)
    have hcompat : ((Presieve.FamilyOfElements.singletonEquiv (yoneda.obj Rpair) bc).symm
        γL).Compatible := by
      show ∀ ⦃Y₁ Y₂ Z : Scheme.{u}⦄ (g₁ : Z ⟶ Y₁) (g₂ : Z ⟶ Y₂) ⦃f₁ : Y₁ ⟶ W⦄
          ⦃f₂ : Y₂ ⟶ W⦄ (h₁ : (Presieve.singleton bc) f₁) (h₂ : (Presieve.singleton bc) f₂),
          g₁ ≫ f₁ = g₂ ≫ f₂ →
          (yoneda.obj Rpair).map g₁.op (((Presieve.FamilyOfElements.singletonEquiv
            (yoneda.obj Rpair) bc).symm γL) f₁ h₁)
          = (yoneda.obj Rpair).map g₂.op (((Presieve.FamilyOfElements.singletonEquiv
            (yoneda.obj Rpair) bc).symm γL) f₂ h₂)
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hgg
      cases h₁
      cases h₂
      show g₁ ≫ γL = g₂ ≫ γL
      apply yoneda.map_injective
      apply hrepp.hom_ext
      · calc yoneda.map (g₁ ≫ γL) ≫ yoneda.map fstp
            = yoneda.map (g₁ ≫ bc ≫ (Limits.pullback.fst snds sndt ≫ fsts)) := by
              rw [← yoneda.map_comp, Category.assoc, hγLfst]
          _ = yoneda.map (g₂ ≫ bc ≫ (Limits.pullback.fst snds sndt ≫ fsts)) := by
              rw [← Category.assoc, hgg, Category.assoc]
          _ = yoneda.map (g₂ ≫ γL) ≫ yoneda.map fstp := by
              rw [← hγLfst, ← Category.assoc, yoneda.map_comp]
      · calc yoneda.map (g₁ ≫ γL) ≫ yoneda.map sndp
            = yoneda.map (g₁ ≫ bc ≫ (Limits.pullback.snd snds sndt ≫ fstt)) := by
              rw [← yoneda.map_comp, Category.assoc, hγLsnd]
          _ = yoneda.map (g₂ ≫ bc ≫ (Limits.pullback.snd snds sndt ≫ fstt)) := by
              rw [← Category.assoc, hgg, Category.assoc]
          _ = yoneda.map (g₂ ≫ γL) ≫ yoneda.map sndp := by
              rw [← hγLsnd, ← Category.assoc, yoneda.map_comp]
    have hγ : ∃ γ : W ⟶ Rpair, bc ≫ γ = γL := by
      refine ⟨hsh.amalgamate _ hcompat, ?_⟩
      have hv := hsh.valid_glue hcompat bc (Presieve.singleton_self bc)
      rw [Presieve.FamilyOfElements.singletonEquiv_symm_apply_self] at hv
      show (yoneda.obj Rpair).map bc.op (hsh.amalgamate _ hcompat) = γL
      exact hv
    obtain ⟨γ, hγ⟩ := hγ
    calc π.a.app (op W) (Limits.pullback.fst snds sndt ≫ fsts)
        = π.a.app (op W) (γ ≫ fstp) := by
          have hg1eq : Limits.pullback.fst snds sndt ≫ fsts = γ ≫ fstp := by
            refine (CategoryTheory.cancel_epi bc).mp ?_
            rw [← Category.assoc bc γ fstp, hγ, hγLfst]
          rw [hg1eq]
      _ = π.a.app (op W) (γ ≫ sndp) := by
          have hmor2 : yoneda.map (γ ≫ fstp) ≫ π.a = yoneda.map (γ ≫ sndp) ≫ π.a := by
            simp only [yoneda.map_comp, Category.assoc, hrepp.w]
          have hcc := congrArg yonedaEquiv hmor2
          rw [yonedaEquiv_comp, yonedaEquiv_comp] at hcc
          simp only [e1] at hcc
          exact hcc
      _ = π.a.app (op W) (Limits.pullback.snd snds sndt ≫ fstt) := by
          have hg2eq : γ ≫ sndp = Limits.pullback.snd snds sndt ≫ fstt := by
            refine (CategoryTheory.cancel_epi bc).mp ?_
            rw [← Category.assoc bc γ sndp, hγ, hγLsnd]
          rw [hg2eq]
  simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.op_comp]
  rw [hL, Limits.pullback.condition, hR, hchart]

set_option maxHeartbeats 1600000 in
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.quasi_compact_toYoneda_id.0.HodgeAtoms.Stack.StacksBridge.key_lemma"]
private theorem quasiCompactToYonedaId_of_atlas (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj U.left.obj) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
    (A : Scheme.{u}) (hA : B.Contains A) (sA : A ⟶ U.left.obj) :
    CompactSpace (Points (pullback q (yoneda.map sA))) ↔
      Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B U.left.obj U.left.property
        (pullback (yoneda.map (Over.homMk (ObjectProperty.homMk sA) (by simp) :
            Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hA sA ⟶
              Over.mk (𝟙 (B.obj U.left.property))))
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) := by
  set πmap := yonedaEquiv (π.a ≫ q) with hπmapdef
  have hmap_eqv : ∀ {X Y : Scheme.{u}} (f : yoneda.obj X ⟶ yoneda.obj Y),
      yoneda.map (yonedaEquiv f) = f :=
    fun f => yonedaEquiv.injective (by rw [yonedaEquiv_yoneda_map])
  have pb_of_app : ∀ {C : Type (u + 1)} [Category.{u} C] {P X2 X3 X4 : Cᵒᵖ ⥤ Type u}
      {t : P ⟶ X2} {l : P ⟶ X3} {r : X2 ⟶ X4} {b : X3 ⟶ X4} (_w : t ≫ r = l ≫ b),
      (∀ T, IsPullback (t.app T) (l.app T) (r.app T) (b.app T)) → IsPullback t l r b := by
    intro C _ P X2 X3 X4 t l r b w h
    refine IsPullback.of_isLimit' ⟨w⟩ ?_
    apply evaluationJointlyReflectsLimits
    intro T
    refine IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ (h T).isLimit
    · exact cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · refine Cone.ext (Iso.refl _) ?_
      rintro (_ | _ | _)
      all_goals cat_disch
  have hπaq : π.a ≫ q = yoneda.map πmap := by
    rw [hπmapdef]
    exact (hmap_eqv _).symm
  set QA := pullback πmap sA with hQAdef
  have hQA : B.Contains QA := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπ hA
  set Qsite : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property :=
    Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hQA (pullback.fst πmap sA ≫ πmap) with hQsitedef
  set Asite : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property :=
    Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hA sA with hAsitedef
  set aA : Asite ⟶ Over.mk (𝟙 (B.obj U.left.property)) :=
    Over.homMk (ObjectProperty.homMk sA : B.obj hA ⟶ B.obj U.left.property) (by
      show (ObjectProperty.homMk sA : B.obj hA ⟶ B.obj U.left.property) ≫ 𝟙 _ =
        (ObjectProperty.homMk sA : B.obj hA ⟶ B.obj U.left.property)
      simp) with haAdef
  set PsiteA := pullback (yoneda.map aA)
    (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor) with hPsiteAdef
  have hPsiteA_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property PsiteA :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B U.left.obj U.left.property (yoneda.map aA)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda _ _ _ _) hG (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda _ _ _ _)
  set ατA : yoneda.obj QA ⟶ pullback q (yoneda.map sA) :=
    pullback.lift (yoneda.map (pullback.fst πmap sA) ≫ π.a)
      (yoneda.map (pullback.snd πmap sA)) (by
        rw [Category.assoc, hπaq, ← yoneda.map_comp, ← yoneda.map_comp,
          pullback.condition]) with hατdef
  set y1 : (spaceRestriction B U.left.obj U.left.property F q).toFunctor.obj (op Qsite) :=
    ⟨F.map (pullback.fst πmap sA).op (yonedaEquiv π.a), by
      rw [mem_spaceRestriction_iff]
      show (ConcreteCategory.hom (q.app _))
          (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)) =
        pullback.fst πmap sA ≫ πmap
      simp [yonedaEquiv, hπmapdef]⟩ with hy1def
  have hterm : IsTerminal (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))) :=
    (Over.mkIdTerminal (X := B.obj U.left.property)).isTerminalObj yoneda _
  set sndQsiteMor : Qsite ⟶ Asite :=
    Over.homMk (ObjectProperty.homMk (pullback.snd πmap sA) :
        B.obj hQA ⟶ B.obj hA) (by
      show (ObjectProperty.homMk (pullback.snd πmap sA) : B.obj hQA ⟶ B.obj hA) ≫
          (ObjectProperty.homMk sA : B.obj hA ⟶ B.obj U.left.property) =
        (ObjectProperty.homMk (pullback.fst πmap sA ≫ πmap) :
          B.obj hQA ⟶ B.obj U.left.property)
      exact congrArg ObjectProperty.homMk pullback.condition.symm) with hsndQdef
  set αsiteA : yoneda.obj Qsite ⟶ pullback (yoneda.map aA)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor) :=
    pullback.lift (yoneda.map sndQsiteMor) (yonedaEquiv.symm y1) (hterm.hom_ext _ _)
      with hαsitedef
  have hαfst : IsPullback (yoneda.map (pullback.fst πmap sA)) ατA π.a
      (pullback.fst q (yoneda.map sA)) := by
    refine pb_of_app (by simp [hατdef]) (fun S => ?_)
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h : (yoneda.map (pullback.fst πmap sA) ≫ π.a).app S =
          (ατA ≫ pullback.fst q (yoneda.map sA)).app S := by
        congr 1
        simp [hατdef]
      simpa using h
    · intro a1 a2 ha
      obtain ⟨ha1, ha2⟩ := ha
      apply pullback.hom_ext
      · exact ha1
      · have h := congrArg ((pullback.snd q (yoneda.map sA)).app S) ha2
        simpa [← types_comp_apply, ← NatTrans.comp_app, hατdef] using h
    · intro b1 b2 hb
      set L : S.unop ⟶ QA := pullback.lift b1
        (yoneda.preimage (yonedaEquiv.symm b2 ≫ pullback.snd q (yoneda.map sA))) (by
          apply yoneda.map_injective
          simp only [Functor.map_comp, yoneda.map_preimage, ← hπaq, hmap_eqv]
          rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← Category.assoc]
          congr 1
          apply yonedaEquiv.injective
          simp [yonedaEquiv, hb]) with hLdef
      refine ⟨L, ?_, ?_⟩
      · simp [hLdef]
      · have hsymm_eq : yonedaEquiv.symm (ατA.app S L) = yonedaEquiv.symm b2 := by
          apply pullback.hom_ext
          · apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply, ← types_comp_apply, ← NatTrans.comp_app, hατdef,
              pullback.lift_fst, NatTrans.comp_app, types_comp_apply]
            change (ConcreteCategory.hom (π.a.app S)) (L ≫ pullback.fst πmap sA) = _
            rw [hLdef, pullback.lift_fst]
            exact hb
          · apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
              Equiv.apply_symm_apply, ← types_comp_apply, ← NatTrans.comp_app, hατdef,
              pullback.lift_snd, yoneda_map_app, hLdef]
            change (pullback.lift b1
                (yoneda.preimage (yonedaEquiv.symm b2 ≫ pullback.snd q (yoneda.map sA))) _) ≫
              pullback.snd πmap sA = _
            have hpre : yoneda.preimage (yonedaEquiv.symm b2 ≫ pullback.snd q (yoneda.map sA)) =
                yonedaEquiv (yonedaEquiv.symm b2 ≫ pullback.snd q (yoneda.map sA)) := by
              apply yoneda.map_injective
              rw [yoneda.map_preimage, hmap_eqv]
            rw [pullback.lift_snd, hpre, yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact yonedaEquiv.symm.injective hsymm_eq
  have hατ_etale : MorphismProperty.presheaf @Etale ατA := by
    refine MorphismProperty.relative.of_exists (F := yoneda) ?_
    intro T t
    set R := π.isEtaleAtlas.relativelyRepresentable.pullback
      (t ≫ pullback.fst q (yoneda.map sA)) with hRdef
    set sndR := π.isEtaleAtlas.relativelyRepresentable.snd
      (t ≫ pullback.fst q (yoneda.map sA)) with hsndRdef
    set fst'R := π.isEtaleAtlas.relativelyRepresentable.fst'
      (t ≫ pullback.fst q (yoneda.map sA)) with hfst'Rdef
    have hrep1 : fst'R ≫ πmap =
        sndR ≫ yonedaEquiv ((t ≫ pullback.fst q (yoneda.map sA)) ≫ q) := by
      apply yoneda.map_injective
      have h1 := congrArg (· ≫ q)
        (π.isEtaleAtlas.relativelyRepresentable.isPullback' (t ≫ pullback.fst q (yoneda.map sA))).w
      rw [Functor.map_comp, Functor.map_comp, ← hπaq, hmap_eqv,
        ← Category.assoc, ← Category.assoc, h1]
    have hrep2 : (sndR ≫ yoneda.preimage (t ≫ pullback.snd q (yoneda.map sA))) ≫ sA =
        sndR ≫ yonedaEquiv ((t ≫ pullback.fst q (yoneda.map sA)) ≫ q) := by
      rw [Category.assoc]
      apply congrArg (CategoryStruct.comp sndR)
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, hmap_eqv, Category.assoc, Category.assoc,
        pullback.condition]
    set mapQR : R ⟶ QA := pullback.lift fst'R
      (sndR ≫ yoneda.preimage (t ≫ pullback.snd q (yoneda.map sA)))
      (hrep1.trans hrep2.symm) with hmapQRdef
    have hpb : IsPullback (yoneda.map mapQR) (yoneda.map sndR) ατA t := by
      have haT'_fst : mapQR ≫ pullback.fst πmap sA = fst'R :=
        pullback.lift_fst _ _ _
      have haT'_snd : mapQR ≫ pullback.snd πmap sA =
          sndR ≫ yoneda.preimage (t ≫ pullback.snd q (yoneda.map sA)) :=
        pullback.lift_snd _ _ _
      have hcomm : yoneda.map mapQR ≫ ατA = yoneda.map sndR ≫ t := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, hατdef]
          rw [← Category.assoc (yoneda.map mapQR) (yoneda.map (pullback.fst πmap sA)) π.a,
            ← yoneda.map_comp, haT'_fst,
            (π.isEtaleAtlas.relativelyRepresentable.isPullback'
              (t ≫ pullback.fst q (yoneda.map sA))).w]
        · simp only [Category.assoc, pullback.lift_snd, hατdef]
          rw [← yoneda.map_comp, haT'_snd, Functor.map_comp, yoneda.map_preimage]
      refine pb_of_app hcomm (fun S => ?_)
      have hT := (π.isEtaleAtlas.relativelyRepresentable.isPullback'
        (t ≫ pullback.fst q (yoneda.map sA))).map ((evaluation _ _).obj S)
      rw [Types.isPullback_iff] at hT ⊢
      refine ⟨?_, ?_, ?_⟩
      · have h := congrArg (fun f : yoneda.obj R ⟶ pullback q (yoneda.map sA) => f.app S) hcomm
        simpa using h
      · intro a1 a2 ha
        obtain ⟨ha1, ha2⟩ := ha
        apply hT.2.1
        constructor
        · have h1' : a1 ≫ mapQR = a2 ≫ mapQR := ha1
          have h : a1 ≫ fst'R = a2 ≫ fst'R := by
            rw [← haT'_fst, ← Category.assoc, ← Category.assoc]
            exact congrArg (· ≫ pullback.fst πmap sA) h1'
          exact h
        · exact ha2
      · intro b1 b2 hb
        obtain ⟨κ, hk1, hk2⟩ := hT.2.2 (b1 ≫ pullback.fst πmap sA) b2 (by
          have hh := congrArg ((pullback.fst q (yoneda.map sA)).app S) hb
          rw [← types_comp_apply, ← NatTrans.comp_app, hατdef, pullback.lift_fst,
            NatTrans.comp_app] at hh
          simpa [NatTrans.comp_app] using hh)
        have hβ : b1 ≫ pullback.snd πmap sA =
            b2 ≫ yoneda.preimage (t ≫ pullback.snd q (yoneda.map sA)) := by
          apply yoneda.map_injective
          have h1 : yoneda.map b1 ≫ ατA = yoneda.map b2 ≫ t := by
            apply yonedaEquiv.injective
            simp [yonedaEquiv, hb]
          have h2 := congrArg (· ≫ pullback.snd q (yoneda.map sA)) h1
          simp only [hατdef, Category.assoc, pullback.lift_snd] at h2
          rw [← yoneda.map_comp,
            ← yoneda.map_preimage (t ≫ pullback.snd q (yoneda.map sA)), ← yoneda.map_comp] at h2
          exact h2
        refine ⟨κ, ?_, hk2⟩
        apply pullback.hom_ext
        · show κ ≫ mapQR ≫ pullback.fst πmap sA = b1 ≫ pullback.fst πmap sA
          rw [haT'_fst]
          exact hk1
        · show κ ≫ mapQR ≫ pullback.snd πmap sA = b1 ≫ pullback.snd πmap sA
          have hk2' : κ ≫ sndR = b2 := hk2
          rw [haT'_snd, ← Category.assoc, hk2']
          exact hβ.symm
    exact ⟨R, yoneda.map mapQR, sndR, hpb, π.isEtaleAtlas.etale_snd _⟩
  have hαsite_etale : Stacks.AlgebraicGeometry.Space.IsEtale B U.left.obj U.left.property αsiteA := by
    rw [Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda]
    haveI : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    haveI : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property)).RespectsIso :=
      MorphismProperty.RespectsIso.inverseImage _ _
    refine MorphismProperty.relative.of_exists (F := yoneda) ?_
    intro Tsite g
    set φ := yoneda.preimage (g ≫ pullback.fst (yoneda.map aA)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) with hφdef
    set τ2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite ⟶ A :=
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map φ with hτ2def
    have hτ2struct : τ2 ≫ sA = B.inclusion.map Tsite.hom := by
      have hφa : φ ≫ aA = Over.homMk Tsite.hom (by simp) :=
        (Over.mkIdTerminal (X := B.obj U.left.property)).hom_ext _ _
      have h := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map hφa
      simpa [hτ2def, haAdef, Functor.map_comp] using h
    set ssec := yonedaEquiv (g ≫ pullback.snd (yoneda.map aA)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) with hssecdef
    set R := π.isEtaleAtlas.relativelyRepresentable.pullback (yonedaEquiv.symm ssec.1)
      with hRdef
    set sndR := π.isEtaleAtlas.relativelyRepresentable.snd (yonedaEquiv.symm ssec.1)
      with hsndRdef
    set fst'R := π.isEtaleAtlas.relativelyRepresentable.fst' (yonedaEquiv.symm ssec.1)
      with hfst'Rdef
    have hrep : IsPullback (yoneda.map fst'R) (yoneda.map sndR) π.a
        (yonedaEquiv.symm ssec.1) :=
      π.isEtaleAtlas.relativelyRepresentable.isPullback' _
    have hmem : (ConcreteCategory.hom (q.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
          U.left.obj U.left.property).obj Tsite)))) ssec.1 =
        B.inclusion.map Tsite.hom :=
      (mem_spaceRestriction_iff B U.left.obj U.left.property F q (op Tsite) ssec.1).1 ssec.2
    have hsecq : (yonedaEquiv.symm ssec.1 : yoneda.obj
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F) ≫ q =
      yoneda.map (B.inclusion.map Tsite.hom) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
      exact hmem
    have e1 : fst'R ≫ πmap = sndR ≫ B.inclusion.map Tsite.hom := by
      apply yoneda.map_injective
      have h1 := congrArg (· ≫ q) hrep.w
      rw [Functor.map_comp, Functor.map_comp, ← hπaq, ← Category.assoc, h1,
        Category.assoc, hsecq]
    set mapQR : R ⟶ QA := pullback.lift fst'R (sndR ≫ τ2) (by
      rw [e1, Category.assoc, hτ2struct]) with hmapQRdef
    have hmonoR : Mono (pullback.lift fst'R sndR e1) := by
      refine ⟨fun {Z} {f g} h => ?_⟩
      have hT := hrep.map ((evaluation _ _).obj (op Z))
      rw [Types.isPullback_iff] at hT
      apply hT.2.1
      constructor
      · have h1 := congrArg (· ≫ pullback.fst πmap (B.inclusion.map Tsite.hom)) h
        simpa [← types_comp_apply, ← NatTrans.comp_app] using h1
      · have h2 := congrArg (· ≫ pullback.snd πmap (B.inclusion.map Tsite.hom)) h
        simpa [← types_comp_apply, ← NatTrans.comp_app] using h2
    obtain ⟨Rsite, ρ₀, εR, hεR⟩ := Stacks.AlgebraicGeometry.exists_mono_bigFppfOver
      (Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπ Tsite.left.property)
        (pullback.fst πmap (B.inclusion.map Tsite.hom) ≫ πmap))
      (pullback.lift fst'R sndR e1) hmonoR
    have hstructR : B.inclusion.map Rsite.hom = εR.hom ≫ fst'R ≫ πmap := by
      have h := congrArg B.inclusion.map (Over.w ρ₀)
      simp only [Functor.map_comp] at h
      have h2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ρ₀ ≫
          (pullback.fst πmap (B.inclusion.map Tsite.hom) ≫ πmap) =
          B.inclusion.map Rsite.hom := h
      rw [← hεR] at h2
      rw [← h2, Category.assoc,
        ← Category.assoc (pullback.lift fst'R sndR e1)
          (pullback.fst πmap (B.inclusion.map Tsite.hom)) πmap,
        pullback.lift_fst, ← Category.assoc]
    set fstRsiteMor : Rsite ⟶ Qsite :=
      Over.homMk (ObjectProperty.homMk (εR.hom ≫ mapQR) :
        B.obj Rsite.left.property ⟶ B.obj hQA) (by
        apply B.inclusion.map_injective
        show (εR.hom ≫ mapQR) ≫ (pullback.fst πmap sA ≫ πmap) =
          B.inclusion.map Rsite.hom
        rw [hstructR, Category.assoc,
          ← Category.assoc mapQR (pullback.fst πmap sA) πmap,
          show mapQR ≫ pullback.fst πmap sA = fst'R from pullback.lift_fst _ _ _]) with hfstRdef
    set sndRsiteMor : Rsite ⟶ Tsite :=
      Over.homMk (ObjectProperty.homMk (εR.hom ≫ sndR) :
        B.obj Rsite.left.property ⟶ B.obj Tsite.left.property) (by
        apply B.inclusion.map_injective
        simp only [Functor.map_comp]
        rw [hsndRdef]
        show (εR.hom ≫ sndR) ≫ B.inclusion.map Tsite.hom =
          B.inclusion.map Rsite.hom
        rw [hstructR, Category.assoc, ← e1]) with hsndRdef
    have hpb : IsPullback (yoneda.map fstRsiteMor) (yoneda.map sndRsiteMor) αsiteA g := by
      have hcomm : yoneda.map fstRsiteMor ≫ αsiteA = yoneda.map sndRsiteMor ≫ g := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, hαsitedef]
          rw [← yoneda.map_comp,
            ← yoneda.map_preimage (g ≫ pullback.fst (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor)),
            ← yoneda.map_comp]
          congr 1
          apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map_injective
          simp only [Functor.map_comp]
          show (εR.hom ≫ mapQR) ≫ pullback.snd πmap sA = (εR.hom ≫ sndR) ≫ τ2
          rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
        · apply (cancel_mono ((spaceRestriction B U.left.obj U.left.property F q).ι)).mp
          apply yonedaEquiv.injective
          have hrepw : (ConcreteCategory.hom (π.a.app
                (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite))))
              (εR.hom ≫ fst'R) =
              (ConcreteCategory.hom (F.map (εR.hom ≫ sndR).op)) ssec.1 := by
            have h := congrFun (congrArg (fun f => f.app
              (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite))) hrep.w) εR.hom
            rw [NatTrans.comp_app, NatTrans.comp_app] at h
            exact h
          rw [Category.assoc (yoneda.map fstRsiteMor) αsiteA
              (pullback.snd (yoneda.map aA)
                (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                  (spaceRestriction B U.left.obj U.left.property F q).toFunctor))]
          rw [show αsiteA ≫ pullback.snd (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor) =
              yonedaEquiv.symm y1 from pullback.lift_snd _ _ _]
          simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
          show ((yonedaEquiv.symm y1).app (op Rsite) fstRsiteMor).val =
            ((g ≫ pullback.snd (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app
              (op Rsite) sndRsiteMor).val
          show (ConcreteCategory.hom
              (F.map (εR.hom ≫ mapQR).op))
              (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)) = _
          calc (ConcreteCategory.hom (F.map (εR.hom ≫ mapQR).op))
                (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a))
              = (ConcreteCategory.hom
                  (F.map ((εR.hom ≫ mapQR) ≫ pullback.fst πmap sA).op))
                  (yonedaEquiv π.a) :=
                (CategoryTheory.ConcreteCategory.congr_hom
                  (F.map_comp (pullback.fst πmap sA).op (εR.hom ≫ mapQR).op)
                  (yonedaEquiv π.a)).symm
            _ = (ConcreteCategory.hom (F.map (εR.hom ≫ fst'R).op)) (yonedaEquiv π.a) := by
                rw [Category.assoc, pullback.lift_fst]
            _ = (ConcreteCategory.hom (F.map (εR.hom ≫ sndR).op)) ssec.1 := by
                rw [yonedaEquiv_apply,
                  ← NatTrans.naturality_apply π.a (εR.hom ≫ fst'R).op (𝟙 π.U)]
                simpa [yoneda_obj_map] using hrepw
            _ = ((g ≫ pullback.snd (yoneda.map aA)
                  (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                    (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app
                  (op Rsite) sndRsiteMor).val := by
                rw [show g ≫ pullback.snd (yoneda.map aA)
                    (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                      (spaceRestriction B U.left.obj U.left.property F q).toFunctor) =
                    yonedaEquiv.symm ssec from by
                    rw [hssecdef]; exact (Equiv.symm_apply_apply _ _).symm]
                rfl
      refine pb_of_app hcomm (fun Ssite => ?_)
      have hT := hrep.map ((evaluation _ _).obj
        (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Ssite.unop) : Schemeᵒᵖ))
      rw [Types.isPullback_iff] at hT ⊢
      refine ⟨?_, ?_, ?_⟩
      · have h := congrArg (fun f : yoneda.obj Rsite ⟶ pullback (yoneda.map aA)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor) =>
            f.app Ssite) hcomm
        simpa using h
      · intro a1 a2 ha
        obtain ⟨ha1, ha2⟩ := ha
        have h1' : a1 ≫ fstRsiteMor = a2 ≫ fstRsiteMor := ha1
        have h2' : a1 ≫ sndRsiteMor = a2 ≫ sndRsiteMor := ha2
        have hk1 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 ≫ εR.hom) ≫
              fst'R =
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 ≫ εR.hom) ≫ fst'R := by
          have h2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 ≫
              (εR.hom ≫ mapQR) =
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 ≫
                (εR.hom ≫ mapQR) := by
            have h := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map h1'
            simp only [Functor.map_comp] at h
            exact h
          have h := congrArg (· ≫ pullback.fst πmap sA) h2
          rwa [← Category.assoc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1)
              εR.hom mapQR,
            ← Category.assoc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2)
              εR.hom mapQR,
            Category.assoc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 ≫ εR.hom)
              mapQR (pullback.fst πmap sA),
            Category.assoc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 ≫ εR.hom)
              mapQR (pullback.fst πmap sA),
            show mapQR ≫ pullback.fst πmap sA = fst'R from pullback.lift_fst _ _ _] at h
        have hk2 : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 ≫ εR.hom) ≫
              sndR =
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 ≫ εR.hom) ≫ sndR := by
          have h2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 ≫
              (εR.hom ≫ sndR) =
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 ≫
                (εR.hom ≫ sndR) := by
            have h := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map h2'
            simp only [Functor.map_comp] at h
            exact h
          rwa [← Category.assoc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1)
              εR.hom sndR,
            ← Category.assoc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2)
              εR.hom sndR] at h2
        have hk : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 ≫ εR.hom =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 ≫ εR.hom :=
          hT.2.1 _ _ ⟨hk1, hk2⟩
        have hmk : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a1 =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map a2 :=
          (cancel_mono εR.hom).mp hk
        exact (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map_injective hmk
      · intro b1 b2 hb
        have hαfst_eq : αsiteA ≫ pullback.fst (yoneda.map aA)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor) =
            yoneda.map sndQsiteMor := pullback.lift_fst _ _ _
        have hbfst : b1 ≫ sndQsiteMor = b2 ≫ φ := by
          have h1 : (yoneda.map sndQsiteMor).app Ssite b1 =
              (yoneda.map φ).app Ssite b2 := by
            calc (yoneda.map sndQsiteMor).app Ssite b1
                = ((αsiteA ≫ pullback.fst (yoneda.map aA)
                    (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                      (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app
                    Ssite) b1 := by rw [hαfst_eq]
              _ = (pullback.fst (yoneda.map aA)
                    (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                      (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app
                    Ssite (αsiteA.app Ssite b1) := rfl
              _ = (pullback.fst (yoneda.map aA)
                    (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                      (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app
                    Ssite (g.app Ssite b2) :=
                  congrArg _ hb
              _ = ((g ≫ pullback.fst (yoneda.map aA)
                    (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                      (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app
                    Ssite) b2 := rfl
              _ = (yoneda.map φ).app Ssite b2 := by
                  rw [← yoneda.map_preimage (g ≫ pullback.fst _ _), ← hφdef]
          simpa [yoneda_map_app] using h1
        have hbsnd : (yonedaEquiv.symm y1).app Ssite b1 =
            (g ≫ pullback.snd (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app Ssite b2 := by
          have h := congrArg ((pullback.snd (yoneda.map aA)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app Ssite) hb
          rw [← types_comp_apply, ← NatTrans.comp_app, hαsitedef, pullback.lift_snd] at h
          exact h
        obtain ⟨κs, hk1, hk2⟩ := hT.2.2
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1 ≫
            pullback.fst πmap sA)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b2) (by
            have hgsnd : g ≫ pullback.snd (yoneda.map aA)
                (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                  (spaceRestriction B U.left.obj U.left.property F q).toFunctor) =
                yonedaEquiv.symm ssec := by
              rw [hssecdef]
              exact (Equiv.symm_apply_apply _ _).symm
            calc (ConcreteCategory.hom (π.a.app
                    (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Ssite.unop) : Schemeᵒᵖ)))
                  (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1) ≫
                    pullback.fst πmap sA)
                = (ConcreteCategory.hom
                    (F.map (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1) ≫
                      pullback.fst πmap sA).op)) (yonedaEquiv π.a) := by
                  have hnat := NatTrans.naturality_apply π.a
                    (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1) ≫
                      pullback.fst πmap sA).op (𝟙 π.U)
                  simpa [yonedaEquiv_apply] using hnat
              _ = (ConcreteCategory.hom
                    (F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1).op))
                    (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)) :=
                  CategoryTheory.ConcreteCategory.congr_hom
                    (F.map_comp (pullback.fst πmap sA).op
                      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1).op)
                    (yonedaEquiv π.a)
              _ = (ConcreteCategory.hom
                    (F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1).op))
                    y1.1 := rfl
              _ = ((yonedaEquiv.symm y1).app Ssite b1).1 :=
                  (congrArg Subtype.val (yonedaEquiv_symm_app_apply y1 Ssite b1)).symm
              _ = ((g ≫ pullback.snd (yoneda.map aA)
                    (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                      (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app
                    Ssite b2).1 :=
                  congrArg Subtype.val hbsnd
              _ = (ConcreteCategory.hom
                    (F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b2).op))
                    ssec.1 :=
                  (congrArg (fun f => (f.app Ssite b2).1) hgsnd).trans
                    (congrArg Subtype.val (yonedaEquiv_symm_app_apply ssec Ssite b2))
              _ = (ConcreteCategory.hom (((yonedaEquiv.symm ssec.1 : yoneda.obj
                      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Tsite) ⟶ F)).app
                    (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Ssite.unop) : Schemeᵒᵖ)))
                    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b2) := by
                  rfl)
        set κsite : Ssite.unop ⟶ Rsite :=
          Over.homMk (ObjectProperty.homMk (κs ≫ εR.inv) :
            B.obj Ssite.unop.left.property ⟶ B.obj Rsite.left.property) (by
            apply B.inclusion.map_injective
            show (κs ≫ εR.inv) ≫ B.inclusion.map Rsite.hom =
              B.inclusion.map Ssite.unop.hom
            have hk1' : κs ≫ fst'R =
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1 ≫
                  pullback.fst πmap sA := hk1
            rw [hstructR]
            simp only [← Category.assoc]
            rw [Category.assoc κs εR.inv εR.hom, Iso.inv_hom_id, Category.comp_id,
              hk1',
              Category.assoc ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1)
                (pullback.fst πmap sA) πmap]
            have h := congrArg B.inclusion.map (Over.w b1)
            simp only [Functor.map_comp] at h
            exact h) with hκsitedef
        have hmap_fst : mapQR ≫ pullback.fst πmap sA = fst'R :=
          pullback.lift_fst _ _ _
        have hmap_snd : mapQR ≫ pullback.snd πmap sA = sndR ≫ τ2 :=
          pullback.lift_snd _ _ _
        refine ⟨κsite, ?_, ?_⟩
        · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map_injective
          simp only [Functor.map_comp]
          show (κs ≫ εR.inv) ≫ (εR.hom ≫ mapQR) =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1
          rw [← Category.assoc (κs ≫ εR.inv) εR.hom mapQR,
            Category.assoc κs εR.inv εR.hom, Iso.inv_hom_id, Category.comp_id]
          apply pullback.hom_ext
          · rw [Category.assoc κs mapQR (pullback.fst πmap sA), hmap_fst]
            exact hk1
          · have hk2' : κs ≫ sndR =
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b2 := hk2
            rw [Category.assoc κs mapQR (pullback.snd πmap sA), hmap_snd,
              ← Category.assoc κs sndR τ2, hk2',
              show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b1 ≫
                  pullback.snd πmap sA =
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b2 ≫ τ2 from by
                have h := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map hbfst
                simp only [Functor.map_comp] at h
                exact h]
        · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map_injective
          simp only [Functor.map_comp]
          show (κs ≫ εR.inv) ≫ (εR.hom ≫ sndR) =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map b2
          rw [← Category.assoc (κs ≫ εR.inv) εR.hom sndR,
            Category.assoc κs εR.inv εR.hom, Iso.inv_hom_id, Category.comp_id]
          exact hk2
    haveI : Etale sndR := π.isEtaleAtlas.etale_snd _
    haveI : Etale εR.hom := inferInstance
    have het : Etale (εR.hom ≫ sndR) := inferInstance
    exact ⟨Rsite, yoneda.map fstRsiteMor, sndRsiteMor, hpb, het⟩
  have tau_cover_of_compact : CompactSpace (Points (pullback q (yoneda.map sA))) →
      ∃ S : Finset {U : QA.Opens // IsAffineOpen U},
        ∀ pt : Points (pullback q (yoneda.map sA)), ∃ W ∈ S, ∃ y : ↥W.val,
          pt = Points.map (yoneda.map (Scheme.Opens.ι W.val) ≫ ατA) (schemePoint W.val y) := by
    intro hcomp
    classical
    have hsurj : Function.Surjective (fun y : QA => Points.map ατA (schemePoint QA y)) := by
      intro pt
      obtain ⟨a, rfl⟩ := Points.exists_rep pt
      set S := a.S with hSdef
      set x₁ : F.obj (op S) := (pullback.fst q (yoneda.map sA)).app (op S) a.x with hx₁def
      set x₂ : S ⟶ A := (pullback.snd q (yoneda.map sA)).app (op S) a.x with hx₂def
      set t : yoneda.obj S ⟶ F := yonedaEquiv.symm x₁ with htdef
      set R := π.isEtaleAtlas.relativelyRepresentable.pullback t with hRdef
      set sndR := π.isEtaleAtlas.relativelyRepresentable.snd t with hsndRdef
      set fst'R := π.isEtaleAtlas.relativelyRepresentable.fst' t with hfst'Rdef
      have hrep' : IsPullback (yoneda.map fst'R) (yoneda.map sndR) π.a t :=
        π.isEtaleAtlas.relativelyRepresentable.isPullback' t
      have hsurjR : Surjective sndR := π.isEtaleAtlas.surjective_snd t
      obtain ⟨K₀, hK₀, ⟨e₀⟩⟩ := a.isSpecOfField
      haveI : Nontrivial K₀ := hK₀.nontrivial
      haveI : IsDomain K₀ := hK₀.isDomain
      obtain ⟨pt₀⟩ : Nonempty S := ⟨e₀.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
      obtain ⟨r, -⟩ := hsurjR.surj pt₀
      set ψ : Spec (R.residueField r) ⟶ π.U := R.fromSpecResidueField r ≫ fst'R with hψdef
      set φ : Spec (R.residueField r) ⟶ A := R.fromSpecResidueField r ≫ sndR ≫ x₂
        with hφdef
      have hψw : yoneda.map ψ ≫ π.a =
          yoneda.map (R.fromSpecResidueField r ≫ sndR) ≫ t := by
        simp only [hψdef, Functor.map_comp, ← Category.assoc, hrep'.w, Category.assoc]
      have h3 : ConcreteCategory.hom (q.app (op S)) x₁ = x₂ ≫ sA := by
        have hcond : pullback.fst q (yoneda.map sA) ≫ q =
            pullback.snd q (yoneda.map sA) ≫ yoneda.map sA := pullback.condition
        have h := congrArg (fun φ : (pullback q (yoneda.map sA)) ⟶ yoneda.obj U.left.obj =>
          φ.app (op S) a.x) hcond
        rw [hx₁def, hx₂def]
        simpa [NatTrans.comp_app, yoneda_map_app] using h
      have h2 : t ≫ q = yoneda.map (ConcreteCategory.hom (q.app (op S)) x₁) := by
        rw [htdef, ← hmap_eqv (yonedaEquiv.symm x₁ ≫ q), yonedaEquiv_comp,
          Equiv.apply_symm_apply]
      have hψπ : ψ ≫ πmap = (R.fromSpecResidueField r ≫ sndR) ≫
          ConcreteCategory.hom (q.app (op S)) x₁ := by
        apply yoneda.map_injective
        rw [Functor.map_comp, ← hπaq, ← Category.assoc, hψw, Category.assoc, h2,
          ← yoneda.map_comp]
      have hφs : φ ≫ sA = (R.fromSpecResidueField r ≫ sndR) ≫
          ConcreteCategory.hom (q.app (op S)) x₁ := by
        rw [hφdef, h3]
        simp only [Category.assoc]
      have hcompat : ψ ≫ πmap = φ ≫ sA := hψπ.trans hφs.symm
      set θ : Spec (R.residueField r) ⟶ QA := pullback.lift ψ φ hcompat with hθdef
      obtain ⟨ptκ⟩ : Nonempty (Spec (R.residueField r)) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
      refine ⟨θ ptκ, ?_⟩
      have hψapp : π.a.app (op (Spec (R.residueField r))) ψ =
          F.map (R.fromSpecResidueField r ≫ sndR).op x₁ := by
        have key : ∀ {Z : Scheme.{u}} (g : Z ⟶ π.U),
            π.a.app (op Z) g = yonedaEquiv (yoneda.map g ≫ π.a) :=
          fun g => by rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        rw [key ψ, hψw, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        exact yonedaEquiv_symm_app_apply _ _ _
      have hψapp2 : π.a.app (op (Spec (R.residueField r))) ψ =
          F.map (R.fromSpecResidueField r).op (F.map sndR.op x₁) := by
        rw [hψapp]
        simp only [op_comp, Functor.map_comp, types_comp_apply]
      have hnat1 : ∀ {Z : Scheme.{u}} (c0 : Z ⟶ Spec (R.residueField r)),
          π.a.app (op Z) (c0 ≫ ψ) =
            F.map c0.op (π.a.app (op (Spec (R.residueField r))) ψ) := by
        intro Z c0
        have h := NatTrans.naturality_apply π.a c0.op ψ
        simpa [yoneda_obj_map] using h
      show Points.map ατA (schemePoint QA (θ ptκ)) = Points.mk a
      rw [← schemePoint_map, ← pointsMap_comp]
      show Points.map (yoneda.map θ ≫ ατA)
          (Points.mk ⟨Spec ((Spec (R.residueField r)).residueField ptκ),
            ⟨(Spec (R.residueField r)).residueField ptκ, Field.toIsField _,
              ⟨Iso.refl _⟩⟩,
            (Spec (R.residueField r)).fromSpecResidueField ptκ⟩) = Points.mk a
      rw [Points.map_mk]
      apply Points.sound
      refine ⟨Spec ((Spec (R.residueField r)).residueField ptκ),
        ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
        (Spec (R.residueField r)).fromSpecResidueField ptκ ≫
          (R.fromSpecResidueField r ≫ sndR), ?_⟩
      have hαfst' : ατA ≫ pullback.fst q (yoneda.map sA) =
          yoneda.map (pullback.fst πmap sA) ≫ π.a := pullback.lift_fst _ _ _
      have hαsnd' : ατA ≫ pullback.snd q (yoneda.map sA) =
          yoneda.map (pullback.snd πmap sA) := pullback.lift_snd _ _ _
      have hb'fst : (yoneda.map θ ≫ ατA) ≫ pullback.fst q (yoneda.map sA) =
          yoneda.map ψ ≫ π.a := by
        rw [Category.assoc, hαfst', ← Category.assoc, ← yoneda.map_comp,
          show θ ≫ pullback.fst πmap sA = ψ from pullback.lift_fst _ _ _]
      have hb'snd : (yoneda.map θ ≫ ατA) ≫ pullback.snd q (yoneda.map sA) =
          yoneda.map φ := by
        rw [Category.assoc, hαsnd', ← yoneda.map_comp,
          show θ ≫ pullback.snd πmap sA = φ from pullback.lift_snd _ _ _]
      apply yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        show (pullback.fst q (yoneda.map sA)).app _
            ((pullback q (yoneda.map sA)).map (𝟙 _).op
              ((yoneda.map θ ≫ ατA).app _
                ((Spec (R.residueField r)).fromSpecResidueField ptκ))) =
          (pullback.fst q (yoneda.map sA)).app _
            ((pullback q (yoneda.map sA)).map
              ((Spec (R.residueField r)).fromSpecResidueField ptκ ≫
                (R.fromSpecResidueField r ≫ sndR)).op a.x)
        have hcomp1 : (pullback.fst q (yoneda.map sA)).app _
            ((yoneda.map θ ≫ ατA).app _
              ((Spec (R.residueField r)).fromSpecResidueField ptκ)) =
            ((yoneda.map θ ≫ ατA) ≫ pullback.fst q (yoneda.map sA)).app _
              ((Spec (R.residueField r)).fromSpecResidueField ptκ) := rfl
        have hcomp2 : ((yoneda.map ψ ≫ π.a).app _
            ((Spec (R.residueField r)).fromSpecResidueField ptκ)) =
            π.a.app _ (((Spec (R.residueField r)).fromSpecResidueField ptκ) ≫ ψ) := rfl
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hcomp1, hb'fst, hcomp2,
          ← hx₁def, op_id]
        simp only [op_comp, Functor.map_comp, types_comp_apply, ← hψapp2, ← hnat1]
        show F.map (𝟙 _) (π.a.app _
            (((Spec (R.residueField r)).fromSpecResidueField ptκ) ≫ ψ)) =
          π.a.app _ (((Spec (R.residueField r)).fromSpecResidueField ptκ) ≫ ψ)
        rw [CategoryTheory.Functor.map_id]
        rfl
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        show (pullback.snd q (yoneda.map sA)).app _
            ((pullback q (yoneda.map sA)).map (𝟙 _).op
              ((yoneda.map θ ≫ ατA).app _
                ((Spec (R.residueField r)).fromSpecResidueField ptκ))) =
          (pullback.snd q (yoneda.map sA)).app _
            ((pullback q (yoneda.map sA)).map
              ((Spec (R.residueField r)).fromSpecResidueField ptκ ≫
                (R.fromSpecResidueField r ≫ sndR)).op a.x)
        have hcomp1 : (pullback.snd q (yoneda.map sA)).app _
            ((yoneda.map θ ≫ ατA).app _
              ((Spec (R.residueField r)).fromSpecResidueField ptκ)) =
            ((yoneda.map θ ≫ ατA) ≫ pullback.snd q (yoneda.map sA)).app _
              ((Spec (R.residueField r)).fromSpecResidueField ptκ) := rfl
        have hcomp2 : ((yoneda.map φ).app _
            ((Spec (R.residueField r)).fromSpecResidueField ptκ)) =
            ((Spec (R.residueField r)).fromSpecResidueField ptκ) ≫ φ := rfl
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hcomp1, hb'snd, hcomp2,
          ← hx₂def, op_id]
        simp only [Functor.map_id, yoneda_obj_map, Quiver.Hom.unop_op, unop_id,
          Category.id_comp, hφdef, Category.assoc]
        rfl
    let 𝒜 := QA.affineOpenCover
    obtain ⟨σ, hσ⟩ := (@isCompact_univ _ _ hcomp).elim_finite_subcover
      (fun i => (fun y : QA => Points.map ατA (schemePoint QA y)) '' Set.range ⇑(𝒜.f i))
      (fun i => etale_points_isOpenMap ατA hατ_etale _ (𝒜.f i).opensRange.is_open')
      (fun pt _ => by
        obtain ⟨z, hz⟩ := hsurj pt
        exact Set.mem_iUnion.2 ⟨𝒜.idx z, ⟨z, 𝒜.covers z, hz⟩⟩)
    refine ⟨σ.image (fun i => ⟨(𝒜.f i).opensRange, isAffineOpen_opensRange _⟩), fun pt => ?_⟩
    obtain ⟨i, hiσ, z, hzrange, hzpt⟩ := Set.mem_iUnion₂.1 (hσ (Set.mem_univ pt))
    refine ⟨⟨(𝒜.f i).opensRange, isAffineOpen_opensRange _⟩,
      Finset.mem_image.2 ⟨i, hiσ, rfl⟩, ⟨z, hzrange⟩, ?_⟩
    rw [pointsMap_comp,
      schemePoint_map (Scheme.Opens.ι (𝒜.f i).opensRange) ⟨z, hzrange⟩]
    exact hzpt.symm
  have space_cover_of_compact : CompactSpace (Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property
        PsiteA) →
      ∃ S : Finset {U : QA.Opens // IsAffineOpen U},
        ∀ pt : Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property PsiteA, ∃ W ∈ S,
          ∃ y : Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property
              (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
                (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit
                  B.cutoff_isStrongPrelimit (Scheme.Opens.ι W.val) hQA)
                (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap))),
            pt = Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _
              (yoneda.map (Over.homMk (ObjectProperty.homMk (Scheme.Opens.ι W.val)) (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm)) ≫ αsiteA) y := by
    intro hcomp
    classical
    set ιW : ∀ W : {U : QA.Opens // IsAffineOpen U},
        Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
          (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
            (Scheme.Opens.ι W.val) hQA)
          (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap) ⟶ Qsite :=
      fun W => Over.homMk (ObjectProperty.homMk (Scheme.Opens.ι W.val))
        (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm) with hιWdef
    have hsurj : Function.Surjective
        (Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _ αsiteA) := by
      intro pt
      obtain ⟨p, rfl⟩ := Quot.exists_rep pt
      set Rsite := p.siteObject with hRsiteDef
      set r₀ : Rsite ⟶ Asite := (pullback.fst (yoneda.map aA)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app
          (op Rsite) p.value with hr₀def
      set x := (pullback.snd (yoneda.map aA)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app
          (op Rsite) p.value with hxdef
      have hcompat : (yoneda.map aA).app (op Rsite) r₀ =
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor).app
            (op Rsite) x := by
        have hcond : pullback.fst (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor) ≫
              yoneda.map aA =
            pullback.snd (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor) ≫
              Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor :=
          pullback.condition
        have h := congrArg (fun φ : PsiteA ⟶
            yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))) =>
          φ.app (op Rsite) p.value) hcond
        simpa [NatTrans.comp_app, hr₀def, hxdef] using h
      have hq : ConcreteCategory.hom (q.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme
          B U.left.obj U.left.property).obj Rsite))) x.1 = p.toBase :=
        (mem_spaceRestriction_iff B U.left.obj U.left.property F q
          (op Rsite) x.1).mp x.2
      have hmapr0 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map r₀ ≫ sA =
          ConcreteCategory.hom (q.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme
            B U.left.obj U.left.property).obj Rsite))) x.1 := by
        have h := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map hcompat
        rw [hq]
        exact h
      set t : yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite) ⟶ F :=
        yonedaEquiv.symm x.1 with htdef
      set R' := π.isEtaleAtlas.relativelyRepresentable.pullback t with hR'def
      set sndR := π.isEtaleAtlas.relativelyRepresentable.snd t with hsndRdef
      set fst'R := π.isEtaleAtlas.relativelyRepresentable.fst' t with hfst'Rdef
      have hrep' : IsPullback (yoneda.map fst'R) (yoneda.map sndR) π.a t :=
        π.isEtaleAtlas.relativelyRepresentable.isPullback' t
      have hsurjR : Surjective sndR := π.isEtaleAtlas.surjective_snd t
      haveI : Subsingleton ↥((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite) :=
        inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of p.carrier)))
      obtain ⟨r', -⟩ := hsurjR.surj (⟨⊥, Ideal.isPrime_bot (α := p.carrier)⟩ :
        ↥((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite))
      set 𝒜' := R'.affineOpenCover with h𝒜'def
      set U' := (𝒜'.f (𝒜'.idx r')).opensRange with hU'def
      have hr'U' : r' ∈ U'.carrier := 𝒜'.covers r'
      haveI : IsAffine U' := isAffineOpen_opensRange _
      haveI : QuasiCompact ((Scheme.Opens.ι U') ≫ sndR) := by
        refine ⟨fun V hV _ => ?_⟩
        have hV' : V = ∅ ∨ V = Set.univ := by
          by_cases h : V = ∅
          · exact Or.inl h
          · right
            obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
            apply Set.eq_univ_of_forall
            intro y
            rwa [Subsingleton.elim y x]
        rcases hV' with rfl | rfl
        · simp
        · simp only [Set.preimage_univ]
          exact isCompact_univ_iff.mpr (Scheme.compactSpace_of_isAffine _)
      haveI : Etale sndR := π.isEtaleAtlas.etale_snd t
      haveI : LocallyOfFiniteType ((Scheme.Opens.ι U') ≫ sndR) :=
        MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
      have hU'size : (Stacks.AlgebraicGeometry.Scheme.size (U' : Scheme.{u})) < B.cutoff :=
        Stacks.AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
          ((Scheme.Opens.ι U') ≫ sndR) p.contained
      obtain ⟨Λ, hΛfield, hΛcontained, ⟨wΛ⟩⟩ :=
        Stacks.AlgebraicGeometry.Space.exists_fieldSpec_of_isAffine B (U' : Scheme.{u}) ⟨r', hr'U'⟩ hU'size
      letI : Field Λ := hΛfield
      set mΛ : Spec (CommRingCat.of Λ) ⟶
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite :=
        wΛ ≫ (Scheme.Opens.ι U') ≫ sndR with hmΛdef
      set ψΛ : Spec (CommRingCat.of Λ) ⟶ π.U :=
        wΛ ≫ (Scheme.Opens.ι U') ≫ fst'R with hψΛdef
      set φΛ : Spec (CommRingCat.of Λ) ⟶ A :=
        mΛ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map r₀ with hφΛdef
      have h2 : t ≫ q = yoneda.map (ConcreteCategory.hom (q.app (op
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite))) x.1) := by
        rw [htdef, ← hmap_eqv (yonedaEquiv.symm x.1 ≫ q), yonedaEquiv_comp,
          Equiv.apply_symm_apply]
      have hπ : fst'R ≫ πmap = sndR ≫ ConcreteCategory.hom (q.app (op
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite))) x.1 := by
        apply yoneda.map_injective
        rw [Functor.map_comp, ← hπaq, ← Category.assoc, hrep'.w, Category.assoc, h2,
          ← yoneda.map_comp]
      have hcompatΛ : ψΛ ≫ πmap = φΛ ≫ sA := by
        have e1 : ψΛ ≫ πmap =
            mΛ ≫ ConcreteCategory.hom (q.app (op
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite))) x.1 := by
          rw [hψΛdef, hmΛdef]
          simp only [Category.assoc, hπ]
        have e2 : φΛ ≫ sA =
            mΛ ≫ ConcreteCategory.hom (q.app (op
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite))) x.1 := by
          rw [hφΛdef, Category.assoc, hmapr0]
        exact e1.trans e2.symm
      set θΛ : Spec (CommRingCat.of Λ) ⟶ QA := pullback.lift ψΛ φΛ hcompatΛ with hθΛdef
      set toBaseΛ : Spec (CommRingCat.of Λ) ⟶ U.left.obj := mΛ ≫ p.toBase with htoBaseΛdef
      have hθcompat : θΛ ≫ (pullback.fst πmap sA ≫ πmap) = toBaseΛ := by
        rw [← Category.assoc, show θΛ ≫ pullback.fst πmap sA = ψΛ from
          pullback.lift_fst _ _ _, htoBaseΛdef]
        have e1 : ψΛ ≫ πmap =
            mΛ ≫ ConcreteCategory.hom (q.app (op
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Rsite))) x.1 := by
          rw [hψΛdef, hmΛdef]
          simp only [Category.assoc, hπ]
        rw [e1, hq]
      set htoBasehom : B.obj hΛcontained ⟶ B.obj U.left.property :=
        ObjectProperty.homMk toBaseΛ with htoBasehomdef
      set hθΛhom : B.obj hΛcontained ⟶ B.obj hQA := ObjectProperty.homMk θΛ with hθΛhomdef
      set hmΛhom : B.obj hΛcontained ⟶ B.obj p.contained :=
        ObjectProperty.homMk mΛ with hmΛhomdef
      set ρΛ : Over.mk (⟨toBaseΛ⟩ : B.obj hΛcontained ⟶ B.obj U.left.property) ⟶ Qsite :=
        (Over.homMk hθΛhom (by
          exact congrArg ObjectProperty.homMk hθcompat) :
          Over.mk htoBasehom ⟶ Qsite) with hρΛdef
      set σ : Over.mk (⟨toBaseΛ⟩ : B.obj hΛcontained ⟶ B.obj U.left.property) ⟶ Rsite :=
        (Over.homMk hmΛhom (by
          exact congrArg ObjectProperty.homMk rfl) :
          Over.mk htoBasehom ⟶ Rsite) with hσdef
      set wΛpt : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B U.left.obj U.left.property (yoneda.obj Qsite) :=
        { carrier := Λ, contained := hΛcontained, toBase := toBaseΛ, value := ρΛ }
        with hwΛptdef
      set Λpoint : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B U.left.obj U.left.property PsiteA :=
        { carrier := Λ, contained := hΛcontained, toBase := toBaseΛ,
          value := PsiteA.map σ.op p.value } with hΛpointdef
      refine ⟨(wΛpt.class B U.left.obj U.left.property (yoneda.obj Qsite)), ?_⟩
      rw [Stacks.AlgebraicGeometry.Space.pointsMap_class]
      apply Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_of_hasCommonExtension
      refine ⟨Λpoint, ⟨𝟙 _, ?_⟩, ⟨σ, rfl⟩⟩
      have hψΛapp : F.map ψΛ.op (yonedaEquiv π.a) = F.map mΛ.op x.1 := by
        have key : ∀ {Z : Scheme.{u}} (g : Z ⟶ π.U),
            π.a.app (op Z) g = yonedaEquiv (yoneda.map g ≫ π.a) :=
          fun g => by rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        have hw : yoneda.map ψΛ ≫ π.a = yoneda.map mΛ ≫ t := by
          simp only [hψΛdef, hmΛdef, Functor.map_comp, Category.assoc, hrep'.w]
        rw [yonedaEquiv_apply, ← NatTrans.naturality_apply,
          show ((yoneda.obj π.U).map ψΛ.op (𝟙 π.U)) = ψΛ from by
            simp [yoneda_obj_map], key ψΛ, hw, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
          htdef]
        exact yonedaEquiv_symm_app_apply _ _ _
      apply yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        show (pullback.fst (yoneda.map aA)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
            (PsiteA.map (𝟙 _).op (αsiteA.app _ ρΛ)) =
          (pullback.fst (yoneda.map aA)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
            (PsiteA.map σ.op p.value)
        have hρfst : (pullback.fst (yoneda.map aA)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
            (αsiteA.app _ ρΛ) = ρΛ ≫ sndQsiteMor :=
          congrArg (fun φ : yoneda.obj Qsite ⟶ yoneda.obj Asite => φ.app _ ρΛ)
            (show αsiteA ≫ pullback.fst (yoneda.map aA)
                (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                  (spaceRestriction B U.left.obj U.left.property F q).toFunctor) =
              yoneda.map sndQsiteMor from pullback.lift_fst _ _ _)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hρfst, ← hr₀def]
        apply Comma.hom_ext
        · refine B.inclusion.map_injective ?_
          show θΛ ≫ pullback.snd πmap sA =
            mΛ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map r₀
          rw [show θΛ ≫ pullback.snd πmap sA = φΛ from pullback.lift_snd _ _ _, hφΛdef]
        · exact Subsingleton.elim _ _
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        simp only [hΛpointdef]
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
        refine Subtype.ext ?_
        show F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map (𝟙 _)).op
            (((pullback.snd (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
              (αsiteA.app _ ρΛ)).1) =
          F.map mΛ.op x.1
        have hρ : ((pullback.snd (yoneda.map aA)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
            (αsiteA.app _ ρΛ)).1 =
            F.map θΛ.op (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)) := by
          have h2 : (pullback.snd (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
              (αsiteA.app _ ρΛ) = (yonedaEquiv.symm y1).app _ ρΛ := by
            rw [hαsitedef]
            simp only [← types_comp_apply, ← NatTrans.comp_app]
            exact congrArg (fun φ : yoneda.obj Qsite ⟶
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor =>
              φ.app _ ρΛ)
              (pullback.lift_snd (yoneda.map sndQsiteMor) (yonedaEquiv.symm y1)
                (hterm.hom_ext (yoneda.map sndQsiteMor ≫ yoneda.map aA)
                  (yonedaEquiv.symm y1 ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                    (spaceRestriction B U.left.obj U.left.property F q).toFunctor)))
          rw [h2]
          rfl
        rw [hρ]
        have hmerge : F.map θΛ.op (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)) =
            F.map (θΛ ≫ pullback.fst πmap sA).op (yonedaEquiv π.a) := by
          rw [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply]
        calc F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
              (𝟙 (Over.mk htoBasehom))).op
              (F.map θΛ.op (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)))
            = F.map θΛ.op (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)) := by
              simp
          _ = F.map (θΛ ≫ pullback.fst πmap sA).op (yonedaEquiv π.a) := hmerge
          _ = F.map ψΛ.op (yonedaEquiv π.a) := by
              rw [show θΛ ≫ pullback.fst πmap sA = ψΛ from pullback.lift_fst _ _ _]
          _ = F.map mΛ.op x.1 := hψΛapp
    have het : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property)).presheaf αsiteA :=
      (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B U.left.obj U.left.property αsiteA).mp
        hαsite_etale
    obtain ⟨σ, hσ⟩ := Stacks.AlgebraicGeometry.Space.exists_finset_affineOpenCover_points_cover
      B U.left.obj U.left.property hcomp αsiteA hsurj het
    refine ⟨σ.image (fun i => ⟨(((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
      Qsite).affineOpenCover.f i).opensRange, isAffineOpen_opensRange _⟩), fun pt => ?_⟩
    obtain ⟨i, hiσ, w, hwrange, hweq⟩ := hσ pt
    have hmapι : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
        (ιW ⟨(((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
          Qsite).affineOpenCover.f i).opensRange, isAffineOpen_opensRange _⟩) =
        Scheme.Opens.ι ((((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
          Qsite).affineOpenCover.f i).opensRange) := by
      simp [hιWdef]
    obtain ⟨y, hy⟩ := Stacks.AlgebraicGeometry.Space.exists_pointsMap_yonedaMap_eq_of_mem_range
      B U.left.obj U.left.property (ιW ⟨(((Stacks.AlgebraicGeometry.BigFppfOver.toScheme
        B U.left.obj U.left.property).obj Qsite).affineOpenCover.f i).opensRange,
        isAffineOpen_opensRange _⟩) w (by
          rw [hmapι]
          obtain ⟨z, hz⟩ := hwrange
          exact ⟨⟨(((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
            Qsite).affineOpenCover.f i) z, Set.mem_range.2 ⟨z, rfl⟩⟩, hz⟩)
    refine ⟨⟨(((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
      Qsite).affineOpenCover.f i).opensRange, isAffineOpen_opensRange _⟩,
      Finset.mem_image.2 ⟨i, hiσ, rfl⟩, y, ?_⟩
    rw [Stacks.AlgebraicGeometry.Space.pointsMap_comp]
    show pt = Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _ αsiteA
      (Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _ (yoneda.map (ιW _)) y)
    rw [hy]
    exact hweq.symm
  have tau_to_space : ∀ S : Finset {U : QA.Opens // IsAffineOpen U},
      (∀ pt : Points (pullback q (yoneda.map sA)), ∃ W ∈ S, ∃ y : ↥W.val,
        pt = Points.map (yoneda.map (Scheme.Opens.ι W.val) ≫ ατA) (schemePoint W.val y)) →
      (∀ pt : Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property PsiteA, ∃ W ∈ S,
        ∃ y : Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property
            (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
              (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit
                B.cutoff_isStrongPrelimit (Scheme.Opens.ι W.val) hQA)
              (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap))),
          pt = Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _
            (yoneda.map (Over.homMk (ObjectProperty.homMk (Scheme.Opens.ι W.val)) (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm)) ≫ αsiteA) y) := by
    intro S hS pt
    obtain ⟨v, rfl⟩ := Quot.exists_rep pt
    set Fv : F.obj (op (Spec (CommRingCat.of v.carrier))) :=
      ((Limits.pullback.snd (yoneda.map aA)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
        v.value).1 with hFvdef
    set Am : Spec (CommRingCat.of v.carrier) ⟶ A :=
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
        ((Limits.pullback.fst (yoneda.map aA)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
          v.value) with hAmdef
    have hvbase : v.toBase = Am ≫ sA := by
      have hw := ((Limits.pullback.fst (yoneda.map aA)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
        v.value).w
      have h := congrArg B.inclusion.map hw
      rw [CategoryTheory.Functor.map_comp] at h
      exact h.symm
    have hcond0 := (mem_spaceRestriction_iff B U.left.obj U.left.property F q
      (op (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.siteObject B U.left.obj U.left.property PsiteA v)) Fv).mp
      ((Limits.pullback.snd (yoneda.map aA)
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _
        v.value).2
    have hcond : ConcreteCategory.hom (q.app (op (Spec (CommRingCat.of v.carrier)))) Fv
        = Am ≫ sA := hcond0.trans hvbase
    letI : Field v.carrier := v.field
    have e1gen : ∀ {X Y : Scheme.{u}} (h : X ⟶ Y), yonedaEquiv (yoneda.map h) = h := by
      intro X Y h
      rw [show yonedaEquiv (yoneda.map h) = (yoneda.map h).app (op X) (𝟙 X) from rfl,
        yoneda_map_app]
      exact Category.id_comp h
    set a : FieldPoint (pullback q (yoneda.map sA)) :=
      ⟨Spec (CommRingCat.of v.carrier), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Limits.pullback.lift (yonedaEquiv.symm Fv) (yoneda.map Am) (by
          apply yonedaEquiv.injective
          simp only [yonedaEquiv_comp, e1gen, yoneda_map_app, Category.id_comp,
            Equiv.apply_symm_apply]
          show ConcreteCategory.hom (q.app (op (Spec (CommRingCat.of v.carrier)))) Fv
              = Am ≫ sA
          exact hcond)).app _
          (yonedaEquiv (𝟙 (yoneda.obj (Spec (CommRingCat.of v.carrier)))))⟩ with hadef
    have hfstA : (Limits.pullback.fst q (yoneda.map sA)).app _ a.x = Fv := by
      show ((Limits.pullback.lift (yonedaEquiv.symm Fv) (yoneda.map Am) _) ≫
          Limits.pullback.fst q (yoneda.map sA)).app _
          (yonedaEquiv (𝟙 (yoneda.obj (Spec (CommRingCat.of v.carrier)))))
        = Fv
      rw [Limits.pullback.lift_fst]
      simp [show yonedaEquiv (𝟙 (yoneda.obj (Spec (CommRingCat.of v.carrier))))
          = 𝟙 (Spec (CommRingCat.of v.carrier)) from rfl]
    have hsndA : (Limits.pullback.snd q (yoneda.map sA)).app _ a.x = Am := by
      show ((Limits.pullback.lift (yonedaEquiv.symm Fv) (yoneda.map Am) _) ≫
          Limits.pullback.snd q (yoneda.map sA)).app _
          (yonedaEquiv (𝟙 (yoneda.obj (Spec (CommRingCat.of v.carrier)))))
        = Am
      rw [Limits.pullback.lift_snd]
      simp [yoneda_map_app,
        show yonedaEquiv (𝟙 (yoneda.obj (Spec (CommRingCat.of v.carrier))))
          = 𝟙 (Spec (CommRingCat.of v.carrier)) from rfl]
    obtain ⟨W, hW, yw, hyw⟩ := hS (Points.mk a)
    have hb₁spec : ∀ (X : Scheme) (x : ↥X), IsSpecOfField (Spec (X.residueField x)) :=
      fun X x ↦ ⟨X.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hRHS : Points.map (yoneda.map (Scheme.Opens.ι W.val) ≫ ατA) (schemePoint W.val yw)
        = Points.mk ⟨Spec (Scheme.residueField (↑W.val) yw), hb₁spec (↑W.val) yw,
            ατA.app _ (Scheme.fromSpecResidueField (↑W.val) yw ≫ Scheme.Opens.ι W.val)⟩ := by
      rw [schemePoint_eq W.val yw, Points.map_mk]
      rfl
    set b : FieldPoint (pullback q (yoneda.map sA)) :=
      ⟨Spec (Scheme.residueField (↑W.val) yw), hb₁spec (↑W.val) yw,
        ατA.app _ (Scheme.fromSpecResidueField (↑W.val) yw ≫ Scheme.Opens.ι W.val)⟩ with hbdef
    obtain ⟨L, hL, i, j, hij⟩ := points_mk_eq_iff.mp (hyw.trans hRHS)
    obtain ⟨Lb, hLb, ⟨eb⟩⟩ := hL
    letI : Field ↥Lb := @IsField.toField _ CommRing.toRing hLb
    set i' : Spec Lb ⟶ Spec (CommRingCat.of v.carrier) := eb.symm.hom ≫ i with hi'def
    set j' : Spec Lb ⟶ Spec (Scheme.residueField (↑W.val) yw) := eb.symm.hom ≫ j with hj'def
    set φᵢ : CommRingCat.of v.carrier ⟶ Lb := Spec.homEquiv i' with hφᵢdef
    set φⱼ : CommRingCat.of ↥(Scheme.residueField (↑W.val) yw) ⟶ Lb :=
      Spec.homEquiv j' with hφⱼdef
    set φᵢr := ConcreteCategory.hom φᵢ with hφᵢrdef
    set φⱼr := ConcreteCategory.hom φⱼ with hφⱼrdef
    set S₀ : Set ↥Lb := Set.range (fun k => φᵢr k) ∪ Set.range (fun k => φⱼr k) with hS₀def
    set Ω₀ : Subfield ↥Lb := Subfield.closure S₀ with hΩ₀def
    have hKv : Cardinal.mk v.carrier < B.cutoff := by
      have h : (Stacks.AlgebraicGeometry.Scheme.size (Spec (CommRingCat.of v.carrier))) < B.cutoff := v.contained
      rw [Stacks.AlgebraicGeometry.Scheme.size_Spec] at h
      exact (sup_lt_iff.mp h).2
    have hKw : Cardinal.mk ↥(Scheme.residueField (↑W.val) yw) < B.cutoff := by
      have h1 : Stacks.AlgebraicGeometry.Scheme.size (↑W.val) < B.cutoff :=
        Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
          (Scheme.Opens.ι W.val) hQA
      haveI : IsPreimmersion (Scheme.fromSpecResidueField (↑W.val)
          (show ↥(W.val : Scheme.{u}) from yw)) := inferInstance
      haveI : Mono (Scheme.fromSpecResidueField (↑W.val) (show ↥(W.val : Scheme.{u}) from yw)) :=
        inferInstance
      have h2 : Stacks.AlgebraicGeometry.Scheme.size (Spec (Scheme.residueField (↑W.val) yw)) < B.cutoff :=
        Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
          (Scheme.fromSpecResidueField (↑W.val) (show ↥(W.val : Scheme.{u}) from yw)) h1
      rw [Stacks.AlgebraicGeometry.Scheme.size_Spec] at h2
      exact (sup_lt_iff.mp h2).2
    have hS₀ : Cardinal.mk S₀ < B.cutoff := by
      have hle : Cardinal.mk S₀
          ≤ Cardinal.mk v.carrier + Cardinal.mk ↥(Scheme.residueField (↑W.val) yw) := by
        apply Cardinal.mk_le_of_surjective
          (f := Sum.elim (fun k => (⟨φᵢr k, Or.inl ⟨k, rfl⟩⟩ : {x : ↥Lb // x ∈ S₀}))
            (fun k => (⟨φⱼr k, Or.inr ⟨k, rfl⟩⟩ : {x : ↥Lb // x ∈ S₀})))
        intro x
        obtain ⟨y, hy⟩ := x
        rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨Sum.inl k, rfl⟩
        · exact ⟨Sum.inr k, rfl⟩
      have hsum : Cardinal.mk v.carrier
            + Cardinal.mk ↥(Scheme.residueField (↑W.val) yw) < B.cutoff := by
        calc Cardinal.mk v.carrier + Cardinal.mk ↥(Scheme.residueField (↑W.val) yw)
            ≤ max (max (Cardinal.mk v.carrier)
                (Cardinal.mk ↥(Scheme.residueField (↑W.val) yw))) Cardinal.aleph0 :=
              Cardinal.add_le_max _ _
          _ < B.cutoff := sup_lt_iff.mpr ⟨sup_lt_iff.mpr ⟨hKv, hKw⟩, B.aleph0_lt_cutoff⟩
      exact lt_of_le_of_lt hle hsum
    have hΩcard : Cardinal.mk ↥Ω₀ < B.cutoff := by
      refine lt_of_le_of_lt (Subfield.cardinalMk_closure_le_max S₀) ?_
      exact sup_lt_iff.mpr ⟨hS₀, B.aleph0_lt_cutoff⟩
    have hΩcont : B.Contains (Spec (CommRingCat.of ↥Ω₀)) := by
      show (Stacks.AlgebraicGeometry.Scheme.size (Spec (CommRingCat.of ↥Ω₀))) < B.cutoff
      rw [Stacks.AlgebraicGeometry.Scheme.size_Spec]
      exact sup_lt_iff.mpr ⟨B.aleph0_lt_cutoff, hΩcard⟩
    set φᵢ' : v.carrier →+* ↥Ω₀ :=
      { toFun := fun k => ⟨φᵢr k, Subfield.subset_closure (Or.inl ⟨k, rfl⟩)⟩,
        map_one' := Subtype.ext (map_one φᵢr),
        map_mul' := fun x y => Subtype.ext (map_mul φᵢr x y),
        map_zero' := Subtype.ext (map_zero φᵢr),
        map_add' := fun x y => Subtype.ext (map_add φᵢr x y) } with hφᵢ'def
    set φⱼ' : ↥(Scheme.residueField (↑W.val) yw) →+* ↥Ω₀ :=
      { toFun := fun k => ⟨φⱼr k, Subfield.subset_closure (Or.inr ⟨k, rfl⟩)⟩,
        map_one' := Subtype.ext (map_one φⱼr),
        map_mul' := fun x y => Subtype.ext (map_mul φⱼr x y),
        map_zero' := Subtype.ext (map_zero φⱼr),
        map_add' := fun x y => Subtype.ext (map_add φⱼr x y) } with hφⱼ'def
    set incl : ↥Ω₀ →+* ↥Lb :=
      { toFun := fun x => x.val, map_one' := rfl, map_mul' := fun x y => rfl,
        map_zero' := rfl, map_add' := fun x y => rfl } with hincldef
    have hφᵢ'incl : incl.comp φᵢ' = φᵢr := RingHom.ext fun k => rfl
    have hφⱼ'incl : incl.comp φⱼ' = φⱼr := RingHom.ext fun k => rfl
    have hi'map : Spec.map (CommRingCat.ofHom φᵢr) = i' := by
      show Spec.map φᵢ = i'
      rw [hφᵢdef]
      exact Spec.homEquiv.symm_apply_apply i'
    have hj'map : Spec.map (CommRingCat.ofHom φⱼr) = j' := by
      show Spec.map φⱼ = j'
      rw [hφⱼdef]
      exact Spec.homEquiv.symm_apply_apply j'
    have hij' : (pullback q (yoneda.map sA)).map i'.op a.x
        = (pullback q (yoneda.map sA)).map j'.op b.x := by
      rw [hi'def, hj'def]
      simp only [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp,
        types_comp_apply]
      exact congrArg _ hij
    have hfstLb : F.map i'.op Fv
        = F.map j'.op ((pullback.fst q (yoneda.map sA)).app _ b.x) := by
      have h := congrArg ((pullback.fst q (yoneda.map sA)).app (op (Spec Lb))) hij'
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hfstA] at h
      exact h
    have hsndLb : i' ≫ Am
        = j' ≫ (pullback.snd q (yoneda.map sA)).app _ b.x := by
      have h := congrArg ((pullback.snd q (yoneda.map sA)).app (op (Spec Lb))) hij'
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hsndA] at h
      exact h
    have hB2 : (pullback.snd q (yoneda.map sA)).app _ b.x
        = (Scheme.fromSpecResidueField (↑W.val) yw ≫ Scheme.Opens.ι W.val)
          ≫ pullback.snd πmap sA := by
      have hαsndτ : ατA ≫ pullback.snd q (yoneda.map sA)
          = yoneda.map (pullback.snd πmap sA) := pullback.lift_snd _ _ _
      show ((ατA ≫ pullback.snd q (yoneda.map sA)).app _
          (Scheme.fromSpecResidueField (↑W.val) yw ≫ Scheme.Opens.ι W.val)) = _
      rw [hαsndτ]
      rfl
    have hBFv : (pullback.fst q (yoneda.map sA)).app _ b.x
        = π.a.app _ ((Scheme.fromSpecResidueField (↑W.val) yw ≫ Scheme.Opens.ι W.val)
          ≫ pullback.fst πmap sA) := by
      have hαfstτ : ατA ≫ pullback.fst q (yoneda.map sA)
          = yoneda.map (pullback.fst πmap sA) ≫ π.a := pullback.lift_fst _ _ _
      show ((ατA ≫ pullback.fst q (yoneda.map sA)).app _
          (Scheme.fromSpecResidueField (↑W.val) yw ≫ Scheme.Opens.ι W.val)) = _
      rw [hαfstτ]
      rfl
    set gi : Spec (CommRingCat.of ↥Ω₀) ⟶ Spec (CommRingCat.of v.carrier) :=
      Spec.map (CommRingCat.ofHom φᵢ') with hgidef
    set gj : Spec (CommRingCat.of ↥Ω₀)
        ⟶ Spec (CommRingCat.of ↥(Scheme.residueField (↑W.val) yw)) :=
      Spec.map (CommRingCat.ofHom φⱼ') with hgjdef
    have hinjF : Function.Injective (F.map (Spec.map (CommRingCat.ofHom incl)).op) :=
      injective_map_specMap_of_isAlgebraicSpace hF π incl
    have hfstΩ : F.map gi.op Fv
        = F.map gj.op ((pullback.fst q (yoneda.map sA)).app _ b.x) := by
      apply hinjF
      have e1 : F.map (Spec.map (CommRingCat.ofHom incl)).op (F.map gi.op Fv)
          = F.map i'.op Fv := by
        rw [← types_comp_apply, ← CategoryTheory.Functor.map_comp]
        congr 1
        rw [← CategoryTheory.op_comp, hgidef, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, hφᵢ'incl, hi'map]
      have e2 : F.map (Spec.map (CommRingCat.ofHom incl)).op
            (F.map gj.op ((pullback.fst q (yoneda.map sA)).app _ b.x))
          = F.map j'.op ((pullback.fst q (yoneda.map sA)).app _ b.x) := by
        rw [← types_comp_apply, ← CategoryTheory.Functor.map_comp]
        congr 1
        rw [← CategoryTheory.op_comp, hgjdef, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, hφⱼ'incl, hj'map]
      rw [e1, e2]
      exact hfstLb
    have hmapincl_i : Spec.map (CommRingCat.ofHom incl) ≫ gi = i' := by
      rw [hgidef, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφᵢ'incl, hi'map]
    have hmapincl_j : Spec.map (CommRingCat.ofHom incl) ≫ gj = j' := by
      rw [hgjdef, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφⱼ'incl, hj'map]
    have hkey : Spec.map (CommRingCat.ofHom incl) ≫ (gi ≫ Am)
        = Spec.map (CommRingCat.ofHom incl)
          ≫ (gj ≫ (pullback.snd q (yoneda.map sA)).app _ b.x) := by
      calc Spec.map (CommRingCat.ofHom incl) ≫ (gi ≫ Am)
          = (Spec.map (CommRingCat.ofHom incl) ≫ gi) ≫ Am :=
            (Category.assoc _ _ _).symm
        _ = i' ≫ Am := by rw [hmapincl_i]
        _ = j' ≫ (pullback.snd q (yoneda.map sA)).app _ b.x := hsndLb
        _ = (Spec.map (CommRingCat.ofHom incl) ≫ gj)
            ≫ (pullback.snd q (yoneda.map sA)).app _ b.x := by
            rw [hmapincl_j]
            rfl
        _ = Spec.map (CommRingCat.ofHom incl)
            ≫ (gj ≫ (pullback.snd q (yoneda.map sA)).app _ b.x) :=
            Category.assoc _ _ _
    have : Surjective (Spec.map (CommRingCat.ofHom incl)) :=
      ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
    have hsndΩ : gi ≫ Am
        = gj ≫ (pullback.snd q (yoneda.map sA)).app _ b.x :=
      (cancel_epi (Spec.map (CommRingCat.ofHom incl))).mp hkey
    let Wsite := Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
      (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
        (Scheme.Opens.ι W.val) hQA)
      (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap)
    let ιW : Wsite ⟶ Qsite :=
      Over.homMk (ObjectProperty.homMk (Scheme.Opens.ι W.val))
        (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm)
    let Xw : Scheme.{u} := W.val
    let yw' : Xw := yw
    let κ := Xw.residueField yw'
    let κField : Field (Xw.residueField yw') := inferInstance
    let δ : Spec κ ⟶ Xw := Xw.fromSpecResidueField yw'
    let θ : Spec κ ⟶ QA := δ ≫ Scheme.Opens.ι W.val
    let wbase : Spec κ ⟶ U.left.obj := θ ≫ pullback.fst πmap sA ≫ πmap
    have hκ : B.Contains (Spec κ) := by
      show (Stacks.AlgebraicGeometry.Scheme.size (Spec κ)) < B.cutoff
      rw [Stacks.AlgebraicGeometry.Scheme.size_Spec]
      exact sup_lt_iff.mpr ⟨B.aleph0_lt_cutoff, hKw⟩
    let Rw := Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hκ wbase
    let ρ : Rw ⟶ Wsite := Over.homMk (ObjectProperty.homMk δ)
      (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm)
    let w : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B U.left.obj U.left.property (yoneda.obj Wsite) :=
      { carrier := ↥κ, field := κField, contained := hκ, toBase := wbase, value := ρ }
    refine ⟨W, hW, w.class B U.left.obj U.left.property _, ?_⟩
    rw [Stacks.AlgebraicGeometry.Space.pointsMap_class]
    let β : yoneda.obj Wsite ⟶ PsiteA := yoneda.map ιW ≫ αsiteA
    let w' := Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map B U.left.obj U.left.property _ β w
    change v.class B U.left.obj U.left.property _ = w'.class B U.left.obj U.left.property _
    have hb_fst : (pullback.fst q (yoneda.map sA)).app _ b.x =
        F.map (θ ≫ pullback.fst πmap sA).op (yonedaEquiv π.a) := by
      have h : ατA ≫ pullback.fst q (yoneda.map sA) =
          yoneda.map (pullback.fst πmap sA) ≫ π.a := pullback.lift_fst _ _ _
      have he := congrArg (fun k : yoneda.obj QA ⟶ F => k.app (op (Spec κ)) θ) h
      exact he.trans (map_yonedaEquiv π.a (θ ≫ pullback.fst πmap sA)).symm
    have hb_snd : (pullback.snd q (yoneda.map sA)).app _ b.x =
        θ ≫ pullback.snd πmap sA := by
      have h : ατA ≫ pullback.snd q (yoneda.map sA) =
          yoneda.map (pullback.snd πmap sA) := pullback.lift_snd _ _ _
      exact congrArg (fun k : yoneda.obj QA ⟶ yoneda.obj A => k.app (op (Spec κ)) θ) h
    have hbaseΩ : gi ≫ v.toBase = gj ≫ wbase := by
      change gi ≫ v.toBase = gj ≫ (θ ≫ pullback.fst πmap sA ≫ πmap)
      calc
        gi ≫ v.toBase = (gi ≫ Am) ≫ sA := by rw [hvbase, Category.assoc]
        _ = (gj ≫ (pullback.snd q (yoneda.map sA)).app _ b.x) ≫ sA :=
          congrArg (fun k => k ≫ sA) hsndΩ
        _ = (gj ≫ (θ ≫ pullback.snd πmap sA)) ≫ sA :=
          congrArg (fun k => (gj ≫ k) ≫ sA) hb_snd
        _ = _ := by simp only [Category.assoc, pullback.condition]
    let Ωsite := Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hΩcont (gi ≫ v.toBase)
    let f : Ωsite ⟶ v.siteObject B U.left.obj U.left.property _ :=
      Over.homMk (ObjectProperty.homMk gi) (by exact congrArg ObjectProperty.homMk rfl)
    let g : Ωsite ⟶ Rw :=
      Over.homMk (ObjectProperty.homMk gj)
        (by exact congrArg ObjectProperty.homMk hbaseΩ.symm)
    let z : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B U.left.obj U.left.property PsiteA :=
      { carrier := Ω₀, contained := hΩcont, toBase := gi ≫ v.toBase,
        value := PsiteA.map f.op v.value }
    let pA : PsiteA ⟶ yoneda.obj Asite := pullback.fst _ _
    let pF : PsiteA ⟶ (spaceRestriction B U.left.obj U.left.property F q).toFunctor :=
      pullback.snd _ _
    have hβA : β ≫ pA = yoneda.map (ιW ≫ sndQsiteMor) := by
      change (yoneda.map ιW ≫ αsiteA) ≫ pullback.fst _ _ = _
      rw [Category.assoc, hαsitedef, pullback.lift_fst, yoneda.map_comp]
    have hβF : β ≫ pF = yoneda.map ιW ≫ yonedaEquiv.symm y1 := by
      change (yoneda.map ιW ≫ αsiteA) ≫ pullback.snd _ _ = _
      rw [Category.assoc, hαsitedef, pullback.lift_snd]
    have hρA : pA.app (op Rw) (β.app (op Rw) ρ) = ρ ≫ ιW ≫ sndQsiteMor :=
      congrArg (fun k : yoneda.obj Wsite ⟶ yoneda.obj Asite => k.app (op Rw) ρ) hβA
    have hρF : (pF.app (op Rw) (β.app (op Rw) ρ)).1 =
        F.map θ.op (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)) := by
      have he := congrArg (fun k : yoneda.obj Wsite ⟶
        (spaceRestriction B U.left.obj U.left.property F q).toFunctor =>
          k.app (op Rw) ρ) hβF
      exact congrArg Subtype.val he
    have hext : PsiteA.map g.op (β.app (op Rw) ρ) = PsiteA.map f.op v.value := by
      apply yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        show pA.app _ (PsiteA.map g.op (β.app (op Rw) ρ)) = pA.app _ (PsiteA.map f.op v.value)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hρA]
        apply Comma.hom_ext
        · apply B.inclusion.map_injective
          change gj ≫ (θ ≫ pullback.snd πmap sA) = gi ≫ Am
          exact (congrArg (fun k => gj ≫ k) hb_snd.symm).trans hsndΩ.symm
        · exact Subsingleton.elim _ _
      · apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        show pF.app _ (PsiteA.map g.op (β.app (op Rw) ρ)) = pF.app _ (PsiteA.map f.op v.value)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
        apply Subtype.ext
        change F.map gj.op (pF.app (op Rw) (β.app (op Rw) ρ)).1 = F.map gi.op Fv
        rw [hρF]
        have hcomp : F.map gj.op (F.map θ.op (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)))
            = F.map gj.op (F.map (θ ≫ pullback.fst πmap sA).op (yonedaEquiv π.a)) := by
          simp only [op_comp, Functor.map_comp, types_comp_apply]
        exact hcomp.trans ((congrArg (fun x => F.map gj.op x) hb_fst.symm).trans hfstΩ.symm)
    exact Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_of_hasCommonExtension _ _ _ _
      ⟨z, ⟨f, rfl⟩, ⟨g, hext⟩⟩
  have space_to_tau : ∀ S : Finset {U : QA.Opens // IsAffineOpen U},
      (∀ pt : Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property PsiteA, ∃ W ∈ S,
        ∃ y : Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property
            (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
              (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit
                B.cutoff_isStrongPrelimit (Scheme.Opens.ι W.val) hQA)
              (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap))),
          pt = Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _
            (yoneda.map (Over.homMk (ObjectProperty.homMk (Scheme.Opens.ι W.val)) (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm)) ≫ αsiteA) y) →
      (∀ pt : Points (pullback q (yoneda.map sA)), ∃ W ∈ S, ∃ y : ↥W.val,
        pt = Points.map (yoneda.map (Scheme.Opens.ι W.val) ≫ ατA) (schemePoint W.val y)) := by
      intro S hS pt
      obtain ⟨a, rfl⟩ := Points.exists_rep pt
      set x₁ : F.obj (op a.S) := (pullback.fst q (yoneda.map sA)).app (op a.S) a.x with hx₁def
      set x₂ : a.S ⟶ A := (pullback.snd q (yoneda.map sA)).app (op a.S) a.x with hx₂def
      have h3 : ConcreteCategory.hom (q.app (op a.S)) x₁ = x₂ ≫ sA := by
        have hcond : pullback.fst q (yoneda.map sA) ≫ q =
            pullback.snd q (yoneda.map sA) ≫ yoneda.map sA := pullback.condition
        have h := congrArg (fun φ : (pullback q (yoneda.map sA)) ⟶ yoneda.obj U.left.obj =>
          φ.app (op a.S) a.x) hcond
        simpa [NatTrans.comp_app, hx₁def, hx₂def] using h
      set t : yoneda.obj a.S ⟶ F := yonedaEquiv.symm x₁ with htdef
      set R' := π.isEtaleAtlas.relativelyRepresentable.pullback t with hR'def
      set sndR := π.isEtaleAtlas.relativelyRepresentable.snd t with hsndRdef
      set fst'R := π.isEtaleAtlas.relativelyRepresentable.fst' t with hfst'Rdef
      have hrep' : IsPullback (yoneda.map fst'R) (yoneda.map sndR) π.a t :=
        π.isEtaleAtlas.relativelyRepresentable.isPullback' t
      have hsurjR : Surjective sndR := π.isEtaleAtlas.surjective_snd t
      obtain ⟨K₀, hK₀, ⟨e₀⟩⟩ := a.isSpecOfField
      haveI : Nontrivial K₀ := hK₀.nontrivial
      haveI : IsDomain K₀ := hK₀.isDomain
      obtain ⟨pt₀⟩ : Nonempty a.S := ⟨e₀.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
      obtain ⟨r', -⟩ := hsurjR.surj pt₀
      set ψL : Spec (R'.residueField r') ⟶ π.U := R'.fromSpecResidueField r' ≫ fst'R with hψLdef
      set φL : Spec (R'.residueField r') ⟶ A :=
        R'.fromSpecResidueField r' ≫ sndR ≫ x₂ with hφLdef
      have h2 : t ≫ q = yoneda.map (ConcreteCategory.hom (q.app (op a.S)) x₁) := by
        rw [htdef, ← hmap_eqv (yonedaEquiv.symm x₁ ≫ q), yonedaEquiv_comp,
          Equiv.apply_symm_apply]
      have hπ : fst'R ≫ πmap = sndR ≫ ConcreteCategory.hom (q.app (op a.S)) x₁ := by
        apply yoneda.map_injective
        rw [Functor.map_comp, ← hπaq, ← Category.assoc, hrep'.w, Category.assoc, h2,
          ← yoneda.map_comp]
      have hcompatL : ψL ≫ πmap = φL ≫ sA := by
        have e1 : ψL ≫ πmap =
            (R'.fromSpecResidueField r' ≫ sndR) ≫
              ConcreteCategory.hom (q.app (op a.S)) x₁ := by
          rw [hψLdef]
          simp only [Category.assoc, hπ]
        have e2 : φL ≫ sA =
            (R'.fromSpecResidueField r' ≫ sndR) ≫
              ConcreteCategory.hom (q.app (op a.S)) x₁ := by
          rw [hφLdef, Category.assoc, h3]
          simp only [Category.assoc]
        exact e1.trans e2.symm
      obtain ⟨θL, hθLdef⟩ : ∃ θ : Spec (R'.residueField r') ⟶ QA,
          θ = pullback.lift ψL φL hcompatL := ⟨_, rfl⟩
      obtain ⟨ptL⟩ : Nonempty (Spec (R'.residueField r')) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
      obtain ⟨yQ, hyQdef⟩ : ∃ y : ↥QA, y = θL ptL := ⟨_, rfl⟩
      obtain ⟨φκ, hφκ⟩ := Stacks.AlgebraicGeometry.exists_residueFieldHom_comp_fromSpecResidueField
        (show Spec (CommRingCat.of ↥(R'.residueField r')) ⟶ QA from θL) yQ
        (fun z => by rw [Subsingleton.elim z ptL, hyQdef])
      let yQ' : ↥((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj Qsite) := yQ
      have hyQ'def : yQ' = yQ := rfl
      set wΛpt := Stacks.AlgebraicGeometry.Space.schemePointRepresentative B U.left.obj U.left.property Qsite yQ'
        with hwΛptdef
      have hΛval : (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.map B U.left.obj U.left.property _
          αsiteA wΛpt).value = αsiteA.app _ wΛpt.value := rfl
      obtain ⟨W, hW, y', hy'⟩ := hS (Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _
        αsiteA (wΛpt.class B U.left.obj U.left.property _))
      set ιW : Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
            (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
              (Scheme.Opens.ι W.val) hQA)
            (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap) ⟶ Qsite :=
        Over.homMk (ObjectProperty.homMk (Scheme.Opens.ι W.val))
          (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm) with hιWdef
      obtain ⟨ρ', rfl⟩ := Quot.exists_rep y'
      set s₂ : Spec (CommRingCat.of ρ'.carrier) ⟶ (W.val : Scheme.{u}) :=
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ρ'.value with hs₂def
      set y : ↥W.val := Stacks.AlgebraicGeometry.Space.pointsToScheme B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
          (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
            (Scheme.Opens.ι W.val) hQA)
          (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap))
        (ρ'.class B U.left.obj U.left.property _) with hydef
      have hs₂ : s₂ (IsLocalRing.closedPoint ρ'.carrier) = y := rfl
      have hmkb_gen : ∀ (x : ↥(Spec (CommRingCat.of ρ'.carrier))),
          Points.mk ⟨Spec (CommRingCat.of ρ'.carrier),
              ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              ατA.app _ (s₂ ≫ Scheme.Opens.ι W.val)⟩ =
            Points.map (yoneda.map (s₂ ≫ Scheme.Opens.ι W.val) ≫ ατA)
              (schemePoint (Spec (CommRingCat.of ρ'.carrier)) x) := by
        intro x
        rw [schemePoint_eq (Spec (CommRingCat.of ρ'.carrier)) x, Points.map_mk]
        apply Points.sound
        refine ⟨Spec ((Spec (CommRingCat.of ρ'.carrier)).residueField x),
          ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (Spec (CommRingCat.of ρ'.carrier)).fromSpecResidueField x, 𝟙 _, ?_⟩
        simp only [op_id, CategoryTheory.Functor.map_id]
        show (pullback q (yoneda.map sA)).map
            ((Spec (CommRingCat.of ρ'.carrier)).fromSpecResidueField x).op
            (ατA.app _ (s₂ ≫ Scheme.Opens.ι W.val)) =
          (yoneda.map (s₂ ≫ Scheme.Opens.ι W.val) ≫ ατA).app _
            ((Spec (CommRingCat.of ρ'.carrier)).fromSpecResidueField x)
        rw [← NatTrans.naturality_apply]
        rfl
      have hmkb : Points.mk ⟨Spec (CommRingCat.of ρ'.carrier),
            ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            ατA.app _ (s₂ ≫ Scheme.Opens.ι W.val)⟩ =
          Points.map (yoneda.map (Scheme.Opens.ι W.val) ≫ ατA) (schemePoint W.val y) := by
        have hpt : Points.map (yoneda.map s₂)
            (schemePoint (Spec (CommRingCat.of ρ'.carrier))
              (IsLocalRing.closedPoint ρ'.carrier)) = schemePoint W.val y :=
          schemePoint_map s₂ _
        simp only [← hpt, ← pointsMap_comp, ← Category.assoc, ← yoneda.map_comp]
        exact hmkb_gen _
      rw [Stacks.AlgebraicGeometry.Space.pointsMap_class, Stacks.AlgebraicGeometry.Space.pointsMap_class,
        Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_iff] at hy'
      obtain ⟨r, hr1, hr2⟩ := hy'
      obtain ⟨f₁, hf₁⟩ := hr1
      obtain ⟨f₂, hf₂⟩ := hr2
      have hmerge : (ConcreteCategory.hom
            ((pullback (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).map f₁.op))
            (αsiteA.app _ wΛpt.value)
          = (ConcreteCategory.hom
            ((pullback (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).map f₂.op))
            ((yoneda.map (Over.homMk (ObjectProperty.homMk (Scheme.Opens.ι W.val))
              (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm)) ≫ αsiteA).app _
              ρ'.value) :=
        hf₁.trans hf₂.symm
      have hαfst_eq' : αsiteA ≫ pullback.fst (yoneda.map aA)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor) =
          yoneda.map sndQsiteMor := pullback.lift_fst _ _ _
      have hαsnd_eq' : αsiteA ≫ pullback.snd (yoneda.map aA)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor) =
          yonedaEquiv.symm y1 := pullback.lift_snd _ _ _
      have hfst_mor : (f₁ ≫ wΛpt.value) ≫ sndQsiteMor =
          (f₂ ≫ ρ'.value ≫ ιW) ≫ sndQsiteMor := by
        have h2 : (yoneda.map sndQsiteMor).app _
              ((yoneda.obj Qsite).map f₁.op wΛpt.value) =
            (yoneda.map sndQsiteMor).app _
              ((yoneda.obj Qsite).map f₂.op ((yoneda.map ιW).app _ ρ'.value)) := by
          rw [← hαfst_eq',
            NatTrans.naturality_apply (αsiteA ≫ pullback.fst (yoneda.map aA)
              (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
                (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) f₁.op
              wΛpt.value,
            NatTrans.naturality_apply]
          have h := congrArg (fun z ↦ (pullback.fst (yoneda.map aA)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _ z) hmerge
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h
          exact h
        exact h2
      have hsnd_e : (yonedaEquiv.symm y1).app _
            ((yoneda.obj Qsite).map f₁.op wΛpt.value) =
          (yonedaEquiv.symm y1).app _
            ((yoneda.obj Qsite).map f₂.op ((yoneda.map ιW).app _ ρ'.value)) := by
        rw [← hαsnd_eq',
          NatTrans.naturality_apply (αsiteA ≫ pullback.snd (yoneda.map aA)
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) f₁.op
            wΛpt.value,
          NatTrans.naturality_apply]
        have h := congrArg (fun z ↦ (pullback.snd (yoneda.map aA)
          (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (spaceRestriction B U.left.obj U.left.property F q).toFunctor)).app _ z) hmerge
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h
        exact h
      have hwval : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map wΛpt.value
          = QA.fromSpecResidueField yQ' := by
        show (Over.Hom.left (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B U.left.obj U.left.property
          Qsite yQ').value).hom = QA.fromSpecResidueField yQ'
        simp only [Stacks.AlgebraicGeometry.Space.schemePointRepresentative]
        simp
        show B.inclusion.map _ = _
        rw [CategoryTheory.Functor.map_preimage]
        rfl
      have hsndQmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map sndQsiteMor
          = pullback.snd πmap sA := rfl
      have hιWmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ιW
          = Scheme.Opens.ι W.val := rfl
      have hb₁spec : ∀ (X : Scheme) (x : ↥X), IsSpecOfField (Spec (X.residueField x)) :=
        fun X x ↦ ⟨X.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
      set b₁ : FieldPoint (pullback q (yoneda.map sA)) :=
        ⟨Spec (QA.residueField yQ'), hb₁spec QA yQ',
          ατA.app _ (QA.fromSpecResidueField yQ')⟩ with hb₁def
      have hR1 : Points.Rel a b₁ := by
        refine ⟨Spec (R'.residueField r'), hb₁spec R' r',
          R'.fromSpecResidueField r' ≫ sndR, Spec.map φκ, ?_⟩
        show (pullback q (yoneda.map sA)).map (R'.fromSpecResidueField r' ≫ sndR).op a.x
            = (pullback q (yoneda.map sA)).map (Spec.map φκ).op
              (ατA.app _ (QA.fromSpecResidueField yQ'))
        apply yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply yonedaEquiv.injective
          simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
          have step1 : (pullback.fst q (yoneda.map sA)).app _
                ((pullback q (yoneda.map sA)).map (R'.fromSpecResidueField r' ≫ sndR).op a.x)
              = F.map (R'.fromSpecResidueField r' ≫ sndR).op x₁ := by
            rw [NatTrans.naturality_apply, ← hx₁def]
          have step2 : F.map (R'.fromSpecResidueField r' ≫ sndR).op x₁
              = π.a.app _ (R'.fromSpecResidueField r' ≫ fst'R) := by
            have hkey : yoneda.map (R'.fromSpecResidueField r' ≫ sndR) ≫ t
                = yoneda.map (R'.fromSpecResidueField r' ≫ fst'R) ≫ π.a := by
              simp only [yoneda.map_comp, Category.assoc, ← hrep'.w]
            have hx₁ : x₁ = yonedaEquiv t := by
              rw [htdef]
              exact (Equiv.apply_symm_apply _ _).symm
            have h2 := congrArg yonedaEquiv hkey
            rw [hx₁]
            have e1 : F.map (R'.fromSpecResidueField r' ≫ sndR).op (yonedaEquiv t)
                = t.app _ (R'.fromSpecResidueField r' ≫ sndR) := by
              rw [show yonedaEquiv t = t.app (op a.S) (𝟙 a.S) from rfl,
                ← NatTrans.naturality_apply t (R'.fromSpecResidueField r' ≫ sndR).op
                  (𝟙 a.S)]
              congr 1
            rw [e1]
            simp only [yonedaEquiv_comp, yonedaEquiv, yoneda_map_app, Category.id_comp]
              at h2
            exact h2
          have step3 : π.a.app _ (R'.fromSpecResidueField r' ≫ fst'R)
              = (pullback.fst q (yoneda.map sA)).app (op (Spec (R'.residueField r')))
                ((pullback q (yoneda.map sA)).map (Spec.map φκ).op
                  (ατA.app _ (QA.fromSpecResidueField yQ'))) := by
            rw [NatTrans.naturality_apply]
            have hfα : (pullback.fst q (yoneda.map sA)).app (op (Spec (QA.residueField yQ')))
                  (ατA.app (op (Spec (QA.residueField yQ'))) (QA.fromSpecResidueField yQ'))
                = π.a.app (op (Spec (QA.residueField yQ')))
                  (QA.fromSpecResidueField yQ' ≫ pullback.fst πmap sA) := by
              have hαfstτ : ατA ≫ pullback.fst q (yoneda.map sA)
                  = yoneda.map (pullback.fst πmap sA) ≫ π.a :=
                pullback.lift_fst _ _ _
              show ((ατA ≫ pullback.fst q (yoneda.map sA)).app (op (Spec (QA.residueField yQ')))
                  (QA.fromSpecResidueField yQ'))
                  = π.a.app (op (Spec (QA.residueField yQ')))
                    (QA.fromSpecResidueField yQ' ≫ pullback.fst πmap sA)
              rw [hαfstτ]
              rfl
            rw [hfα, ← NatTrans.naturality_apply]
            congr 1
            show R'.fromSpecResidueField r' ≫ fst'R
                = Spec.map φκ ≫ QA.fromSpecResidueField yQ ≫ pullback.fst πmap sA
            rw [← Category.assoc, hφκ, hθLdef, pullback.lift_fst, hψLdef]
          exact step1.trans (step2.trans step3)
        · apply yonedaEquiv.injective
          simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
          calc (pullback.snd q (yoneda.map sA)).app _
                ((pullback q (yoneda.map sA)).map (R'.fromSpecResidueField r' ≫ sndR).op a.x)
              = (R'.fromSpecResidueField r' ≫ sndR) ≫ x₂ := by
                rw [NatTrans.naturality_apply, ← hx₂def]
                rfl
            _ = (pullback.snd q (yoneda.map sA)).app (op (Spec (R'.residueField r')))
                ((pullback q (yoneda.map sA)).map (Spec.map φκ).op
                  (ατA.app _ (QA.fromSpecResidueField yQ'))) := by
                have hαsndτ : ατA ≫ pullback.snd q (yoneda.map sA)
                    = yoneda.map (pullback.snd πmap sA) := pullback.lift_snd _ _ _
                have hαsnd' : (pullback.snd q (yoneda.map sA)).app (op (Spec (QA.residueField yQ')))
                      (ατA.app (op (Spec (QA.residueField yQ'))) (QA.fromSpecResidueField yQ'))
                    = (yoneda.map (pullback.snd πmap sA)).app (op (Spec (QA.residueField yQ')))
                        (QA.fromSpecResidueField yQ') := by
                  show ((ατA ≫ pullback.snd q (yoneda.map sA)).app (op (Spec (QA.residueField yQ')))
                      (QA.fromSpecResidueField yQ'))
                      = (yoneda.map (pullback.snd πmap sA)).app (op (Spec (QA.residueField yQ')))
                        (QA.fromSpecResidueField yQ')
                  rw [hαsndτ]
                rw [NatTrans.naturality_apply, hαsnd']
                show (R'.fromSpecResidueField r' ≫ sndR) ≫ x₂
                    = Spec.map φκ ≫ (QA.fromSpecResidueField yQ ≫ pullback.snd πmap sA)
                rw [← Category.assoc, hφκ, hθLdef, pullback.lift_snd, hφLdef,
                  Category.assoc]
      have hwcar : wΛpt.carrier = ↥(QA.residueField yQ') := by
        show (Stacks.AlgebraicGeometry.Space.schemePointRepresentative B U.left.obj U.left.property Qsite yQ').carrier
            = ↥(QA.residueField yQ')
        simp only [Stacks.AlgebraicGeometry.Space.schemePointRepresentative]
        rfl
      letI : Field r.carrier := r.field
      set hg₁ : Spec (CommRingCat.of r.carrier) ⟶ Spec (QA.residueField yQ') :=
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map f₁ with hg₁def
      set hg₂ : Spec (CommRingCat.of r.carrier) ⟶ Spec (CommRingCat.of ρ'.carrier) :=
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map f₂ with hg₂def
      have hR2 : Points.Rel b₁ ⟨Spec (CommRingCat.of ρ'.carrier),
          ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ατA.app _ (s₂ ≫ Scheme.Opens.ι W.val)⟩ := by
        refine ⟨Spec (CommRingCat.of r.carrier),
          ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, hg₁, hg₂, ?_⟩
        show (pullback q (yoneda.map sA)).map hg₁.op (ατA.app _ (QA.fromSpecResidueField yQ'))
            = (pullback q (yoneda.map sA)).map hg₂.op
              (ατA.app _ (s₂ ≫ Scheme.Opens.ι W.val))
        have hαfstτ : ατA ≫ pullback.fst q (yoneda.map sA)
            = yoneda.map (pullback.fst πmap sA) ≫ π.a :=
          pullback.lift_fst _ _ _
        have hαsndτ : ατA ≫ pullback.snd q (yoneda.map sA)
            = yoneda.map (pullback.snd πmap sA) := pullback.lift_snd _ _ _
        apply yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply yonedaEquiv.injective
          simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
          have step1 : (pullback.fst q (yoneda.map sA)).app _
                ((pullback q (yoneda.map sA)).map hg₁.op (ατA.app _ (QA.fromSpecResidueField yQ')))
              = π.a.app _ (hg₁ ≫ QA.fromSpecResidueField yQ' ≫ pullback.fst πmap sA) := by
            rw [NatTrans.naturality_apply]
            have hfα : (pullback.fst q (yoneda.map sA)).app (op (Spec (QA.residueField yQ')))
                  (ατA.app (op (Spec (QA.residueField yQ'))) (QA.fromSpecResidueField yQ'))
                = π.a.app (op (Spec (QA.residueField yQ')))
                  (QA.fromSpecResidueField yQ' ≫ pullback.fst πmap sA) := by
              show ((ατA ≫ pullback.fst q (yoneda.map sA)).app (op (Spec (QA.residueField yQ')))
                  (QA.fromSpecResidueField yQ'))
                  = π.a.app (op (Spec (QA.residueField yQ')))
                    (QA.fromSpecResidueField yQ' ≫ pullback.fst πmap sA)
              rw [hαfstτ]
              rfl
            rw [hfα, ← NatTrans.naturality_apply]
            rfl
          have step2 : π.a.app _ (hg₁ ≫ QA.fromSpecResidueField yQ' ≫ pullback.fst πmap sA)
              = π.a.app _ (hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) ≫ pullback.fst πmap sA) := by
            have hval0 := congrArg Subtype.val hsnd_e
            have hval1 : F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                  ((yoneda.obj Qsite).map f₁.op wΛpt.value)).op
                (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a))
              = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                  ((yoneda.obj Qsite).map f₂.op ((yoneda.map ιW).app _ ρ'.value))).op
                (F.map (pullback.fst πmap sA).op (yonedaEquiv π.a)) := hval0
            have hX₁ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                  ((yoneda.obj Qsite).map f₁.op wΛpt.value)
                = hg₁ ≫ QA.fromSpecResidueField yQ' := by
              calc (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                    ((yoneda.obj Qsite).map f₁.op wΛpt.value)
                  = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map f₁ ≫
                    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map wΛpt.value :=
                    CategoryTheory.Functor.map_comp _ _ _
                _ = hg₁ ≫ QA.fromSpecResidueField yQ' := by
                    rw [hg₁def]
                    exact congrArg _ hwval
            have hX₂ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                  ((yoneda.obj Qsite).map f₂.op ((yoneda.map ιW).app _ ρ'.value))
                = hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) := by
              calc (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                    ((yoneda.obj Qsite).map f₂.op ((yoneda.map ιW).app _ ρ'.value))
                  = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map f₂ ≫
                    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map (ρ'.value ≫ ιW) :=
                    CategoryTheory.Functor.map_comp _ _ _
                _ = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map f₂ ≫
                    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ρ'.value ≫
                      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ιW) :=
                    congrArg (fun g ↦ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                      f₂ ≫ g) (CategoryTheory.Functor.map_comp _ _ _)
                _ = hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) := by
                    rw [hg₂def, hιWmap]
                    exact congrArg (fun g ↦ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj
                      U.left.property).map f₂ ≫ g ≫ Scheme.Opens.ι W.val) hs₂def.symm
            have hmc : ∀ {X Y : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ π.U) (z : F.obj (op π.U)),
                F.map (a ≫ b).op z = F.map a.op (F.map b.op z) := by
              intro X Y a b z
              simp only [CategoryTheory.op_comp, CategoryTheory.Functor.map_comp,
                types_comp_apply]
            have hval : F.map (hg₁ ≫ QA.fromSpecResidueField yQ' ≫ pullback.fst πmap sA).op
                  (yonedaEquiv π.a)
                = F.map (hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) ≫ pullback.fst πmap sA).op
                  (yonedaEquiv π.a) := by
              have e1 : (hg₁ ≫ QA.fromSpecResidueField yQ' ≫ pullback.fst πmap sA).op
                  = ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                      ((yoneda.obj Qsite).map f₁.op wΛpt.value) ≫
                    pullback.fst πmap sA).op := by
                rw [← Category.assoc, ← hX₁]
              have e2 : (hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) ≫ pullback.fst πmap sA).op
                  = ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                      ((yoneda.obj Qsite).map f₂.op ((yoneda.map ιW).app _ ρ'.value)) ≫
                    pullback.fst πmap sA).op := by
                rw [← Category.assoc, ← hX₂]
              rw [e1, e2, hmc, hmc]
              exact hval1
            have hπa : ∀ (h : Spec (CommRingCat.of r.carrier) ⟶ π.U),
                π.a.app _ h = F.map h.op (yonedaEquiv π.a) := by
              intro h
              rw [show yonedaEquiv π.a = π.a.app (op π.U) (𝟙 π.U) from rfl,
                ← NatTrans.naturality_apply π.a h.op (𝟙 π.U)]
              congr 1
            exact (hπa (hg₁ ≫ QA.fromSpecResidueField yQ' ≫ pullback.fst πmap sA)).trans
              (hval.trans (hπa (hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) ≫
                pullback.fst πmap sA)).symm)
          have step3 : π.a.app _ (hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) ≫ pullback.fst πmap sA)
              = (pullback.fst q (yoneda.map sA)).app _
                ((pullback q (yoneda.map sA)).map hg₂.op
                  (ατA.app _ (s₂ ≫ Scheme.Opens.ι W.val))) := by
            rw [NatTrans.naturality_apply]
            have hfα2 : (pullback.fst q (yoneda.map sA)).app
                  (op (Spec (CommRingCat.of ρ'.carrier)))
                  (ατA.app (op (Spec (CommRingCat.of ρ'.carrier)))
                    (s₂ ≫ Scheme.Opens.ι W.val))
                = π.a.app (op (Spec (CommRingCat.of ρ'.carrier)))
                  ((s₂ ≫ Scheme.Opens.ι W.val) ≫ pullback.fst πmap sA) := by
              show ((ατA ≫ pullback.fst q (yoneda.map sA)).app
                  (op (Spec (CommRingCat.of ρ'.carrier))) (s₂ ≫ Scheme.Opens.ι W.val))
                  = π.a.app (op (Spec (CommRingCat.of ρ'.carrier)))
                    ((s₂ ≫ Scheme.Opens.ι W.val) ≫ pullback.fst πmap sA)
              rw [hαfstτ]
              rfl
            rw [hfα2, ← NatTrans.naturality_apply]
            rfl
          exact step1.trans (step2.trans step3)
        · apply yonedaEquiv.injective
          simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
          have step1 : (pullback.snd q (yoneda.map sA)).app _
                ((pullback q (yoneda.map sA)).map hg₁.op (ατA.app _ (QA.fromSpecResidueField yQ')))
              = hg₁ ≫ QA.fromSpecResidueField yQ' ≫ pullback.snd πmap sA := by
            rw [NatTrans.naturality_apply]
            have hsndα : (pullback.snd q (yoneda.map sA)).app (op (Spec (QA.residueField yQ')))
                  (ατA.app (op (Spec (QA.residueField yQ'))) (QA.fromSpecResidueField yQ'))
                = (yoneda.map (pullback.snd πmap sA)).app (op (Spec (QA.residueField yQ')))
                    (QA.fromSpecResidueField yQ') := by
              show ((ατA ≫ pullback.snd q (yoneda.map sA)).app (op (Spec (QA.residueField yQ')))
                  (QA.fromSpecResidueField yQ'))
                  = (yoneda.map (pullback.snd πmap sA)).app (op (Spec (QA.residueField yQ')))
                    (QA.fromSpecResidueField yQ')
              rw [hαsndτ]
            rw [hsndα]
            rfl
          have step2 : hg₁ ≫ QA.fromSpecResidueField yQ' ≫ pullback.snd πmap sA
              = hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) ≫ pullback.snd πmap sA := by
            calc hg₁ ≫ QA.fromSpecResidueField yQ' ≫ pullback.snd πmap sA
                = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                    ((f₁ ≫ wΛpt.value) ≫ sndQsiteMor) := by
                  rw [hg₁def, ← hwval, ← hsndQmap]
                  exact (congrArg (fun g ↦ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj
                      U.left.property).map f₁ ≫ g)
                    (CategoryTheory.Functor.map_comp _ _ _).symm).trans
                    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
                      (congrArg _ (Category.assoc _ _ _).symm))
              _ = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                    ((f₂ ≫ ρ'.value ≫ ιW) ≫ sndQsiteMor) :=
                  congrArg _ hfst_mor
              _ = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map f₂ ≫
                    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                      (ρ'.value ≫ ιW) ≫
                    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map sndQsiteMor :=
                  CategoryTheory.Functor.map_comp _ _ _
              _ = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map f₂ ≫
                    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ρ'.value ≫
                      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map ιW) ≫
                    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map sndQsiteMor :=
                  congrArg (fun g ↦ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                    f₂ ≫ g ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                      sndQsiteMor) (CategoryTheory.Functor.map_comp _ _ _)
              _ = hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) ≫ pullback.snd πmap sA := by
                  rw [hg₂def, hιWmap, hsndQmap]
                  exact congrArg (fun g ↦ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                    f₂ ≫ ((g ≫ Scheme.Opens.ι W.val) ≫ pullback.snd πmap sA)) hs₂def.symm
          have step3 : hg₂ ≫ (s₂ ≫ Scheme.Opens.ι W.val) ≫ pullback.snd πmap sA
              = (pullback.snd q (yoneda.map sA)).app _
                ((pullback q (yoneda.map sA)).map hg₂.op
                  (ατA.app _ (s₂ ≫ Scheme.Opens.ι W.val))) := by
            rw [NatTrans.naturality_apply]
            have hsndα2 : (pullback.snd q (yoneda.map sA)).app
                  (op (Spec (CommRingCat.of ρ'.carrier)))
                  (ατA.app (op (Spec (CommRingCat.of ρ'.carrier)))
                    (s₂ ≫ Scheme.Opens.ι W.val))
                = (yoneda.map (pullback.snd πmap sA)).app
                    (op (Spec (CommRingCat.of ρ'.carrier))) (s₂ ≫ Scheme.Opens.ι W.val) := by
              show ((ατA ≫ pullback.snd q (yoneda.map sA)).app
                  (op (Spec (CommRingCat.of ρ'.carrier))) (s₂ ≫ Scheme.Opens.ι W.val))
                  = (yoneda.map (pullback.snd πmap sA)).app
                    (op (Spec (CommRingCat.of ρ'.carrier))) (s₂ ≫ Scheme.Opens.ι W.val)
              rw [hαsndτ]
            rw [hsndα2]
            rfl
          exact step1.trans (step2.trans step3)
      refine ⟨W, hW, y, ?_⟩
      exact ((Points.sound hR1).trans (Points.sound hR2)).trans hmkb

  have compact_tau_of_cover : ∀ S : Finset {U : QA.Opens // IsAffineOpen U},
      (∀ pt : Points (pullback q (yoneda.map sA)), ∃ W ∈ S, ∃ y : ↥W.val,
        pt = Points.map (yoneda.map (Scheme.Opens.ι W.val) ≫ ατA) (schemePoint W.val y)) →
      CompactSpace (Points (pullback q (yoneda.map sA))) := by
    have hcont_chart : ∀ {F : SchemePresheaf.{u}} {U : Scheme.{u}} (u : yoneda.obj U ⟶ F),
        Continuous (fun y : U => Points.map u (schemePoint U y)) := by
      intro F U u
      rw [continuous_def]
      intro s hs
      simp only [isOpen_iSup_iff] at hs
      exact isOpen_coinduced.mp (hs U u)
    have hcont_sp : ∀ (U : Scheme.{u}), Continuous (fun y : U => schemePoint U y) := by
      intro U
      have h := hcont_chart (U := U) (𝟙 (yoneda.obj U))
      convert h using 1
      funext y
      exact (pointsMap_id _ _).symm
    have hcont_map : ∀ {F G : SchemePresheaf.{u}} (φ : F ⟶ G), Continuous (Points.map φ) := by
      intro F G φ
      rw [continuous_def]
      intro s hs
      simp only [isOpen_iSup_iff] at hs ⊢
      intro U u
      rw [isOpen_coinduced]
      have heq : (fun y : U => Points.map u (schemePoint U y)) ⁻¹' (Points.map φ ⁻¹' s) =
          (fun y : U => Points.map (u ≫ φ) (schemePoint U y)) ⁻¹' s := by
        ext y
        simp only [Set.mem_preimage, pointsMap_comp]
      rw [heq]
      exact isOpen_coinduced.mp (hs U (u ≫ φ))
    intro S hS
    have hcompW : ∀ W ∈ S, IsCompact (Set.univ : Set ↥W.val) := by
      intro W hW
      haveI : IsAffine W.val := W.2
      exact isCompact_univ_iff.mpr (Scheme.compactSpace_of_isAffine (X := W.val))
    have hcont : ∀ W : {U : QA.Opens // IsAffineOpen U},
        Continuous (fun y : ↥W.val => Points.map (yoneda.map (Scheme.Opens.ι W.val) ≫ ατA)
          (schemePoint W.val y)) := by
      intro W
      have h1 : Continuous (fun y : ↥W.val => schemePoint W.val y) := hcont_sp W.val
      exact (hcont_map _).comp h1
    rw [← isCompact_univ_iff]
    have hunion : (Set.univ : Set (Points (pullback q (yoneda.map sA)))) =
        ⋃ W ∈ S, (fun y : ↥W.val => Points.map (yoneda.map (Scheme.Opens.ι W.val) ≫ ατA)
          (schemePoint W.val y)) '' Set.univ := by
      ext pt
      constructor
      · intro _
        obtain ⟨W, hW, y, hy⟩ := hS pt
        exact Set.mem_iUnion.2 ⟨W, Set.mem_iUnion.2 ⟨hW, ⟨y, Set.mem_univ y, hy.symm⟩⟩⟩
      · intro _
        exact Set.mem_univ pt
    rw [hunion]
    exact (Finset.finite_toSet S).isCompact_biUnion
      (fun W hW => (hcompW W (Finset.mem_coe.mp hW)).image (hcont W))
  have compact_space_of_cover : ∀ S : Finset {U : QA.Opens // IsAffineOpen U},
      (∀ pt : Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property PsiteA, ∃ W ∈ S,
        ∃ y : Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property
            (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
              (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit
                B.cutoff_isStrongPrelimit (Scheme.Opens.ι W.val) hQA)
              (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap))),
          pt = Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _
            (yoneda.map (Over.homMk (ObjectProperty.homMk (Scheme.Opens.ι W.val)) (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm)) ≫ αsiteA) y) →
      CompactSpace (Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property PsiteA) := by
    intro S hS
    have hcompW : ∀ W ∈ S, CompactSpace (Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property
        (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
          (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
            (Scheme.Opens.ι W.val) hQA)
          (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap)))) := by
      intro W hW
      haveI : IsAffine W.val := W.2
      haveI : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
          (Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
            (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
              (Scheme.Opens.ι W.val) hQA)
            (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap))) := W.2
      haveI : CompactSpace ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).obj
          (Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
            (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
              (Scheme.Opens.ι W.val) hQA)
            (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap))) :=
        Scheme.compactSpace_of_isAffine _
      exact Stacks.AlgebraicGeometry.Space.compactSpace_points_yoneda B U.left.obj U.left.property _
    rw [← isCompact_univ_iff]
    set ιW : ∀ W : {U : QA.Opens // IsAffineOpen U},
        Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property
          (Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
            (Scheme.Opens.ι W.val) hQA)
          (Scheme.Opens.ι W.val ≫ pullback.fst πmap sA ≫ πmap) ⟶ Qsite :=
      fun W => Over.homMk (ObjectProperty.homMk (Scheme.Opens.ι W.val))
        (by exact congrArg ObjectProperty.homMk (Category.assoc _ _ _).symm) with hιWdef
    have hunion : (Set.univ : Set (Stacks.AlgebraicGeometry.Space.points B U.left.obj U.left.property PsiteA)) =
        ⋃ W ∈ S, (Stacks.AlgebraicGeometry.Space.pointsMap B U.left.obj U.left.property _
          (yoneda.map (ιW W) ≫ αsiteA)) '' Set.univ := by
      ext pt
      constructor
      · intro _
        obtain ⟨W, hW, y, hy⟩ := hS pt
        exact Set.mem_iUnion.2 ⟨W, Set.mem_iUnion.2 ⟨hW, ⟨y, Set.mem_univ y, hy.symm⟩⟩⟩
      · intro _
        exact Set.mem_univ pt
    rw [hunion]
    exact (Finset.finite_toSet S).isCompact_biUnion
      (fun W hW => (isCompact_univ_iff.mpr (hcompW W (Finset.mem_coe.mp hW))).image
        (Stacks.AlgebraicGeometry.Space.continuous_pointsMap B U.left.obj U.left.property _))
  rw [Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_iff_compactSpace_points B U.left.obj U.left.property
    PsiteA hPsiteA_alg]
  constructor
  · intro hTau
    obtain ⟨S, hS⟩ := tau_cover_of_compact hTau
    exact compact_space_of_cover S (tau_to_space S hS)
  · intro hSpace
    obtain ⟨S, hS⟩ := space_cover_of_compact hSpace
    exact compact_tau_of_cover S (space_to_tau S hS)

/-- Compatible points of two scheme presheaves lift to their pullback. The common
field extension makes the two representatives compatible in the presheaf itself,
as in StacksFrontier’s `Space.exists_points_of_isPullback` (Stacks Project 03H4). -/
private theorem exists_point_of_presheaf_isPullback {P X Y Z : SchemePresheaf.{u}}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = Points.map g y) :
    ∃ z : Points P, Points.map a z = x ∧ Points.map b z = y := by
  obtain ⟨x, rfl⟩ := Points.exists_rep x
  obtain ⟨y, rfl⟩ := Points.exists_rep y
  rw [Points.map_mk, Points.map_mk] at hxy
  obtain ⟨L, hL, l, r, e⟩ := points_mk_eq_iff.mp hxy
  have hw : yonedaEquiv.symm (X.map l.op x.x) ≫ f =
      yonedaEquiv.symm (Y.map r.op y.x) ≫ g := by
    change Z.map l.op (f.app (op x.S) x.x) = Z.map r.op (g.app (op y.S) y.x) at e
    simp only [yonedaEquiv_symm_naturality_right, NatTrans.naturality_apply, e]
  let t := h.lift (yonedaEquiv.symm (X.map l.op x.x))
    (yonedaEquiv.symm (Y.map r.op y.x)) hw
  refine ⟨Points.mk ⟨L, hL, yonedaEquiv t⟩, ?_, ?_⟩
  · rw [Points.map_mk]
    apply Points.sound
    refine ⟨L, hL, 𝟙 _, l, ?_⟩
    simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
    change a.app _ (yonedaEquiv t) = X.map l.op x.x
    rw [← yonedaEquiv_comp,
      show t ≫ a = yonedaEquiv.symm (X.map l.op x.x) from h.lift_fst _ _ _,
      Equiv.apply_symm_apply]
  · rw [Points.map_mk]
    apply Points.sound
    refine ⟨L, hL, 𝟙 _, r, ?_⟩
    simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
    change b.app _ (yonedaEquiv t) = Y.map r.op y.x
    rw [← yonedaEquiv_comp,
      show t ≫ b = yonedaEquiv.symm (Y.map r.op y.x) from h.lift_snd _ _ _,
      Equiv.apply_symm_apply]

/-- Over an affine base, an algebraic space with compact point space has compact
point space after every affine base change. Use the finite affine chart argument
of Stacks Project, Lemma 66.6.3 (03H6), and base change each of the selected charts. -/
private theorem compactSpace_points_pullback_over_affine {G : SchemePresheaf.{u}}
    (hG : Spaces.IsAlgebraicSpace G) {A V : Scheme.{u}} [IsAffine A] [IsAffine V]
    (p : G ⟶ yoneda.obj A) (v : V ⟶ A) (hcompact : CompactSpace (Points G)) :
    CompactSpace (Points (pullback p (yoneda.map v))) := by
  classical
  obtain ⟨T, a, ha⟩ := hG.exists_etaleAtlas
  let C := T.affineCover
  let chart (i : C.I₀) : yoneda.obj (C.X i) ⟶ G := yoneda.map (C.f i) ≫ a
  let image (i : C.I₀) : Set (Points G) :=
    (fun t : T => Points.map a (schemePoint T t)) '' Set.range (C.f i)
  have hopen (i : C.I₀) : IsOpen (image i) :=
    etale_points_isOpenMap a ha.etale _ (C.f i).opensRange.is_open'
  have hcover : (Set.univ : Set (Points G)) ⊆ ⋃ i, image i := by
    intro pt _
    obtain ⟨x, rfl⟩ := etaleAtlas_points_surjective a ha pt
    exact Set.mem_iUnion.2 ⟨C.idx x, x, C.covers x, rfl⟩
  obtain ⟨I, hI⟩ := (@isCompact_univ _ _ hcompact).elim_finite_subcover image hopen hcover
  let f (i : C.I₀) : C.X i ⟶ A := yoneda.preimage (chart i ≫ p)
  have hf (i : C.I₀) : yoneda.map (f i) = chart i ≫ p := yoneda.map_preimage _
  let μ (i : C.I₀) : yoneda.obj (pullback (f i) v) ⟶ pullback p (yoneda.map v) :=
    pullback.lift (yoneda.map (pullback.fst (f i) v) ≫ chart i)
      (yoneda.map (pullback.snd (f i) v)) (by
        rw [Category.assoc, ← hf, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition])
  have hpb (i : C.I₀) : IsPullback (yoneda.map (pullback.fst (f i) v)) (μ i)
      (chart i) (pullback.fst p (yoneda.map v)) := by
    have hlarge := IsPullback.of_hasPullback p (yoneda.map v)
    refine (IsPullback.paste_vert_iff hlarge ?_).mp ?_
    · exact (pullback.lift_fst _ _ _).symm
    · simpa only [μ, pullback.lift_snd, ← hf] using
        (IsPullback.of_hasPullback (f i) v).map yoneda
  have hcov : (Set.univ : Set (Points (pullback p (yoneda.map v)))) ⊆
      ⋃ i ∈ I, Set.range (Points.map (μ i)) := by
    intro pt _
    obtain ⟨i, hi, _, ⟨x, rfl⟩, hxp⟩ := Set.mem_iUnion₂.1
      (hI (Set.mem_univ (Points.map (pullback.fst p (yoneda.map v)) pt)))
    have hEq : Points.map (chart i) (schemePoint (C.X i) x) =
        Points.map (pullback.fst p (yoneda.map v)) pt := by
      rw [show chart i = yoneda.map (C.f i) ≫ a from rfl, pointsMap_comp, schemePoint_map]
      exact hxp
    obtain ⟨z, _, hz⟩ := exists_point_of_presheaf_isPullback (hpb i) _ _ hEq
    exact Set.mem_iUnion₂.2 ⟨i, hi, z, hz⟩
  refine ⟨(I.isCompact_biUnion fun i _ => ?_).of_isClosed_subset isClosed_univ hcov⟩
  have : IsAffine (C.X i) := by infer_instance
  have : IsAffine (pullback (f i) v) := by infer_instance
  let P : Scheme.{u} := pullback (f i) v
  have : CompactSpace P := Scheme.compactSpace_of_isAffine P
  have hs : Function.Surjective (schemePoint P) := by
    simpa only [pointsMap_id] using
      etaleAtlas_points_surjective (𝟙 (yoneda.obj P)) (Spaces.EtaleAtlas.of_isIso _)
  have hcont : Continuous (fun y : P => Points.map (μ i) (schemePoint P y)) := by
    rw [continuous_def]
    intro S hS
    simp only [isOpen_iSup_iff] at hS
    exact isOpen_coinduced.mp (hS P (μ i))
  have heq : Set.range (Points.map (μ i)) =
      Set.range (fun y : P => Points.map (μ i) (schemePoint P y)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨y, rfl⟩ := hs w
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨schemePoint P y, rfl⟩
  rw [heq]
  exact isCompact_range hcont

/-- The affine test of Stacks Project, Lemma 67.8.8 (03KG), can be restricted
to the affine opens of a scheme target. For an arbitrary affine test scheme take
a finite affine open refinement of the inverse images of the target's affine opens. -/
private theorem isQuasiCompactHom_of_compact_affine_opens {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) {T : Scheme.{u}} (q : F ⟶ yoneda.obj T)
    (h : ∀ (A : T.Opens), IsAffineOpen A →
      CompactSpace (Points (pullback q (yoneda.map A.ι)))) : IsQuasiCompactHom q := by
  classical
  refine (isQuasiCompactHom_iff q).2 fun V hV s => ?_
  have : IsAffine V := hV
  have : CompactSpace V := Scheme.compactSpace_of_isAffine _
  have hlocal (x : V) : ∃ (A : T.Opens) (W : V.Opens),
      IsAffineOpen A ∧ IsAffineOpen W ∧ x ∈ W ∧ W.carrier ⊆ s ⁻¹ᵁ A := by
    obtain ⟨A, hA, hxA, _⟩ := exists_isAffineOpen_mem_and_subset
      (X := T) (U := ⊤) (x := s x) trivial
    obtain ⟨W, hW, hxW, hsub⟩ := exists_isAffineOpen_mem_and_subset
      (X := V) (U := s ⁻¹ᵁ A) (x := x) hxA
    exact ⟨A, W, hA, hW, hxW, hsub⟩
  choose A W hA hW hx hsub using hlocal
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover (fun i => (W i : Set V))
    (fun i => (W i).is_open') (fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩)
  let G := pullback q (yoneda.map s)
  let p : G ⟶ yoneda.obj V := pullback.snd _ _
  let j (i : V) : (W i : Scheme.{u}) ⟶ V := (W i).ι
  have hcompact (i : V) : CompactSpace (Points (pullback p (yoneda.map (j i)))) := by
    let t : (W i : Scheme.{u}) ⟶ (A i : Scheme.{u}) :=
      IsOpenImmersion.lift (A i).ι (j i ≫ s) (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨s (j i y), hsub i y.2⟩, rfl⟩)
    have ht : t ≫ (A i).ι = j i ≫ s := IsOpenImmersion.lift_fac _ _ _
    let H := pullback q (yoneda.map (A i).ι)
    let r : H ⟶ yoneda.obj (A i : Scheme.{u}) := pullback.snd _ _
    have hH : Spaces.IsAlgebraicSpace H := HodgeAtoms.Stack.isAlgebraicSpace_pullback _ _
      hF (Spaces.IsAlgebraicSpace.yoneda_obj _) (Spaces.IsAlgebraicSpace.yoneda_obj _)
    have : IsAffine (A i : Scheme.{u}) := hA i
    have : IsAffine (W i : Scheme.{u}) := hW i
    have : CompactSpace (Points (pullback r (yoneda.map t))) :=
      compactSpace_points_pullback_over_affine hH r t (h (A i) (hA i))
    have left : IsPullback
        (pullback.fst r (yoneda.map t) ≫ pullback.fst q (yoneda.map (A i).ι))
        (pullback.snd r (yoneda.map t)) q (yoneda.map (j i ≫ s)) := by
      have H₁ := (IsPullback.of_hasPullback q (yoneda.map (A i).ι))
      have H₂ := (IsPullback.of_hasPullback r (yoneda.map t))
      simpa only [r, ← yoneda.map_comp, ht] using (H₂.paste_horiz H₁)
    have right : IsPullback
        (pullback.fst p (yoneda.map (j i)) ≫ pullback.fst q (yoneda.map s))
        (pullback.snd p (yoneda.map (j i))) q (yoneda.map (j i ≫ s)) := by
      have H₁ := (IsPullback.of_hasPullback q (yoneda.map s))
      have H₂ := (IsPullback.of_hasPullback p (yoneda.map (j i)))
      simpa only [p, ← yoneda.map_comp] using (H₂.paste_horiz H₁)
    let e := left.isoIsPullback _ _ right
    have he := pointsMap_isHomeomorph e.hom
    exact Function.Surjective.compactSpace he.continuous he.surjective
  have hcov : (Set.univ : Set (Points G)) ⊆
      ⋃ i ∈ I, Set.range (Points.map (pullback.fst p (yoneda.map (j i)))) := by
    intro pt _
    have hs : Function.Surjective (schemePoint V) := by
      simpa only [pointsMap_id] using
        etaleAtlas_points_surjective (𝟙 (yoneda.obj V)) (Spaces.EtaleAtlas.of_isIso _)
    obtain ⟨x, hx⟩ := hs (Points.map p pt)
    obtain ⟨i, hi, hw⟩ := Set.mem_iUnion₂.1 (hI (Set.mem_univ x))
    have he : Points.map p pt = Points.map (yoneda.map (j i)) (schemePoint (W i) ⟨x, hw⟩) := by
      exact hx.symm.trans
        (schemePoint_map (j i) (show ↥(W i : Scheme.{u}) from ⟨x, hw⟩)).symm
    obtain ⟨z, hz, _⟩ := exists_point_of_presheaf_isPullback
      (IsPullback.of_hasPullback p (yoneda.map (j i))) _ _ he
    exact Set.mem_iUnion₂.2 ⟨i, hi, z, hz⟩
  refine ⟨(I.isCompact_biUnion fun i _ => ?_).of_isClosed_subset isClosed_univ hcov⟩
  have := hcompact i
  exact isCompact_range (pointsMap_continuous _)

/-- Step of `isFiniteType_iff_isFiniteType_spaceRestriction`: quasi-compactness of `q`
(read on affine schemes over all schemes) is quasi-compactness of the structural morphism
of the restriction of `F` to the big fppf site of `U.left.obj`, read to the terminal
representable presheaf of that site. The proof goes through affine pullbacks over the
site: for affine `V` in `B` over `U.left.obj`, compactness of the TauCeti points of
`F ×_{U.left.obj} V` is quasi-compactness of the restricted pullback on the site. -/
theorem isQuasiCompact_toYonedaId_iff_isQuasiCompactHom (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor) :
    Stacks.AlgebraicGeometry.Space.IsQuasiCompact B U.left.obj U.left.property
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (spaceRestriction B U.left.obj U.left.property F q).toFunctor) ↔
      IsQuasiCompactHom q := by
  have key : ∀ (A : Scheme.{u}) (hA : B.Contains A) (sA : A ⟶ U.left.obj),
      CompactSpace (Points (pullback q (yoneda.map sA))) ↔
        Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B U.left.obj U.left.property
          (pullback (yoneda.map (Over.homMk (ObjectProperty.homMk sA) (by simp) :
              Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hA sA ⟶
                Over.mk (𝟙 (B.obj U.left.property))))
            (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (spaceRestriction B U.left.obj U.left.property F q).toFunctor)) :=
    quasiCompactToYonedaId_of_atlas B S hS U F hF q π hπ hG

  let T : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property :=
    Over.mk (𝟙 (B.obj U.left.property))
  let G := (spaceRestriction B U.left.obj U.left.property F q).toFunctor
  let p : G ⟶ yoneda.obj T := Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property G
  have htests := (Stacks.AlgebraicGeometry.Space.isQuasiCompact_tfae B U.left.obj U.left.property hG
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B U.left.obj U.left.property T) p).out 1 3
  constructor
  · intro h
    apply isQuasiCompactHom_of_compact_affine_opens hF q
    intro A hA
    have hsmall : B.Contains (A : Scheme.{u}) :=
      Stacks.AlgebraicGeometry.Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit A.ι U.left.property
    let V := Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hsmall A.ι
    let j : V ⟶ T := Over.homMk (ObjectProperty.homMk A.ι)
      (by exact Category.comp_id _)
    exact (key (A : Scheme.{u}) hsmall A.ι).2 (htests.mp h V (yoneda.map j) hA)
  · intro h
    apply htests.mpr
    intro V g hV
    let j : V ⟶ T := Over.homMk V.hom (by simp [T])
    have hterm : IsTerminal (yoneda.obj T) :=
      (Over.mkIdTerminal (X := B.obj U.left.property)).isTerminalObj yoneda _
    have he : g = yoneda.map j := hterm.hom_ext _ _
    rw [he]
    exact (key V.left.obj V.left.property (B.inclusion.map V.hom)).1
      ((isQuasiCompactHom_iff q).mp h V.left.obj hV (B.inclusion.map V.hom))

end HodgeAtoms.Stack.StacksBridge

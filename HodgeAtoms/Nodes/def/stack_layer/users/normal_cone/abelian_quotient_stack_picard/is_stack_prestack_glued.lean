module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack_effective_descent.carrier_descent
import TauCeti.CategoryTheory.Sites.Descent.PseudofunctorSheafOver
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom

public section

universe w v u

open CategoryTheory Opposite Pseudofunctor LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- Lifting sheaves of sets preserves the pullback of a map, including the slice
composition identifications in `pullHom`. -/
private theorem prestackPullHom_ulift {S X Y : C} (a : X ⟶ S) (g : Y ⟶ X)
    (b : Y ⟶ S) (hb : g ≫ a = b)
    {P Q : Sheaf (J.over S) (Type w)}
    (φ : (J.overMapPullback (Type w) a).obj P ⟶ (J.overMapPullback (Type w) a).obj Q) :
    pullHom (F := J.pseudofunctorOver (Type (max u v w)))
      (M₁ := (sheafCompose (J.over S) uliftFunctor.{max u v, w}).obj P)
      (M₂ := (sheafCompose (J.over S) uliftFunctor.{max u v, w}).obj Q)
      ((sheafCompose (J.over X) uliftFunctor.{max u v, w}).map φ) g b b hb hb =
      (sheafCompose (J.over Y) uliftFunctor.{max u v, w}).map
        (pullHom (F := J.pseudofunctorOver (Type w)) (M₁ := P) (M₂ := Q) φ g b b hb hb) := by
  subst hb
  let L := sheafCompose (J.over Y) uliftFunctor.{max u v, w}
  let c₁ := (J.overMapPullbackComp (Type w) g a).inv.app P
  let c₂ := (J.overMapPullbackComp (Type w) g a).hom.app Q
  let ψ := (J.overMapPullback (Type w) g).map φ
  change L.map c₁ ≫ L.map ψ ≫ L.map c₂ = L.map (c₁ ≫ ψ ≫ c₂)
  exact ((L.map_comp c₁ (ψ ≫ c₂)).trans
    (congrArg (L.map c₁ ≫ ·) (L.map_comp ψ c₂))).symm

/-- Let `J` be a Grothendieck topology on `C`, let `A B : Sheaf J AddCommGrpCat` and
`d : A ⟶ B`, let `a : X ⟶ S` and `g : Y ⟶ X` in `C` with `b : Y ⟶ S` satisfying
`g ≫ a = b`, and let `M` be a quotient object over `S`. Write `c` for the composition
comparison of the quotient pseudofunctor `abelianQuotientStack J A B d` at these arrows
and `e` for the composition comparison of the sheaf pseudofunctor
`J.pseudofunctorOver (Type w)` at the same arrows. Then the underlying sheaf morphism
of the hom-component of `c` at `M` equals the hom-component of `e` at the underlying
torsor sheaf `M.torsor.sheaf`, and the underlying sheaf morphism of the inv-component
of `c` at `M` equals the inv-component of `e` at `M.torsor.sheaf`. -/
private theorem prestackMapComp_sheaf {S X Y : C} (a : X ⟶ S) (g : Y ⟶ X)
    (b : Y ⟶ S) (hb : g ≫ a = b) (M : sliceQuotientObjects J A B d S) :
    let c := (abelianQuotientStack J A B d).mapComp' a.op.toLoc g.op.toLoc b.op.toLoc
      (by subst hb; rfl)
    let e := (J.pseudofunctorOver (Type w)).mapComp' a.op.toLoc g.op.toLoc b.op.toLoc
      (by subst hb; rfl)
    (c.hom.toNatTrans.app M).toIso.hom.hom = e.hom.toNatTrans.app M.torsor.sheaf ∧
      (c.inv.toNatTrans.app M).toIso.hom.hom = e.inv.toNatTrans.app M.torsor.sheaf := by
  subst hb
  change ((QuotientObject.pullbackCompIso J A B d g a).hom.app M).toIso.hom.hom =
      (J.overMapPullbackComp (Type w) g a).inv.app M.torsor.sheaf ∧
    ((QuotientObject.pullbackCompIso J A B d g a).inv.app M).toIso.hom.hom =
      (J.overMapPullbackComp (Type w) g a).hom.app M.torsor.sheaf
  refine ⟨QuotientObject.pullbackCompIso_hom_app_sheaf J A B d g a M, ?_⟩
  have h := congrArg (fun k => (QuotientIso.toIso k).hom.hom)
    ((QuotientObject.pullbackCompIso J A B d g a).hom_inv_id_app M)
  change ((QuotientObject.pullbackCompIso J A B d g a).hom.app M).toIso.hom.hom ≫
    _ = 𝟙 _ at h
  rw [QuotientObject.pullbackCompIso_hom_app_sheaf] at h
  let e := (J.overMapPullbackComp (Type w) g a).app M.torsor.sheaf
  exact (cancel_epi e.inv).1 (h.trans e.inv_hom_id.symm)

/-- Equality of sections of a small sheaf can be tested after restriction to the slices
of a covering family, by the injectivity part of TauCeti's gluing equivalence. -/
private theorem prestackSection_ext {X : C} (R : Sieve X) (hR : R ∈ J X)
    {P : Sheaf (J.over X) (Type w)} {W : (Over X)ᵒᵖ} {p q : P.obj.obj W}
    (h : ∀ (i : R.arrows.category) (Z : Over i.obj.left) (a : Z.left ⟶ W.unop.left)
      (ha : a ≫ W.unop.hom = Z.hom ≫ i.obj.hom),
      P.obj.map (Over.homMk a ha : (Over.map i.obj.hom).obj Z ⟶ W.unop).op p =
        P.obj.map (Over.homMk a ha : (Over.map i.obj.hom).obj Z ⟶ W.unop).op q) : p = q := by
  let P' := (sheafCompose (J.over X) uliftFunctor.{max u v, w}).obj P
  have hF : Sieve.ofArrows (fun i : R.arrows.category => i.obj.left)
      (fun i => i.obj.hom) ∈ J X := by simpa only [Sieve.ofArrows_category] using hR
  have e : (ULift.up p : P'.obj.obj W) = ULift.up q := by
    apply (GrothendieckTopology.pseudofunctorOver.bijective_toGlue_app (M := P') hF W).1
    apply GrothendieckTopology.pseudofunctorOver.GlueSection.ext
    funext i Z a ha
    simp only [GrothendieckTopology.pseudofunctorOver.toGlue_app_apply,
      GrothendieckTopology.pseudofunctorOver.toGlueSection_val]
    exact congrArg ULift.up (h i Z a ha)
  exact ULift.up.inj e

/-- Every compatible family of morphisms of `[B/A]` over a covering sieve amalgamates:
there is a morphism over `U` restricting to each member. We apply TauCeti's
`GrothendieckTopology.isStack_pseudofunctorOver` to the lifted carrier sheaves and recover
equivariance on the covering slices, as in TauCeti's torsor descent proof. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_picard.is_stack.prestack.glued"]
theorem abelianQuotientStack_presheafHom_glued :
    ∀ {S : C} (M N : (abelianQuotientStack J A B d).obj (.mk (op S)))
      {U : Over S} (R : Sieve U), R ∈ (J.over S) U →
      ∀ (s : Presieve.FamilyOfElements ((abelianQuotientStack J A B d).presheafHom M N) R.arrows),
        s.Compatible → ∃ t, s.IsAmalgamation t := by
  classical
  intro S M N U R hR s hs
  let F := abelianQuotientStack J A B d
  let G := J.pseudofunctorOver (Type (max u v w))
  let G₀ := J.pseudofunctorOver (Type w)
  let L (X : C) := sheafCompose (J.over X) uliftFunctor.{max u v, w}
  let P := M.torsor.sheaf
  let Q := N.torsor.sheaf
  let M' : sliceQuotientObjects J A B d U.left :=
    (F.map U.hom.op.toLoc).toFunctor.obj M
  let N' : sliceQuotientObjects J A B d U.left :=
    (F.map U.hom.op.toLoc).toFunctor.obj N
  let P' := (L S).obj P
  let Q' := (L S).obj Q
  haveI : G.IsStack J := GrothendieckTopology.isStack_pseudofunctorOver.{w} J
  have hforget {X Y : C} (a : X ⟶ S) (g : Y ⟶ X) (b : Y ⟶ S) (hb : g ≫ a = b)
      (φ : (F.map a.op.toLoc).toFunctor.obj M ⟶ (F.map a.op.toLoc).toFunctor.obj N) :
      (pullHom (F := F) φ g b b hb hb).toIso.hom.hom =
        pullHom (F := G₀) (M₁ := P) (M₂ := Q) φ.toIso.hom.hom g b b hb hb := by
    subst hb
    exact QuotientIso.pullHom_sheaf J A B d a a g φ
  let s' : Presieve.FamilyOfElements (G.presheafHom P' Q') R.arrows :=
    fun T f hf => (L T.left).map (s f hf).toIso.hom.hom
  have hs' : s'.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible s').2
    intro T V f g hf
    have e := hs.to_sieveCompatible f g hf
    change _ = pullHom (F := F) (s f hf) g.left V.hom V.hom (Over.w g) (Over.w g) at e
    change (L V.left).map (s (g ≫ f) (R.downward_closed hf g)).toIso.hom.hom =
      pullHom (F := G) (M₁ := P') (M₂ := Q') ((L T.left).map (s f hf).toIso.hom.hom)
        g.left V.hom V.hom (Over.w g) (Over.w g)
    exact (congrArg (fun k => (L V.left).map (QuotientIso.toIso k).hom.hom) e).trans
      ((congrArg (L V.left).map (hforget T.hom g.left V.hom (Over.w g) (s f hf))).trans
        (prestackPullHom_ulift J T.hom g.left V.hom (Over.w g) (s f hf).toIso.hom.hom).symm)
  have hSheaf := (G.sheafHom J P' Q').property
  rw [isSheaf_iff_isSheaf_of_type] at hSheaf
  obtain ⟨φ, hφ, -⟩ := hSheaf R hR s' hs'
  change (L U.left).obj M'.torsor.sheaf ⟶ (L U.left).obj N'.torsor.sheaf at φ
  let ψ : M'.torsor.sheaf ⟶ N'.torsor.sheaf := (L U.left).preimage φ
  have hψ {T : Over S} (f : T ⟶ U) (hf : R f) :
      pullHom (F := G₀) (M₁ := P) (M₂ := Q) ψ f.left T.hom T.hom (Over.w f) (Over.w f) =
        (s f hf).toIso.hom.hom := by
    apply (L T.left).map_injective
    have h := hφ f hf
    change pullHom (F := G) (M₁ := P') (M₂ := Q') φ f.left T.hom T.hom
      (Over.w f) (Over.w f) = (L T.left).map (s f hf).toIso.hom.hom at h
    refine (prestackPullHom_ulift J U.hom f.left T.hom (Over.w f) ψ).symm.trans ?_
    have hp : (L U.left).map ψ = φ := (L U.left).map_preimage φ
    exact (congrArg (fun k => pullHom (F := G) (M₁ := P') (M₂ := Q') k f.left T.hom T.hom
      (Over.w f) (Over.w f)) hp).trans h
  let R' := (Sieve.overEquiv U) R
  have hR' : R' ∈ J U.left := (J.mem_over_iff R).1 hR
  have hlocal {T : Over S} (f : T ⟶ U) (hf : R f) :
      ∃ m : (F.map f.left.op.toLoc).toFunctor.obj M' ⟶
          (F.map f.left.op.toLoc).toFunctor.obj N',
        (J.overMapPullback (Type w) f.left).map ψ = m.toIso.hom.hom := by
    have h : f.left ≫ U.hom = T.hom := Over.w f
    let e := F.mapComp' U.hom.op.toLoc f.left.op.toLoc T.hom.op.toLoc (by rw [← h]; rfl)
    refine ⟨e.inv.toNatTrans.app M ≫ s f hf ≫ e.hom.toNatTrans.app N, ?_⟩
    have hM := (prestackMapComp_sheaf J A B d U.hom f.left T.hom h M).2
    have hN := (prestackMapComp_sheaf J A B d U.hom f.left T.hom h N).1
    have eq := map_eq_pullHom (F := G₀) (M₁ := P) (M₂ := Q) ψ f.left T.hom T.hom h h
    rw [hψ f hf] at eq
    exact eq.trans (congrArg₂ (· ≫ ·) hM.symm
      (congrArg ((s f hf).toIso.hom.hom ≫ ·) hN.symm))
  have hlocal' (i : R'.arrows.category) (Z : Over i.obj.left) :
      let W := op ((Over.map i.obj.hom).obj Z)
      (∀ (g : ((abelianSheafToGrpSheaf (J.over U.left)).obj (A.over U.left)).obj.obj W)
        (p : M'.torsor.sheaf.obj.obj W), ψ.hom.app W (g • p) = g • ψ.hom.app W p) ∧
      (∀ (p : M'.torsor.sheaf.obj.obj W),
        N'.toB W.unop (ψ.hom.app W p) = M'.toB W.unop p) := by
    let r := i.obj.hom
    let W := op ((Over.map r).obj Z)
    let f : Over.mk (r ≫ U.hom) ⟶ U := Over.homMk r rfl
    have hf : R f := (Sieve.overEquiv_iff R r).1 i.property
    obtain ⟨m, hm⟩ := hlocal f hf
    have h (p : M'.torsor.sheaf.obj.obj W) :
        ψ.hom.app W p = m.toIso.hom.hom.hom.app (op Z) p :=
      congrArg (fun k => k.hom.app (op Z) p) hm
    refine ⟨?_, ?_⟩
    · intro g p
      obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U.left) W).surjective g
      rw [← ofAdd_toAdd a]
      let b := abelianSheafToGrpSheafObjEquiv (A.over i.obj.left) (op Z)
        (Multiplicative.ofAdd a.toAdd)
      have hM := Torsor.pullback_smul J A r M'.torsor Z a.toAdd p
      have hN := Torsor.pullback_smul J A r N'.torsor Z a.toAdd
        (m.toIso.hom.hom.hom.app (op Z) p)
      exact (h _).trans ((congrArg (m.toIso.hom.hom.hom.app (op Z)) hM.symm).trans
        ((m.toIso.hom.map_smul (op Z) b p).trans
          (hN.trans (congrArg (fun x => _ • x) (h p).symm))))
    · intro p
      exact (congrArg (N'.toB W.unop) (h p)).trans (m.compatible Z p)
  have hequiv : ∀ W (g : ((abelianSheafToGrpSheaf (J.over U.left)).obj (A.over U.left)).obj.obj W)
      (p : M'.torsor.sheaf.obj.obj W), ψ.hom.app W (g • p) = g • ψ.hom.app W p := by
    intro W g p
    apply prestackSection_ext J R' hR' (P := N'.torsor.sheaf)
    intro i Z a ha
    let W' := (Over.map i.obj.hom).obj Z
    let e : W' ⟶ W.unop := Over.homMk a ha
    let g' := ((abelianSheafToGrpSheaf (J.over U.left)).obj (A.over U.left)).obj.map e.op g
    let p' := M'.torsor.sheaf.obj.map e.op p
    calc
      _ = ψ.hom.app (op W') (M'.torsor.sheaf.obj.map e.op (g • p)) :=
        (NatTrans.naturality_apply ψ.hom e.op (g • p)).symm
      _ = ψ.hom.app (op W') (g' • p') :=
        congrArg (ψ.hom.app (op W')) (M'.torsor.map_smul e.op g p)
      _ = g' • ψ.hom.app (op W') p' := (hlocal' i Z).1 g' p'
      _ = g' • N'.torsor.sheaf.obj.map e.op (ψ.hom.app W p) :=
        congrArg (fun z => g' • z) (NatTrans.naturality_apply ψ.hom e.op p)
      _ = _ := (N'.torsor.map_smul e.op g (ψ.hom.app W p)).symm
  have htoB : ∀ (W : Over U.left) (p : M'.torsor.sheaf.obj.obj (op W)),
      N'.toB W (ψ.hom.app (op W) p) = M'.toB W p := by
    intro W p
    let B' := (sheafCompose (J.over U.left) (forget AddCommGrpCat.{w})).obj (B.over U.left)
    apply prestackSection_ext J R' hR' (P := B') (W := op W)
    intro i Z a ha
    let W' := (Over.map i.obj.hom).obj Z
    let e : W' ⟶ W := Over.homMk a ha
    exact (N'.toB_natural e (ψ.hom.app (op W) p)).trans
      ((congrArg (N'.toB W') (NatTrans.naturality_apply ψ.hom e.op p).symm).trans
        (((hlocal' i Z).2 (M'.torsor.sheaf.obj.map e.op p)).trans (M'.toB_natural e p).symm))
  let ψT : M'.torsor ⟶ N'.torsor := ⟨ψ, hequiv⟩
  let t : M' ⟶ N' := ⟨asIso ψT, htoB⟩
  refine ⟨t, ?_⟩
  intro T f hf
  change pullHom (F := F) t f.left T.hom T.hom (Over.w f) (Over.w f) = s f hf
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.hom_ext
  exact (hforget U.hom f.left T.hom (Over.w f) t).trans (hψ f hf)

end HodgeAtoms.Stack

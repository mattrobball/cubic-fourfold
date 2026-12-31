module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_lift
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X : SchPseudofunctor.{u}} (V : AlgebraicSpaceEtaleObject X) {U : AlgSpace.{u}}
  (a b : U ⟶ V.V)
  (α : (ofPresheafHom a.hom ≫ V.v : (ofAlgSpace U).toSchPseudofunctor ⟶ X) ≅
    ofPresheafHom b.hom ≫ V.v)

/-- The locus condition at a point `x ∈ U(T)`: `a x = b x`, and the component of `α` at `x` is
`v` applied to that equality. -/
private def LocusCond (T : Scheme.{u}ᵒᵖ) (x : U.obj.obj T) : Prop :=
  ∃ h : a.hom.app T x = b.hom.app T x,
    (α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (X := T) h)

/-- The modification naturality of `α`, read at a point `x` of `U` over a morphism of schemes. -/
private theorem alpha_naturality_app {T T' : Scheme.{u}ᵒᵖ} (w : T ⟶ T') (x : U.obj.obj T) :
    (α.hom.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (U.obj.map w x))) ≫
      ((ofPresheafHom b.hom ≫ V.v : (ofAlgSpace U).toSchPseudofunctor ⟶ X).naturality
        w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
    ((ofPresheafHom a.hom ≫ V.v : (ofAlgSpace U).toSchPseudofunctor ⟶ X).naturality
        w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
      (X.map w.toLoc).toFunctor.map
        ((α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) := by
  have h := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
    (α.hom.as.naturality w.toLoc)
  exact h

/-- The locus condition is stable under restriction along morphisms of schemes. -/
private theorem locusCond_map {T T' : Scheme.{u}ᵒᵖ} (w : T ⟶ T') {x : U.obj.obj T}
    (hx : LocusCond V a b α T x) : LocusCond V a b α T' (U.obj.map w x) := by
  obtain ⟨h, hα⟩ := hx
  have h' : a.hom.app T' (U.obj.map w x) = b.hom.app T' (U.obj.map w x) := by
    rw [NatTrans.naturality_apply a.hom w x, NatTrans.naturality_apply b.hom w x, h]
  refine ⟨h', ?_⟩
  let ηa : (ofAlgSpace U).toSchPseudofunctor ⟶ X := ofPresheafHom a.hom ≫ V.v
  let ηb : (ofAlgSpace U).toSchPseudofunctor ⟶ X := ofPresheafHom b.hom ≫ V.v
  have hmod := alpha_naturality_app V a b α w x
  let isoK := (Cat.Hom.toNatIso (ηb.naturality w.toLoc)).app (ULift.up (Discrete.mk x))
  apply (Iso.cancel_iso_hom_right _ _ isoK).mp
  change _ ≫ (ηb.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
    _ ≫ (ηb.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))
  refine hmod.trans ?_
  erw [hα]
  have hvnat : (V.v.naturality w.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk (a.hom.app T x))) ≫
      (X.map w.toLoc).toFunctor.map ((V.v.app ⟨T⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk (P := V.V.obj) (X := T)
          (M := ULift.up (Discrete.mk (a.hom.app T x)))
          (N := ULift.up (Discrete.mk (b.hom.app T x))) h)) =
      (V.v.app ⟨T'⟩).toFunctor.map (((ofAlgSpace V.V).toSchPseudofunctor.map w.toLoc).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk (P := V.V.obj) (X := T)
          (M := ULift.up (Discrete.mk (a.hom.app T x)))
          (N := ULift.up (Discrete.mk (b.hom.app T x))) h)) ≫
      (V.v.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (b.hom.app T x))) :=
    ((V.v.naturality w.toLoc).hom.toNatTrans.naturality _).symm
  have key : ∀ {C : Type (u + 1)} [Category.{u} C] {A B D E B' B'' : C} (p : A ⟶ B) (q : B ⟶ D)
      (r : D ⟶ E) (m : B ⟶ B'') (n : B'' ⟶ E) (s : A ⟶ B') (t : B' ⟶ B''),
      q ≫ r = m ≫ n → p ≫ m = s ≫ t → (p ≫ q) ≫ r = s ≫ t ≫ n := by
    intro C _ A B D E B' B'' p q r m n s t h1 h2
    rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]
  erw [CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app, CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  refine key _ _ _ _ _ _ _ hvnat ?_
  refine ((V.v.app ⟨T'⟩).toFunctor.map_comp _ _).symm.trans ?_
  refine Eq.trans ?_ ((V.v.app ⟨T'⟩).toFunctor.map_comp _ _)
  have sub : ∀ (M N : (Pseudofunctor.ofPresheaf.{u + 1} V.V.obj).obj ⟨T'⟩) (p q : M ⟶ N),
      p = q := fun _ _ p q => Subsingleton.elim p q
  exact congrArg _ (sub _ _ _ _)

/-- The presheaf of points of `U` satisfying the locus condition. -/
private def locusPresheaf : SchemePresheaf.{u} where
  obj T := {x : U.obj.obj T // LocusCond V a b α T x}
  map w := TypeCat.ofHom fun x => ⟨U.obj.map w x.1, locusCond_map V a b α w x.2⟩
  map_id _ := by
    ext x
    exact Functor.map_id_apply U.obj _ x.1
  map_comp w w' := by
    ext x
    exact Functor.map_comp_apply U.obj w w' x.1

/-- The inclusion of the locus presheaf into `U`. -/
private def locusIncl : locusPresheaf V a b α ⟶ U.obj where
  app _ := TypeCat.ofHom fun x => x.1
  naturality _ _ _ := rfl

/-- Over a scheme point `zz : h_W ⟶ U`, the presheaf of `g : T ⟶ W` whose image point satisfies
the locus condition. -/
private def slicePresheaf (W : Scheme.{u}) (zz : yoneda.obj W ⟶ U.obj) : SchemePresheaf.{u} where
  obj T := {g : (yoneda.obj W).obj T // LocusCond V a b α T (zz.app T g)}
  map w := TypeCat.ofHom fun g => ⟨(yoneda.obj W).map w g.1, by
    rw [NatTrans.naturality_apply zz w g.1]
    exact locusCond_map V a b α w g.2⟩
  map_id _ := by
    ext g
    exact Functor.map_id_apply (yoneda.obj W) _ g.1
  map_comp w w' := by
    ext g
    exact Functor.map_comp_apply (yoneda.obj W) w w' g.1

/-- The inclusion of the slice presheaf into `h_W`. -/
private def sliceIncl (W : Scheme.{u}) (zz : yoneda.obj W ⟶ U.obj) :
    slicePresheaf V a b α W zz ⟶ yoneda.obj W where
  app _ := TypeCat.ofHom fun g => g.1
  naturality _ _ _ := rfl

/-- The map from the slice presheaf to the locus presheaf. -/
private def sliceToLocus (W : Scheme.{u}) (zz : yoneda.obj W ⟶ U.obj) :
    slicePresheaf V a b α W zz ⟶ locusPresheaf V a b α where
  app T := TypeCat.ofHom fun g => ⟨zz.app T g.1, g.2⟩
  naturality T T' w := by
    ext g
    refine Subtype.ext ?_
    exact NatTrans.naturality_apply zz w g.1

/-- The slice presheaf is the pullback of the locus along `zz`. -/
private theorem slice_isPullback (W : Scheme.{u}) (zz : yoneda.obj W ⟶ U.obj) :
    IsPullback (sliceToLocus V a b α W zz) (sliceIncl V a b α W zz) (locusIncl V a b α) zz := by
  refine IsPullback.of_forall_isPullback_app (fun T => ?_)
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y hxy => Subtype.ext hxy.2, fun x g hxg => ⟨⟨g, ?_⟩, Subtype.ext hxg.symm, rfl⟩⟩
  · ext g
    rfl
  · have hx := x.2
    change x.1 = zz.app T g at hxg
    rw [← hxg]
    exact hx

/-- Abstract form of the restriction compatibility of the section through `a`: with
`N = m ≫ vn` for an isomorphism `m`, and `m ≫ d = 𝟙`, the composite `vn ≫ N⁻¹` is `d`. -/
private theorem compat_aux_refl {C : Type*} [Category C] {P Q R : C} (vn : Q ⟶ R) (ξ : R ⟶ R)
    (N : P ≅ R) (m : P ≅ Q) (c : P ⟶ P) (d : Q ⟶ P) (hξ : ξ = 𝟙 R) (hN : N.hom = m.hom ≫ vn)
    (hc : c = 𝟙 P) (hd : m.hom ≫ d = 𝟙 P) : (vn ≫ ξ ≫ N.inv) ≫ c = d ≫ 𝟙 P := by
  subst hξ hc
  simp only [Category.id_comp, Category.comp_id]
  rw [← cancel_epi m.hom, hd, ← Category.assoc, ← hN, Iso.hom_inv_id]

/-- Abstract form of the restriction compatibility of the section through `b`, whose comparison
is the inverse of a component of `α`. -/
private theorem compat_aux_alpha {C : Type*} [Category C] {P Q Ra Rb A1 B1 Bp : C}
    (vb : Q ⟶ Rb) (Xα : Ra ≅ Rb) (N : P ≅ Ra) (Na : A1 ≅ Ra) (Nb : B1 ≅ Rb) (αw : A1 ≅ B1)
    (φ : P ≅ Bp) (D : P ≅ A1) (E : Bp ≅ B1) (mb : B1 ≅ Q) (c : P ⟶ P) (d : Q ⟶ Bp)
    (hN : N.hom = D.hom ≫ Na.hom) (hmod : αw.hom ≫ Nb.hom = Na.hom ≫ Xα.hom)
    (hnat : D.hom ≫ αw.hom = φ.hom ≫ E.hom) (hNb : Nb.hom = mb.hom ≫ vb) (hc : c = 𝟙 P)
    (hd : mb.hom ≫ d ≫ E.hom = 𝟙 B1) :
    (vb ≫ Xα.inv ≫ N.inv) ≫ c = d ≫ φ.inv := by
  subst hc
  have h1 : Nb.hom ≫ Xα.inv = αw.inv ≫ Na.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, ← hmod, Iso.inv_hom_id_assoc]
  have h2 : Na.hom ≫ N.inv = D.inv := by
    rw [Iso.comp_inv_eq, hN, Iso.inv_hom_id_assoc]
  have h3 : mb.hom ≫ d = E.inv := by
    rw [← Category.comp_id (mb.hom ≫ d), ← E.hom_inv_id, ← Category.assoc, Category.assoc mb.hom,
      hd, Category.id_comp]
  have h4 : αw.inv ≫ D.inv = E.inv ≫ φ.inv := by
    rw [← cancel_epi E.hom, Iso.hom_inv_id_assoc]
    have hE : E.hom = φ.inv ≫ D.hom ≫ αw.hom := by
      rw [hnat, Iso.inv_hom_id_assoc]
    rw [hE]
    simp
  rw [Category.comp_id, ← cancel_epi mb.hom, ← Category.assoc mb.hom d, h3, ← Category.assoc,
    ← hNb, ← Category.assoc, h1, Category.assoc, h2, h4]

/-- If `f ≫ 𝟙 = i⁻¹ ≫ s` with `s = 𝟙` and `f ≫ g = 𝟙`, then `i = g`. -/
private theorem point_aux_of_iso {C : Type*} [Category C] {P Q : C} (i : P ≅ Q) (f : Q ⟶ P)
    (s : P ⟶ P) (hs : s = 𝟙 P) (hw : f ≫ 𝟙 P = i.inv ≫ s) (g : P ⟶ Q) (hfg : f ≫ g = 𝟙 Q) :
    i.hom = g := by
  subst hs
  rw [Category.comp_id, Category.comp_id] at hw
  rw [hw] at hfg
  rw [← Category.comp_id i.hom, ← hfg, Iso.hom_inv_id_assoc]

/-- If `i = g` and `g ≫ f = 𝟙`, then `f ≫ 𝟙 = i⁻¹ ≫ s` for `s = 𝟙`. -/
private theorem iso_aux_of_point {C : Type*} [Category C] {P Q : C} (i : P ≅ Q) (g : P ⟶ Q)
    (f : Q ⟶ P) (s : P ⟶ P) (hig : i.hom = g) (hgf : g ≫ f = 𝟙 P) (hs : s = 𝟙 P) :
    f ≫ 𝟙 P = i.inv ≫ s := by
  subst hs hig
  rw [Category.comp_id, Category.comp_id, ← Category.id_comp f, ← i.inv_hom_id, Category.assoc,
    hgf, Category.comp_id]

/-- Over each scheme point `zz` of `U`, the pullback of the locus is an algebraic space, étale
over the scheme. -/
private theorem locus_slice (W : Scheme.{u}) (zz : yoneda.obj W ⟶ U.obj) :
    ∃ (Y : SchemePresheaf.{u}) (_ : IsAlgebraicSpace Y) (k : Y ⟶ locusPresheaf V a b α)
      (q : Y ⟶ yoneda.obj W), IsPullback k q (locusIncl V a b α) zz ∧ HoldsViaSome @Etale q := by
  let t : (schemeStack W).toSchPseudofunctor ⟶ X := ofPresheafHom (zz ≫ a.hom) ≫ V.v
  obtain ⟨-, -, hrep⟩ := (isRepresentableWith_iff _).mp V.isEtale
  obtain ⟨R, hR⟩ := hrep W t
  have subV : ∀ (T : Scheme.{u}ᵒᵖ) (M N : (Pseudofunctor.ofPresheaf.{u + 1} V.V.obj).obj ⟨T⟩)
      (p q : M ⟶ N), p = q := fun _ _ _ p q => Subsingleton.elim p q
  have subW : ∀ (T : Scheme.{u}ᵒᵖ) (M N : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj ⟨T⟩)
      (p q : M ⟶ N), p = q := fun _ _ _ p q => Subsingleton.elim p q
  obtain ⟨lA, hlA⟩ := R.exists_lift (zz ≫ a.hom) (𝟙 _) (fun T g => Iso.refl _) (by
    intro T T' w g
    have hm : (zz ≫ a.hom).app T' ((yoneda.obj W).map w g) =
        V.V.obj.map w ((zz ≫ a.hom).app T g) := NatTrans.naturality_apply (zz ≫ a.hom) w g
    let m := (V.v.app ⟨T'⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk (P := V.V.obj)
      (X := T') (M := ULift.up (Discrete.mk ((zz ≫ a.hom).app T' ((yoneda.obj W).map w g))))
      (N := ULift.up (Discrete.mk (V.V.obj.map w ((zz ≫ a.hom).app T g)))) hm)
    refine compat_aux_refl _ _ ((Cat.Hom.toNatIso (t.naturality w.toLoc)).app
      (ULift.up (Discrete.mk g))) m _ _ ((X.map w.toLoc).toFunctor.map_id _) ?_ ?_ ?_
    · change ((ofPresheafHom (zz ≫ a.hom) ≫ V.v).naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk g)) = _
      erw [CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      congr 1
    · exact (congrArg (t.app ⟨T'⟩).toFunctor.map (subW _ _ _ _ (𝟙 _))).trans
        ((t.app ⟨T'⟩).toFunctor.map_id _)
    · exact ((V.v.app ⟨T'⟩).toFunctor.map_comp _ _).symm.trans
        ((congrArg (V.v.app ⟨T'⟩).toFunctor.map (subV _ _ _ _ (𝟙 _))).trans
          ((V.v.app ⟨T'⟩).toFunctor.map_id _)))
  let αc : ∀ (T : Scheme.{u}ᵒᵖ) (x : U.obj.obj T),
      (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (a.hom.app T x))) ≅
        (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (b.hom.app T x))) := fun T x =>
    { hom := (α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
      inv := (α.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
      hom_inv_id := congrArg (fun τ => (τ.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
        α.hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
        α.inv_hom_id }
  obtain ⟨lB, hlB⟩ := R.exists_lift (zz ≫ b.hom) (𝟙 _) (fun T g => (αc T (zz.app T g)).symm) (by
    intro T T' w g
    let x := zz.app T g
    have hp : zz.app T' ((yoneda.obj W).map w g) = U.obj.map w x := NatTrans.naturality_apply zz w g
    have hD : a.hom.app T' (zz.app T' ((yoneda.obj W).map w g)) = a.hom.app T' (U.obj.map w x) := by
      rw [hp]
    have hE : b.hom.app T' (zz.app T' ((yoneda.obj W).map w g)) = b.hom.app T' (U.obj.map w x) := by
      rw [hp]
    have hmb : b.hom.app T' (U.obj.map w x) = V.V.obj.map w (b.hom.app T x) :=
      NatTrans.naturality_apply b.hom w x
    let D := (V.v.app ⟨T'⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk (P := V.V.obj)
      (X := T') (M := ULift.up (Discrete.mk (a.hom.app T' (zz.app T' ((yoneda.obj W).map w g)))))
      (N := ULift.up (Discrete.mk (a.hom.app T' (U.obj.map w x)))) hD)
    let E := (V.v.app ⟨T'⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk (P := V.V.obj)
      (X := T') (M := ULift.up (Discrete.mk (b.hom.app T' (zz.app T' ((yoneda.obj W).map w g)))))
      (N := ULift.up (Discrete.mk (b.hom.app T' (U.obj.map w x)))) hE)
    let mb := (V.v.app ⟨T'⟩).toFunctor.mapIso (Pseudofunctor.ofPresheaf.isoMk (P := V.V.obj)
      (X := T') (M := ULift.up (Discrete.mk (b.hom.app T' (U.obj.map w x))))
      (N := ULift.up (Discrete.mk (V.V.obj.map w (b.hom.app T x)))) hmb)
    let ηa : (ofAlgSpace U).toSchPseudofunctor ⟶ X := ofPresheafHom a.hom ≫ V.v
    let ηb : (ofAlgSpace U).toSchPseudofunctor ⟶ X := ofPresheafHom b.hom ≫ V.v
    let δ := Pseudofunctor.ofPresheaf.homMk (P := U.obj) (X := T')
      (M := ULift.up (Discrete.mk (zz.app T' ((yoneda.obj W).map w g))))
      (N := ULift.up (Discrete.mk (U.obj.map w x))) hp
    have hnat0 := (α.hom.as.app ⟨T'⟩).toNatTrans.naturality δ
    refine compat_aux_alpha _ ((X.map w.toLoc).toFunctor.mapIso (αc T x))
      ((Cat.Hom.toNatIso (t.naturality w.toLoc)).app (ULift.up (Discrete.mk g)))
      ((Cat.Hom.toNatIso (ηa.naturality w.toLoc)).app (ULift.up (Discrete.mk x)))
      ((Cat.Hom.toNatIso (ηb.naturality w.toLoc)).app (ULift.up (Discrete.mk x)))
      (αc T' (U.obj.map w x)) (αc T' (zz.app T' ((yoneda.obj W).map w g))) D E mb _ _
      ?_ (alpha_naturality_app V a b α w x) ?_ ?_ ?_ ?_
    · change ((ofPresheafHom (zz ≫ a.hom) ≫ V.v).naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk g)) =
        D.hom ≫ ((ofPresheafHom a.hom ≫ V.v).naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk x))
      erw [CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app, CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      congr 1
      exact (congrArg _ (subV _ _ _ _ _)).trans ((V.v.app ⟨T'⟩).toFunctor.map_comp _ _)
    · exact (congrArg (· ≫ _) (congrArg (V.v.app ⟨T'⟩).toFunctor.map (subV _ _ _ _ _))).trans
        (hnat0.trans (congrArg (_ ≫ ·) (congrArg (V.v.app ⟨T'⟩).toFunctor.map (subV _ _ _ _ _))))
    · change ((ofPresheafHom b.hom ≫ V.v).naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk x)) = _
      erw [CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      congr 1
    · exact (congrArg (t.app ⟨T'⟩).toFunctor.map (subW _ _ _ _ (𝟙 _))).trans
        ((t.app ⟨T'⟩).toFunctor.map_id _)
    · exact (congrArg (mb.hom ≫ ·) ((V.v.app ⟨T'⟩).toFunctor.map_comp _ _).symm).trans
        (((V.v.app ⟨T'⟩).toFunctor.map_comp _ _).symm.trans
          ((congrArg (V.v.app ⟨T'⟩).toFunctor.map (subV _ _ _ _ (𝟙 _))).trans
            ((V.v.app ⟨T'⟩).toFunctor.map_id _))))
  have hsA : lA ≫ R.toBase = 𝟙 (yoneda.obj W) := by
    ext T g
    change R.toBase.app T (lA.app T g) = g
    rw [R.toBase_app]
    obtain ⟨e⟩ := hlA T g
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) e.hom.snd
  have hsB : lB ≫ R.toBase = 𝟙 (yoneda.obj W) := by
    ext T g
    change R.toBase.app T (lB.app T g) = g
    rw [R.toBase_app]
    obtain ⟨e⟩ := hlB T g
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) e.hom.snd
  have key : ∀ (T : Scheme.{u}ᵒᵖ) (g : (yoneda.obj W).obj T),
      lB.app T g = lA.app T g ↔ LocusCond V a b α T (zz.app T g) := by
    intro T g
    let x := zz.app T g
    constructor
    · intro hg
      have hlB' := hlB T g
      rw [hg] at hlB'
      obtain ⟨eB⟩ := hlB'
      obtain ⟨eA⟩ := hlA T g
      let e := eB.symm ≪≫ eA
      have hba : b.hom.app T x = a.hom.app T x := Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst
      refine ⟨hba.symm, ?_⟩
      exact point_aux_of_iso (αc T x) _ _
        ((congrArg (t.app ⟨T⟩).toFunctor.map (subW _ _ _ _ (𝟙 _))).trans
          ((t.app ⟨T⟩).toFunctor.map_id _)) e.hom.w _
        (((V.v.app ⟨T⟩).toFunctor.map_comp _ _).symm.trans
          ((congrArg (V.v.app ⟨T⟩).toFunctor.map (subV _ _ _ _ (𝟙 _))).trans
            ((V.v.app ⟨T⟩).toFunctor.map_id _)))
    · rintro ⟨h, hα⟩
      obtain ⟨eB⟩ := hlB T g
      obtain ⟨eA⟩ := hlA T g
      have hfst := iso_aux_of_point (αc T x) _
        ((V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.isoMk (P := V.V.obj) (X := T)
          (M := ULift.up (Discrete.mk ((zz ≫ b.hom).app T g)))
          (N := ULift.up (Discrete.mk ((zz ≫ a.hom).app T g))) h.symm).hom)
        ((t.app ⟨T⟩).toFunctor.map (𝟙 (show (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj ⟨T⟩
          from ULift.up (Discrete.mk g)))) hα
        (((V.v.app ⟨T⟩).toFunctor.map_comp _ _).symm.trans
          ((congrArg (V.v.app ⟨T⟩).toFunctor.map (subV _ _ _ _ (𝟙 _))).trans
            ((V.v.app ⟨T⟩).toFunctor.map_id _)))
        ((t.app ⟨T⟩).toFunctor.map_id _)
      have hpt : R.pointOf (R.objOf (lB.app T g)) = R.pointOf (R.objOf (lA.app T g)) := by
        refine R.pointOf_eq_iff.mpr ⟨eB ≪≫ ?_ ≪≫ eA.symm⟩
        exact CategoricalPullback.mkIso
          (Pseudofunctor.ofPresheaf.isoMk (P := V.V.obj) (X := T)
            (M := ULift.up (Discrete.mk ((zz ≫ b.hom).app T g)))
            (N := ULift.up (Discrete.mk ((zz ≫ a.hom).app T g))) h.symm) (Iso.refl _) hfst
      rwa [R.pointOf_objOf, R.pointOf_objOf] at hpt
  have hpbS : IsPullback (sliceIncl V a b α W zz) (sliceIncl V a b α W zz) lB lA := by
    refine IsPullback.of_forall_isPullback_app (fun T => ?_)
    rw [Types.isPullback_iff]
    refine ⟨?_, fun x y hxy => Subtype.ext hxy.1, fun g g' hgg' => ?_⟩
    · ext g
      exact (key T g.1).mpr g.2
    · have hgg : g = g' := by
        have h1 := congrArg (R.toBase.app T) hgg'
        have h2 : (lB ≫ R.toBase).app T g = (lA ≫ R.toBase).app T g' := h1
        rw [hsB, hsA] at h2
        exact h2
      subst hgg
      exact ⟨⟨g, (key T g).mp hgg'⟩, rfl, rfl⟩
  let eP := hpbS.isoPullback
  have hY : IsAlgebraicSpace (slicePresheaf V a b α W zz) :=
    IsAlgebraicSpace.of_iso eP.symm (isAlgebraicSpace_pullback lB lA
      (IsAlgebraicSpace.yoneda_obj W) (IsAlgebraicSpace.yoneda_obj W) R.isAlgebraicSpace)
  have hid : HoldsViaSome @Etale (𝟙 (yoneda.obj W)) :=
    ⟨⟨W, 𝟙 (yoneda.obj W), EtaleAtlas.of_isIso _⟩, by simp; infer_instance⟩
  have hq : HoldsViaSome @Etale (sliceIncl V a b α W zz) :=
    holdsViaSome_etale_of_section_pullback R.isAlgebraicSpace (𝟙 (yoneda.obj W)) R.toBase lB lA
      (sliceIncl V a b α W zz) eP hsB hsA hpbS.isoPullback_hom_snd hid hR
  exact ⟨slicePresheaf V a b α W zz, hY, sliceToLocus V a b α W zz, sliceIncl V a b α W zz,
    slice_isPullback V a b α W zz, hq⟩

/-- The equalizer locus of two maps `a, b : U ⟶ V` to an étale chart `(V, v)` of `X` together with
a 2-isomorphism `α : v ∘ a ≅ v ∘ b`: an étale map `i : Z ⟶ U` from an algebraic space on which
`a = b` and `α` is the tautological comparison (pointwise, `α` at `x` is `v` applied to the
equality `a x = b x`), through which every map with that property factors uniquely. -/
@[blueprint "chart_equalizer_locus"]
theorem chartEqualizerLocus :
    ∃ (Z : AlgSpace.{u}) (i : Z ⟶ U), IsEtaleSpaceHom i ∧
      (∀ (T : Scheme.{u}ᵒᵖ) (z : Z.obj.obj T),
        ∃ h : a.hom.app T (i.hom.app T z) = b.hom.app T (i.hom.app T z),
          (α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (i.hom.app T z))) =
            (V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (X := T) h)) ∧
      ∀ {Y : AlgSpace.{u}} (g : Y ⟶ U),
        (∀ (T : Scheme.{u}ᵒᵖ) (y : Y.obj.obj T),
          ∃ h : a.hom.app T (g.hom.app T y) = b.hom.app T (g.hom.app T y),
            (α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk (g.hom.app T y))) =
              (V.v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (X := T) h)) →
        ∃! l : Y ⟶ Z, l ≫ i = g := by
  have hZ : IsAlgebraicSpace (locusPresheaf V a b α) :=
    isAlgebraicSpace_of_relative (locusIncl V a b α) U.property (fun W zz => by
      obtain ⟨Y, hY, k, q, hpb, -⟩ := locus_slice V a b α W zz
      exact ⟨Y, k, q, hpb, hY⟩)
  let Z : AlgSpace.{u} := ⟨locusPresheaf V a b α, hZ⟩
  let i : Z ⟶ U := ObjectProperty.homMk (locusIncl V a b α)
  refine ⟨Z, i, ?_, fun T z => z.2, ?_⟩
  · refine isEtaleSpaceHom_of_isPullback i (fun W zz => ?_)
    obtain ⟨Y, hY, k, q, hpb, hq⟩ := locus_slice V a b α W zz
    exact ⟨Y, hY, k, q, hpb, hq⟩
  · intro Y g hg
    let l : Y ⟶ Z := ObjectProperty.homMk
      { app := fun T => TypeCat.ofHom fun y => ⟨g.hom.app T y, hg T y⟩
        naturality := fun T T' w => by
          ext y
          refine Subtype.ext ?_
          exact NatTrans.naturality_apply g.hom w y }
    refine ⟨l, rfl, fun l' hl' => ?_⟩
    ext T y
    exact Subtype.ext (congrArg (fun m : Y ⟶ U => m.hom.app T y) hl')

end HodgeAtoms.Stack

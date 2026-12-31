module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

/-!
# Existence half of étale descent for the section-pair presheaf

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairPresheaf_coverAmalgamation` (stated there over `Spec ℂ` at universe 0; nothing in it
uses the complex numbers): a compatible family on the base change of an étale covering sieve comes
from a global section-pair.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

/-- A functional relation between a presheaf `P` and a sheaf `Q`, stable under restriction and
locally defined on every section of `P`, is the graph of a morphism of presheaves `P ⟶ Q`. -/
theorem exists_hom_of_localRelation {C : Type*} [Category C] (J : GrothendieckTopology C)
    {P Q : Cᵒᵖ ⥤ Type w} (hQ : Presieve.IsSheaf J Q)
    (L : ∀ ⦃T : C⦄, P.obj (op T) → Q.obj (op T) → Prop)
    (functional : ∀ ⦃T : C⦄ (p : P.obj (op T)) (q q' : Q.obj (op T)), L p q → L p q' → q = q')
    (stable : ∀ ⦃T T' : C⦄ (a : T' ⟶ T) (p : P.obj (op T)) (q : Q.obj (op T)), L p q →
      L (P.map a.op p) (Q.map a.op q))
    (loc : ∀ ⦃T : C⦄ (p : P.obj (op T)), ∃ S ∈ J T, ∀ ⦃T' : C⦄ (a : T' ⟶ T), S a →
      ∃ q, L (P.map a.op p) q) :
    ∃ φ : P ⟶ Q, ∀ ⦃T : C⦄ (p : P.obj (op T)) (q : Q.obj (op T)), L p q → φ.app (op T) p = q := by
  have key : ∀ ⦃T : C⦄ (p : P.obj (op T)), ∃ q : Q.obj (op T), ∀ ⦃T' : C⦄ (a : T' ⟶ T)
      (q' : Q.obj (op T')), L (P.map a.op p) q' → Q.map a.op q = q' := by
    intro T p
    obtain ⟨S, hS, hloc⟩ := loc p
    choose y hy using hloc
    let fam : Presieve.FamilyOfElements Q S.arrows := fun _ a ha => y a ha
    have hfam : fam.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ comm
      refine functional (P.map g₁.op (P.map f₁.op p)) _ _ (stable g₁ _ _ (hy f₁ h₁)) ?_
      have e : P.map g₁.op (P.map f₁.op p) = P.map g₂.op (P.map f₂.op p) := by
        have h₁' : P.map (g₁ ≫ f₁).op p = P.map g₁.op (P.map f₁.op p) := by simp
        have h₂' : P.map (g₂ ≫ f₂).op p = P.map g₂.op (P.map f₂.op p) := by simp
        rw [← h₁', ← h₂', comm]
      rw [e]
      exact stable g₂ _ _ (hy f₂ h₂)
    obtain ⟨q, hq, -⟩ := (hQ S hS) fam hfam
    refine ⟨q, fun T' a q' hq' => ?_⟩
    refine (hQ _ (J.pullback_stable a hS)).isSeparatedFor.ext fun Y b hb => ?_
    have hb' : S (b ≫ a) := hb
    have e₁ : Q.map b.op (Q.map a.op q) = fam (b ≫ a) hb' := by
      rw [← hq (b ≫ a) hb']
      simp
    rw [e₁]
    refine functional (P.map (b ≫ a).op p) _ _ (hy (b ≫ a) hb') ?_
    have e₂ : P.map (b ≫ a).op p = P.map b.op (P.map a.op p) := by simp
    rw [e₂]
    exact stable b _ _ hq'
  choose φ₀ hφ₀ using key
  have hnat : ∀ ⦃T T' : C⦄ (c : T' ⟶ T) (p : P.obj (op T)),
      φ₀ (P.map c.op p) = Q.map c.op (φ₀ p) := by
    intro T T' c p
    obtain ⟨S, hS, hloc⟩ := loc (P.map c.op p)
    refine (hQ S hS).isSeparatedFor.ext fun Y b hb => ?_
    obtain ⟨q, hq⟩ := hloc b hb
    rw [hφ₀ (P.map c.op p) b q hq]
    have e : P.map (b ≫ c).op p = P.map b.op (P.map c.op p) := by simp
    have := hφ₀ p (b ≫ c) q (e ▸ hq)
    simpa using this.symm
  refine ⟨{ app := fun T => TypeCat.ofHom (fun p => φ₀ (T := T.unop) p)
            naturality := ?_ }, ?_⟩
  · intro T T' c
    ext p
    exact hnat c.unop p
  · intro T p q hq
    have h := hφ₀ p (𝟙 T) q (by simpa using hq)
    simpa using h

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the element of the hom presheaf attached to `m : M ⟶ N` along `a` is `a^* m`. -/
theorem pullHom_presheafHomObjHomEquiv {C : Type*} [Category C]
    (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, w}) {T T' : C} {M N : G.obj (.mk (op T))} (m : M ⟶ N)
    (a : T' ⟶ T) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := G) (f₁ := 𝟙 T) (f₂ := 𝟙 T)
        (G.presheafHomObjHomEquiv m) a a a (by simp) (by simp) =
      (G.map a.op.toLoc).toFunctor.map m := by
  simp [Pseudofunctor.presheafHomObjHomEquiv, Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
    ← Functor.map_comp, Pseudofunctor.mapComp'_id_comp_hom_app_assoc,
    Pseudofunctor.mapComp'_id_comp_inv_app]

/-- Morphisms of a prestack that agree after pullback to a covering sieve are equal. -/
theorem hom_ext_of_prestack {C : Type*} [Category C] (J : GrothendieckTopology C)
    (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, w}) [G.IsPrestack J] {T : C}
    {M N : G.obj (.mk (op T))} (S : Sieve T) (hS : S ∈ J T) {m m' : M ⟶ N}
    (h : ∀ ⦃T' : C⦄ (a : T' ⟶ T), S a →
      (G.map a.op.toLoc).toFunctor.map m = (G.map a.op.toLoc).toFunctor.map m') : m = m' := by
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 (Pseudofunctor.IsPrestack.isSheaf J (F := G) M N)
  have hS' := J.overEquiv_symm_mem_over (Over.mk (𝟙 T)) S hS
  apply G.presheafHomObjHomEquiv.injective
  refine (hsh _ hS').isSeparatedFor.ext fun Y g hg => ?_
  obtain ⟨Y, c, rfl⟩ := Over.mk_surjective Y
  obtain rfl : g = Over.homMk c := by ext; simpa using Over.w g
  have hc : S c := (Sieve.overEquiv_symm_iff (Y := Over.mk (𝟙 T)) S
    (Over.homMk c : Over.mk c ⟶ Over.mk (𝟙 T))).1 hg
  have e := fun n : M ⟶ N => pullHom_presheafHomObjHomEquiv G n c
  exact (e m).trans ((h c hc).trans (e m').symm)

/-- Compatible morphisms over a covering sieve of a prestack glue. -/
theorem exists_hom_of_prestack {C : Type*} [Category C] (J : GrothendieckTopology C)
    (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, w}) [G.IsPrestack J] {T : C}
    (M N : G.obj (.mk (op T))) (S : Sieve T) (hS : S ∈ J T)
    (ψ : ∀ ⦃T' : C⦄ (a : T' ⟶ T), S a →
      ((G.map a.op.toLoc).toFunctor.obj M ⟶ (G.map a.op.toLoc).toFunctor.obj N))
    (hψ : ∀ ⦃T' T'' : C⦄ (a : T' ⟶ T) (b : T'' ⟶ T') (ha : S a),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := G) (ψ a ha) b (b ≫ a) (b ≫ a) rfl rfl =
        ψ (b ≫ a) (S.downward_closed ha b)) :
    ∃ m : M ⟶ N, ∀ ⦃T' : C⦄ (a : T' ⟶ T) (ha : S a),
      (G.map a.op.toLoc).toFunctor.map m = ψ a ha := by
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 (Pseudofunctor.IsPrestack.isSheaf J (F := G) M N)
  have hS' := J.overEquiv_symm_mem_over (Over.mk (𝟙 T)) S hS
  have hmem : ∀ ⦃Y : Over T⦄ (g : Y ⟶ Over.mk (𝟙 T)),
      ((Sieve.overEquiv (Over.mk (𝟙 T))).symm S).arrows g → S Y.hom := by
    intro Y g hg
    have h₁ : S g.left := (Sieve.overEquiv_symm_iff (Y := Over.mk (𝟙 T)) S g).1 hg
    have h₂ : g.left = Y.hom := (Category.comp_id g.left).symm.trans (Over.w g)
    exact h₂ ▸ h₁
  let y : Presieve.FamilyOfElements (G.presheafHom M N)
      ((Sieve.overEquiv (Over.mk (𝟙 T))).symm S).arrows := fun Y g hg => ψ Y.hom (hmem g hg)
  have hy : y.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Y Z g k hg
    have hψ' : ∀ ⦃T' T'' : C⦄ (a : T' ⟶ T) (b : T'' ⟶ T') (c : T'' ⟶ T) (hc : b ≫ a = c)
        (ha : S a) (hc' : S c),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := G) (ψ a ha) b c c hc hc = ψ c hc' := by
      rintro T' T'' a b c rfl ha hc'
      exact hψ a b ha
    exact (hψ' Y.hom k.left Z.hom (Over.w k) (hmem g hg) _).symm
  obtain ⟨t, ht, -⟩ := hsh _ hS' y hy
  refine ⟨G.presheafHomObjHomEquiv.symm t, fun T' a ha => ?_⟩
  have hg : ((Sieve.overEquiv (Over.mk (𝟙 T))).symm S).arrows
      (Over.homMk a : Over.mk a ⟶ Over.mk (𝟙 T)) :=
    (Sieve.overEquiv_symm_iff (Y := Over.mk (𝟙 T)) S _).2 ha
  have h₁ := ht _ hg
  have h₂ := pullHom_presheafHomObjHomEquiv G (G.presheafHomObjHomEquiv.symm t) a
  rw [Equiv.apply_symm_apply] at h₂
  exact h₂.symm.trans h₁

/-- Category algebra behind the compatibility of conjugated local morphisms. -/
theorem conj_comp_aux {D : Type*} [Category D] {Ac Ab bA cA bbA Bc Bb bB cB bbB : D}
    (eA : Ac ⟶ Ab) (eB : Bc ⟶ Bb) (nAb : Ab ⟶ bA) (nBb : Bb ⟶ bB)
    (bnA : bA ≅ bbA) (bnB : bB ≅ bbB) (nAc : Ac ≅ cA) (nBc : Bc ≅ cB)
    (mA : cA ≅ bbA) (mB : cB ≅ bbB) (y : bA ⟶ bB) (z : Ac ⟶ Bc)
    (hA' : nAc.hom = eA ≫ nAb ≫ bnA.hom ≫ mA.inv)
    (hB' : nBc.hom = eB ≫ nBb ≫ bnB.hom ≫ mB.inv)
    (R : eA ≫ nAb ≫ y = z ≫ eB ≫ nBb) :
    mA.hom ≫ bnA.inv ≫ y ≫ bnB.hom ≫ mB.inv = nAc.inv ≫ z ≫ nBc.hom := by
  have hA : nAc.hom ≫ mA.hom = eA ≫ nAb ≫ bnA.hom := by simp [hA']
  have hB : nBc.hom ≫ mB.hom = eB ≫ nBb ≫ bnB.hom := by simp [hB']
  rw [← cancel_epi nAc.hom, Iso.hom_inv_id_assoc, ← Category.assoc nAc.hom, hA]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc eA, ← Category.assoc (eA ≫ nAb)]
  simp only [Category.assoc]
  rw [reassoc_of% R, ← Category.assoc eB, ← Category.assoc (eB ≫ nBb)]
  simp only [Category.assoc]
  rw [← reassoc_of% hB, Iso.hom_inv_id, Category.comp_id]

/-- Pulling back a morphism conjugated by the naturality isomorphisms of two strong
transformations gives the conjugate along the composite. -/
theorem pullHom_conj {C : Type*} [Category C]
    {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, w}} (A B : F.StrongTrans G)
    {T T' T'' : C} (a : T' ⟶ T) (b : T'' ⟶ T') (x : F.obj (.mk (op T)))
    (y : (A.app (.mk (op T'))).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj x) ⟶
      (B.app (.mk (op T'))).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj x))
    (z : (A.app (.mk (op T''))).toFunctor.obj ((F.map (a.op.toLoc ≫ b.op.toLoc)).toFunctor.obj x) ⟶
      (B.app (.mk (op T''))).toFunctor.obj ((F.map (a.op.toLoc ≫ b.op.toLoc)).toFunctor.obj x))
    (R : (A.app (.mk (op T''))).toFunctor.map ((F.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
        (A.naturality b.op.toLoc).hom.toNatTrans.app ((F.map a.op.toLoc).toFunctor.obj x) ≫
          (G.map b.op.toLoc).toFunctor.map y =
      z ≫ (B.app (.mk (op T''))).toFunctor.map ((F.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x) ≫
        (B.naturality b.op.toLoc).hom.toNatTrans.app ((F.map a.op.toLoc).toFunctor.obj x)) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := G)
        (M₁ := (A.app (.mk (op T))).toFunctor.obj x) (M₂ := (B.app (.mk (op T))).toFunctor.obj x)
        (((Cat.Hom.toNatIso (A.naturality a.op.toLoc)).app x).inv ≫ y ≫
          (B.naturality a.op.toLoc).hom.toNatTrans.app x) b (b ≫ a) (b ≫ a) rfl rfl =
      ((Cat.Hom.toNatIso (A.naturality (a.op.toLoc ≫ b.op.toLoc))).app x).inv ≫ z ≫
        (B.naturality (a.op.toLoc ≫ b.op.toLoc)).hom.toNatTrans.app x := by
  have hmc : G.mapComp' a.op.toLoc b.op.toLoc (b ≫ a).op.toLoc rfl =
      G.mapComp a.op.toLoc b.op.toLoc := G.mapComp'_eq_mapComp _ _
  have h := conj_comp_aux
    ((A.app (.mk (op T''))).toFunctor.map ((F.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x))
    ((B.app (.mk (op T''))).toFunctor.map ((F.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x))
    ((A.naturality b.op.toLoc).hom.toNatTrans.app ((F.map a.op.toLoc).toFunctor.obj x))
    ((B.naturality b.op.toLoc).hom.toNatTrans.app ((F.map a.op.toLoc).toFunctor.obj x))
    ((G.map b.op.toLoc).toFunctor.mapIso ((Cat.Hom.toNatIso (A.naturality a.op.toLoc)).app x))
    ((G.map b.op.toLoc).toFunctor.mapIso ((Cat.Hom.toNatIso (B.naturality a.op.toLoc)).app x))
    ((Cat.Hom.toNatIso (A.naturality (a.op.toLoc ≫ b.op.toLoc))).app x)
    ((Cat.Hom.toNatIso (B.naturality (a.op.toLoc ≫ b.op.toLoc))).app x)
    ((Cat.Hom.toNatIso (G.mapComp a.op.toLoc b.op.toLoc)).app ((A.app _).toFunctor.obj x))
    ((Cat.Hom.toNatIso (G.mapComp a.op.toLoc b.op.toLoc)).app ((B.app _).toFunctor.obj x))
    ((G.map b.op.toLoc).toFunctor.map y) z
    (Pseudofunctor.StrongTrans.naturality_comp_hom_app A a.op.toLoc b.op.toLoc x)
    (Pseudofunctor.StrongTrans.naturality_comp_hom_app B a.op.toLoc b.op.toLoc x) R
  unfold Pseudofunctor.LocallyDiscreteOpToCat.pullHom
  rw [hmc, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  exact h

/-- Inserting an inverse pair under a functor. -/
theorem map_inv_hom_comp_aux {D E : Type*} [Category D] [Category E] (G : D ⥤ E) {a b c : D}
    {e : E} (i : a ≅ b) (j : b ⟶ c) (t : e ⟶ G.obj b) :
    t ≫ G.map j = (t ≫ G.map i.inv) ≫ G.map (i.hom ≫ j) := by
  simp [← Functor.map_comp]

/-- Category algebra for the restriction law of a local value. -/
theorem value_naturality_aux {E : Type*} [Category E]
    {A' uA uGZ uGW GZ' GW' GW'' GuW GuZ : E}
    (c' : A' ⟶ GZ') (gα' : GZ' ⟶ GW') (gh : GW' ⟶ GW'') (gWn : GW'' ⟶ GuW) (gnW : GuW ⟶ uGW)
    (gZn : GZ' ⟶ GuZ) (gnZ : GuZ ⟶ uGZ) (gu : GuZ ⟶ GuW) (uα : uGZ ⟶ uGW)
    (nAk : A' ⟶ uA) (uc : uA ⟶ uGZ)
    (hy : c' ≫ gZn ≫ gnZ = nAk ≫ uc) (hg : gu ≫ gnW = gnZ ≫ uα)
    (hαg : gZn ≫ gu = gα' ≫ gh ≫ gWn) :
    (c' ≫ gα') ≫ gh ≫ gWn ≫ gnW = nAk ≫ uc ≫ uα := by
  calc (c' ≫ gα') ≫ gh ≫ gWn ≫ gnW = c' ≫ (gα' ≫ gh ≫ gWn) ≫ gnW := by
        simp only [Category.assoc]
    _ = c' ≫ (gZn ≫ gu) ≫ gnW := by rw [hαg]
    _ = (c' ≫ gZn ≫ gnZ) ≫ uα := by
        simp only [Category.assoc, hg]
    _ = nAk ≫ uc ≫ uα := by rw [hy, Category.assoc]

/-- Cancelling `G.map i.hom` against `G.map i.inv`. -/
theorem map_hom_inv_aux {D E : Type*} [Category D] [Category E] (G : D ⥤ E) {a b : D} {e : E}
    (i : a ≅ b) (t : e ⟶ G.obj a) : (t ≫ G.map i.hom) ≫ G.map i.inv = t := by
  simp [← Functor.map_comp]

open scoped Pseudofunctor.StrongTrans in
/-- A family of morphisms between two strong transformations out of a pseudofunctor with discrete
fibres into a prestack in groupoids, defined on a restriction-stable and locally total class of
points and natural along restrictions, extends to an invertible modification. -/
theorem exists_iso_of_local {C : Type*} [Category C] (J : GrothendieckTopology C)
    {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, w}} [G.IsPrestack J]
    [∀ T, IsDiscrete (F.obj T)] [∀ T, IsGroupoid (G.obj T)] (A B : F ⟶ G)
    (Q : ∀ ⦃T : C⦄, F.obj (.mk (op T)) → Prop)
    (hQmap : ∀ ⦃T T' : C⦄ (a : T' ⟶ T) (x : F.obj (.mk (op T))), Q x →
      Q ((F.map a.op.toLoc).toFunctor.obj x))
    (hQloc : ∀ ⦃T : C⦄ (x : F.obj (.mk (op T))), ∃ S ∈ J T, ∀ ⦃T' : C⦄ (a : T' ⟶ T), S a →
      Q ((F.map a.op.toLoc).toFunctor.obj x))
    (θ : ∀ ⦃T : C⦄ (x : F.obj (.mk (op T))), Q x →
      ((A.app (.mk (op T))).toFunctor.obj x ⟶ (B.app (.mk (op T))).toFunctor.obj x))
    (hθ : ∀ ⦃T T' : C⦄ (a : T' ⟶ T) (x : F.obj (.mk (op T))) (hx : Q x),
      (A.naturality a.op.toLoc).hom.toNatTrans.app x ≫
          (G.map a.op.toLoc).toFunctor.map (θ x hx) =
        θ _ (hQmap a x hx) ≫ (B.naturality a.op.toLoc).hom.toNatTrans.app x) :
    ∃ η : @Iso (F ⟶ G) (Pseudofunctor.StrongTrans.homCategory (F := F) (G := G)) A B,
      ∀ ⦃T : C⦄ (x : F.obj (.mk (op T))) (hx : Q x),
        (η.hom.as.app (.mk (op T))).toNatTrans.app x = θ x hx := by
  have hfib : ∀ ⦃T : C⦄ {x y : F.obj (.mk (op T))} (h : x ⟶ y) (hx : Q x) (hy : Q y),
      (A.app (.mk (op T))).toFunctor.map h ≫ θ y hy =
        θ x hx ≫ (B.app (.mk (op T))).toFunctor.map h := by
    intro T x y h hx hy
    obtain rfl := IsDiscrete.eq_of_hom h
    obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
    simp
  have hcomp : ∀ ⦃T T' T'' : C⦄ (a : T' ⟶ T) (b : T'' ⟶ T') (x : F.obj (.mk (op T))),
      Q ((F.map a.op.toLoc).toFunctor.obj x) →
        Q ((F.map (a.op.toLoc ≫ b.op.toLoc)).toFunctor.obj x) := by
    intro T T' T'' a b x hx
    rw [IsDiscrete.eq_of_hom ((F.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x)]
    exact hQmap b _ hx
  let Sx : ∀ ⦃T : C⦄ (_ : F.obj (.mk (op T))), Sieve T := fun T x =>
    { arrows := fun _ a => Q ((F.map a.op.toLoc).toFunctor.obj x)
      downward_closed := fun {_ _} a ha b => hcomp a b x ha }
  have hSx : ∀ ⦃T : C⦄ (x : F.obj (.mk (op T))), Sx x ∈ J T := by
    intro T x
    obtain ⟨S, hS, hle⟩ := hQloc x
    exact J.superset_covering (fun _ a ha => hle a ha) hS
  have key : ∀ ⦃T : C⦄ (x : F.obj (.mk (op T))),
      ∃ m : (A.app (.mk (op T))).toFunctor.obj x ⟶ (B.app (.mk (op T))).toFunctor.obj x,
        ∀ ⦃T' : C⦄ (a : T' ⟶ T) (ha : Sx x a), (G.map a.op.toLoc).toFunctor.map m =
          ((Cat.Hom.toNatIso (A.naturality a.op.toLoc)).app x).inv ≫ θ _ ha ≫
            (B.naturality a.op.toLoc).hom.toNatTrans.app x := by
    intro T x
    refine exists_hom_of_prestack J G _ _ (Sx x) (hSx x) _ ?_
    intro T' T'' a b ha
    refine pullHom_conj A B a b x _ (θ _ (hcomp a b x ha)) ?_
    rw [hθ b _ ha, ← Category.assoc, hfib _ (hcomp a b x ha) (hQmap b _ ha), Category.assoc]
  choose m hm using key
  have hmQ : ∀ ⦃T : C⦄ (x : F.obj (.mk (op T))) (hx : Q x), m x = θ x hx := by
    intro T x hx
    refine hom_ext_of_prestack J G (Sx x) (hSx x) fun T' a ha => (hm x a ha).trans ?_
    rw [Iso.inv_comp_eq]
    exact (hθ a x hx).symm
  have hmnat : ∀ ⦃T T' : C⦄ (a : T' ⟶ T) (x : F.obj (.mk (op T))),
      (A.naturality a.op.toLoc).hom.toNatTrans.app x ≫ (G.map a.op.toLoc).toFunctor.map (m x) =
        m ((F.map a.op.toLoc).toFunctor.obj x) ≫ (B.naturality a.op.toLoc).hom.toNatTrans.app x := by
    intro T T' a x
    have hmain : (G.map a.op.toLoc).toFunctor.map (m x) =
        ((Cat.Hom.toNatIso (A.naturality a.op.toLoc)).app x).inv ≫
          m ((F.map a.op.toLoc).toFunctor.obj x) ≫
            (B.naturality a.op.toLoc).hom.toNatTrans.app x := by
      refine hom_ext_of_prestack J G (Sx ((F.map a.op.toLoc).toFunctor.obj x)) (hSx _) ?_
      intro T'' b hb
      have hc : Q ((F.map (a.op.toLoc ≫ b.op.toLoc)).toFunctor.obj x) := by
        rw [IsDiscrete.eq_of_hom ((F.mapComp a.op.toLoc b.op.toLoc).hom.toNatTrans.app x)]
        exact hb
      have hL := pullHom_map_eq (P := G) (m x) a b (b ≫ a) rfl
      have hc' : Sx x (b ≫ a) := hc
      have hmc := hm x (b ≫ a) hc'
      have hR := pullHom_conj A B a b x (m ((F.map a.op.toLoc).toFunctor.obj x)) (θ _ hc) (by
        have hb' : (A.naturality b.op.toLoc).hom.toNatTrans.app ((F.map a.op.toLoc).toFunctor.obj x) ≫
            (G.map b.op.toLoc).toFunctor.map (m ((F.map a.op.toLoc).toFunctor.obj x)) =
              θ _ hb ≫ (B.naturality b.op.toLoc).hom.toNatTrans.app
                ((F.map a.op.toLoc).toFunctor.obj x) := by
          rw [hm _ b hb]
          exact Iso.hom_inv_id_assoc
            ((Cat.Hom.toNatIso (A.naturality b.op.toLoc)).app ((F.map a.op.toLoc).toFunctor.obj x)) _
        rw [hb', ← Category.assoc, hfib _ hc hb, Category.assoc])
      rw [Pseudofunctor.LocallyDiscreteOpToCat.map_eq_pullHom _ b (b ≫ a) (b ≫ a) rfl rfl,
        Pseudofunctor.LocallyDiscreteOpToCat.map_eq_pullHom
          (((Cat.Hom.toNatIso (A.naturality a.op.toLoc)).app x).inv ≫
            m ((F.map a.op.toLoc).toFunctor.obj x) ≫
              (B.naturality a.op.toLoc).hom.toNatTrans.app x) b (b ≫ a) (b ≫ a) rfl rfl]
      congr 2
      exact hL.trans (hmc.trans hR.symm)
    rw [hmain]
    exact Iso.hom_inv_id_assoc ((Cat.Hom.toNatIso (A.naturality a.op.toLoc)).app x) _
  have hiso : ∀ ⦃T : C⦄ (x : F.obj (.mk (op T))), IsIso (m x) := fun T x =>
    IsGroupoid.all_isIso (m x)
  have hnatm : ∀ (T : LocallyDiscrete Cᵒᵖ) {x y : F.obj T} (h : x ⟶ y),
      (A.app T).toFunctor.map h ≫ m (T := T.as.unop) y =
        m (T := T.as.unop) x ≫ (B.app T).toFunctor.map h := by
    intro T x y h
    obtain rfl := IsDiscrete.eq_of_hom h
    obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
    simp
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => @asIso _ _ _ _ (m (T := T.as.unop) x) (hiso x))
      (fun {x y} h => hnatm T h))) ?_, ?_⟩
  · intro a b f
    apply Cat.Hom₂.ext
    ext x
    exact (hmnat f.as.unop x).symm
  · intro T x hx
    exact hmQ x hx

/-- A compatible family of section-pairs on the pullback of an étale covering sieve
amalgamates. -/
@[blueprint "def.stack_layer.users.relative_duality.cover_amalgamation"]
theorem sectionPairPresheaf_coverAmalgamation {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {U W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W ⟶ U) (R : Presieve U)
    (hR : R ∈ etalePrecoverage X'.toSchPseudofunctor U)
    (x : Presieve.FamilyOfElements (sectionPairPresheaf g V hX hX')
      ((Sieve.generate R).pullback f).arrows)
    (hx : x.Compatible) :
    ∃ t, x.IsAmalgamation t := by
  have hmap : ∃ φ : W.V ⟶ V.V, ∀ ⦃Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor⦄ (k : Z ⟶ W)
      (hk : ((Sieve.generate R).pullback f).arrows k), EtaleSiteHom.φ k ≫ φ = (x k hk).1 := by
    let L : ∀ ⦃T : AlgebraicGeometry.Scheme.{u}⦄, W.V.obj.obj (op T) → V.V.obj.obj (op T) → Prop :=
      fun T w v => ∃ (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (k : Z ⟶ W)
        (hk : ((Sieve.generate R).pullback f).arrows k) (z : Z.V.obj.obj (op T)),
        (EtaleSiteHom.φ k).hom.app (op T) z = w ∧ (x k hk).1.hom.app (op T) z = v
    have hfun : ∀ ⦃T : AlgebraicGeometry.Scheme.{u}⦄ (w : W.V.obj.obj (op T))
        (v v' : V.V.obj.obj (op T)), L w v → L w v' → v = v' := by
      rintro T w v v' ⟨Z₁, k₁, h₁, z₁, hz₁, rfl⟩ ⟨Z₂, k₂, h₂, z₂, hz₂, rfl⟩
      obtain ⟨P, p₁, p₂, h, -, hpb⟩ :=
        underlyingPresheafOverlapPullback X'.toSchPseudofunctor Z₁ Z₂ W k₁ k₂
      obtain ⟨p, hp₁, hp₂⟩ := Limits.Types.exists_of_isPullback
        (hpb.map ((evaluation _ _).obj (op T))) z₁ z₂ (hz₁.trans hz₂.symm)
      have hc := hx p₁ p₂ h₁ h₂ h
      have hc₁ : EtaleSiteHom.φ p₁ ≫ (x k₁ h₁).1 = EtaleSiteHom.φ p₂ ≫ (x k₂ h₂).1 :=
        congrArg Sigma.fst hc
      have hc₂ := congrArg (fun m => m.hom.app (op T) p) hc₁
      change (x k₁ h₁).1.hom.app (op T) ((EtaleSiteHom.φ p₁).hom.app (op T) p) =
        (x k₂ h₂).1.hom.app (op T) ((EtaleSiteHom.φ p₂).hom.app (op T) p) at hc₂
      rw [show (EtaleSiteHom.φ p₁).hom.app (op T) p = z₁ from hp₁,
        show (EtaleSiteHom.φ p₂).hom.app (op T) p = z₂ from hp₂] at hc₂
      exact hc₂
    have hstable : ∀ ⦃T T' : AlgebraicGeometry.Scheme.{u}⦄ (a : T' ⟶ T) (w : W.V.obj.obj (op T))
        (v : V.V.obj.obj (op T)), L w v → L (W.V.obj.map a.op w) (V.V.obj.map a.op v) := by
      rintro T T' a w v ⟨Z, k, hk, z, rfl, rfl⟩
      exact ⟨Z, k, hk, Z.V.obj.map a.op z, NatTrans.naturality_apply (EtaleSiteHom.φ k).hom a.op z,
        NatTrans.naturality_apply (x k hk).1.hom a.op z⟩
    have hloc : ∀ ⦃T : AlgebraicGeometry.Scheme.{u}⦄ (w : W.V.obj.obj (op T)),
        ∃ S ∈ AlgebraicGeometry.Scheme.fppfTopology T, ∀ ⦃T' : AlgebraicGeometry.Scheme.{u}⦄
          (a : T' ⟶ T), S a → ∃ v, L (W.V.obj.map a.op w) v := by
      intro T w
      refine ⟨_, testSchemeCoverLocalLifting X'.toSchPseudofunctor f R hR T w, fun T' a ha => ?_⟩
      obtain ⟨_, ⟨Z, rfl⟩, _, ⟨k, rfl⟩, _, ⟨hk, rfl⟩, z, hz⟩ := ha
      exact ⟨_, Z, k, hk, z, hz, rfl⟩
    obtain ⟨φ, hφ⟩ := exists_hom_of_localRelation AlgebraicGeometry.Scheme.fppfTopology
      ((isSheaf_iff_isSheaf_of_type _ _).1 V.V.property.isSheaf) L hfun hstable hloc
    refine ⟨⟨φ⟩, fun Z k hk => ?_⟩
    ext T z
    exact hφ (T := T.unop) _ _ ⟨Z, k, hk, z, rfl, rfl⟩
  obtain ⟨φ, hφ⟩ := hmap
  have hmod : ∃ s : (sectionPairPresheaf g V hX hX').obj (op W), s.1 = φ ∧ x.IsAmalgamation s := by
    have hxy : ∀ ⦃Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor⦄ (k : Z ⟶ W)
        (hk : ((Sieve.generate R).pullback f).arrows k),
        ∃ y : @Iso ((ofAlgSpace Z.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.homCategory (F := (ofAlgSpace Z.V).toSchPseudofunctor)
              (G := X.toSchPseudofunctor))
            (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom
              (EtaleSiteHom.φ k ≫ φ).hom) V.v)
            (Pseudofunctor.StrongTrans.vcomp Z.v g),
          x k hk = ⟨EtaleSiteHom.φ k ≫ φ, y⟩ := by
      intro Z k hk
      have h := hφ k hk
      generalize x k hk = s at h
      obtain ⟨φk, ηk⟩ := s
      obtain rfl : EtaleSiteHom.φ k ≫ φ = φk := h
      exact ⟨ηk, rfl⟩
    choose y hy using hxy
    let A : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom φ.hom) V.v
    let B : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      Pseudofunctor.StrongTrans.vcomp W.v g
    let val : ∀ ⦃Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor⦄ (k : Z ⟶ W)
        (hk : ((Sieve.generate R).pullback f).arrows k) (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (z : Z.V.obj.obj T),
        (A.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app T z))) ⟶
          (B.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app T z))) :=
      fun Z k hk T z => ((y k hk).hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)) ≫
        (g.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α k T z).hom
    have hval : ∀ ⦃Z₁ Z₂ : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor⦄ (k₁ : Z₁ ⟶ W)
        (k₂ : Z₂ ⟶ W) (h₁ : ((Sieve.generate R).pullback f).arrows k₁)
        (h₂ : ((Sieve.generate R).pullback f).arrows k₂) (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (z₁ : Z₁.V.obj.obj T) (z₂ : Z₂.V.obj.obj T),
        (EtaleSiteHom.φ k₁).hom.app T z₁ = (EtaleSiteHom.φ k₂).hom.app T z₂ →
        HEq (val k₁ h₁ T z₁) (val k₂ h₂ T z₂) := by
      intro Z₁ Z₂ k₁ k₂ h₁ h₂ T z₁ z₂ e
      obtain ⟨P', p₁, p₂, h, -, hpb⟩ :=
        underlyingPresheafOverlapPullback X'.toSchPseudofunctor Z₁ Z₂ W k₁ k₂
      obtain ⟨p, hp₁, hp₂⟩ := Limits.Types.exists_of_isPullback
        (hpb.map ((evaluation _ _).obj T)) z₁ z₂ e
      obtain rfl : (EtaleSiteHom.φ p₁).hom.app T p = z₁ := hp₁
      obtain rfl : (EtaleSiteHom.φ p₂).hom.app T p = z₂ := hp₂
      have hc := hx p₁ p₂ h₁ h₂ h
      rw [hy k₁ h₁, hy k₂ h₂] at hc
      have hcomp : ∀ r r' : (sectionPairPresheaf g V hX hX').obj (op P'), r = r' →
          HEq ((r.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk p)))
            ((r'.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk p))) := by
        rintro r _ rfl
        rfl
      have h3 : HEq
          (((y k₁ h₁).hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk ((EtaleSiteHom.φ p₁).hom.app T p))) ≫
            (g.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α p₁ T p).inv)
          (((y k₂ h₂).hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk ((EtaleSiteHom.φ p₂).hom.app T p))) ≫
            (g.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α p₂ T p).inv) := hcomp _ _ hc
      have hval' : ∀ ⦃Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor⦄ (q : P' ⟶ Z)
          (k : Z ⟶ W) (hk : ((Sieve.generate R).pullback f).arrows k),
          val k hk T ((EtaleSiteHom.φ q).hom.app T p) =
            (((y k hk).hom.as.app ⟨T⟩).toNatTrans.app
                (ULift.up (Discrete.mk ((EtaleSiteHom.φ q).hom.app T p))) ≫
              (g.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α q T p).inv) ≫
              (g.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α (q ≫ k) T p).hom := by
        intro Z q k hk
        rw [show (EtaleSiteHom.α (q ≫ k) T p).hom =
            (EtaleSiteHom.α q T p).hom ≫
              (EtaleSiteHom.α k T ((EtaleSiteHom.φ q).hom.app T p)).hom from
          congrArg Iso.hom (etaleSiteHom_α_comp q k T p)]
        exact map_inv_hom_comp_aux (g.app ⟨T⟩).toFunctor (EtaleSiteHom.α q T p)
          (EtaleSiteHom.α k T ((EtaleSiteHom.φ q).hom.app T p)).hom _
      have e3 : HEq ((g.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α (p₁ ≫ k₁) T p).hom)
          ((g.app ⟨T⟩).toFunctor.map (EtaleSiteHom.α (p₂ ≫ k₂) T p).hom) := by
        rw [h]
      rw [hval' p₁ k₁ h₁, hval' p₂ k₂ h₂]
      exact heq_comp
        (congrArg (fun w => (A.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk w))) e) rfl
        (congrArg (fun w => (B.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk w))) e) h3 e3
    let Q : ∀ ⦃T : AlgebraicGeometry.Scheme.{u}⦄,
        (ofAlgSpace W.V).toSchPseudofunctor.obj (.mk (op T)) → Prop := fun T x =>
      ∃ (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (k : Z ⟶ W)
        (_ : ((Sieve.generate R).pullback f).arrows k) (z : Z.V.obj.obj (op T)),
        (EtaleSiteHom.φ k).hom.app (op T) z = x.down.as
    have hQmap : ∀ ⦃T T' : AlgebraicGeometry.Scheme.{u}⦄ (a : T' ⟶ T)
        (x : (ofAlgSpace W.V).toSchPseudofunctor.obj (.mk (op T))), Q x →
        Q (((ofAlgSpace W.V).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) := by
      rintro T T' a x ⟨Z, k, hk, z, e⟩
      refine ⟨Z, k, hk, Z.V.obj.map a.op z, ?_⟩
      exact (NatTrans.naturality_apply (EtaleSiteHom.φ k).hom a.op z).trans
        (congrArg (W.V.obj.map a.op) e)
    have hQloc : ∀ ⦃T : AlgebraicGeometry.Scheme.{u}⦄
        (x : (ofAlgSpace W.V).toSchPseudofunctor.obj (.mk (op T))),
        ∃ S ∈ AlgebraicGeometry.Scheme.fppfTopology T, ∀ ⦃T' : AlgebraicGeometry.Scheme.{u}⦄
          (a : T' ⟶ T), S a →
            Q (((ofAlgSpace W.V).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x) := by
      intro T x
      refine ⟨_, testSchemeCoverLocalLifting X'.toSchPseudofunctor f R hR T x.down.as,
        fun T' a ha => ?_⟩
      obtain ⟨_, ⟨Z, rfl⟩, _, ⟨k, rfl⟩, _, ⟨hk, rfl⟩, z, hz⟩ := ha
      exact ⟨Z, k, hk, z, hz⟩
    have hθex : ∀ ⦃T : AlgebraicGeometry.Scheme.{u}⦄
        (x : (ofAlgSpace W.V).toSchPseudofunctor.obj (.mk (op T))), Q x →
        ∃ t : (A.app (.mk (op T))).toFunctor.obj x ⟶ (B.app (.mk (op T))).toFunctor.obj x,
          ∀ ⦃Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor⦄ (k : Z ⟶ W)
            (hk : ((Sieve.generate R).pullback f).arrows k) (z : Z.V.obj.obj (op T)),
            (EtaleSiteHom.φ k).hom.app (op T) z = x.down.as → HEq t (val k hk (op T) z) := by
      rintro T ⟨⟨w⟩⟩ ⟨Z₀, k₀, hk₀, z₀, e₀⟩
      obtain rfl : (EtaleSiteHom.φ k₀).hom.app (op T) z₀ = w := e₀
      exact ⟨val k₀ hk₀ (op T) z₀, fun Z k hk z e => hval k₀ k hk₀ hk (op T) z₀ z e.symm⟩
    choose θ hθspec using hθex
    have hθnat : ∀ ⦃T T' : AlgebraicGeometry.Scheme.{u}⦄ (a : T' ⟶ T)
        (x : (ofAlgSpace W.V).toSchPseudofunctor.obj (.mk (op T))) (hx : Q x),
        (A.naturality a.op.toLoc).hom.toNatTrans.app x ≫
            (X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map (θ x hx) =
          θ _ (hQmap a x hx) ≫ (B.naturality a.op.toLoc).hom.toNatTrans.app x := by
      rintro T T' a ⟨⟨w⟩⟩ hx
      obtain ⟨Z, k, hk, z, e⟩ := id hx
      obtain rfl : (EtaleSiteHom.φ k).hom.app (op T) z = w := e
      have e0 := eq_of_heq (hθspec _ hx k hk z rfl)
      rw [e0]
      have e' : (EtaleSiteHom.φ k).hom.app (op T') (Z.V.obj.map a.op z) =
          W.V.obj.map a.op ((EtaleSiteHom.φ k).hom.app (op T) z) :=
        NatTrans.naturality_apply (EtaleSiteHom.φ k).hom a.op z
      have hheq := hθspec _ (hQmap a _ hx) k hk (Z.V.obj.map a.op z) e'
      let h : (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app (op T') (Z.V.obj.map a.op z))) :
          ULift.{u + 1} (Discrete (W.V.obj.obj (op T')))) ⟶
          ULift.up (Discrete.mk (W.V.obj.map a.op ((EtaleSiteHom.φ k).hom.app (op T) z))) :=
        ⟨by exact NatTrans.naturality_apply (EtaleSiteHom.φ k).hom a.op z⟩
      have transport : ∀ (p q : ULift.{u + 1} (Discrete (W.V.obj.obj (op T')))) (d : q ⟶ p)
          (t₁ : (A.app ⟨op T'⟩).toFunctor.obj p ⟶ (B.app ⟨op T'⟩).toFunctor.obj p)
          (t₂ : (A.app ⟨op T'⟩).toFunctor.obj q ⟶ (B.app ⟨op T'⟩).toFunctor.obj q),
          HEq t₁ t₂ → ∀ {E : X.toSchPseudofunctor.obj ⟨op T'⟩}
            (nA : (A.app ⟨op T'⟩).toFunctor.obj p ⟶ E) (nB : (B.app ⟨op T'⟩).toFunctor.obj p ⟶ E),
            t₂ ≫ (B.app ⟨op T'⟩).toFunctor.map d ≫ nB =
              (A.app ⟨op T'⟩).toFunctor.map d ≫ nA → nA = t₁ ≫ nB := by
        rintro ⟨⟨p⟩⟩ ⟨⟨q⟩⟩ d t₁ t₂ ht E nA nB hd
        obtain rfl : q = p := Discrete.eq_of_hom d
        obtain rfl := eq_of_heq ht
        obtain rfl : d = 𝟙 _ := Subsingleton.elim (α := (Discrete.mk q ⟶ Discrete.mk q)) _ _
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
          Category.id_comp] at hd
        exact hd.symm
      refine transport _ _ h _ _ hheq _ _ ?_
      have hnB := Pseudofunctor.StrongTrans.comp_naturality_hom_app W.v g a.op.toLoc
        (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app (op T) z)))
      have hnBk := Pseudofunctor.StrongTrans.comp_naturality_hom_app Z.v g a.op.toLoc (ULift.up (Discrete.mk z))
      have hnA := Pseudofunctor.StrongTrans.comp_naturality_hom_app (HodgeAtoms.Stack.ofPresheafHom φ.hom)
        V.v a.op.toLoc (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app (op T) z)))
      have hnAk := Pseudofunctor.StrongTrans.comp_naturality_hom_app
        (HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ k ≫ φ).hom)
        V.v a.op.toLoc (ULift.up (Discrete.mk z))
      have hy₀ : ((y k hk).hom.as.app ⟨op T'⟩).toNatTrans.app
            (ULift.up (Discrete.mk (Z.V.obj.map a.op z))) ≫
          ((Pseudofunctor.StrongTrans.vcomp Z.v g).naturality a.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk z)) =
          ((Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ k ≫ φ).hom)
            V.v).naturality a.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk z)) ≫
            (X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map
              (((y k hk).hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z))) :=
        congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk z)))
          ((y k hk).hom.as.naturality a.op.toLoc)
      have hg := (g.naturality a.op.toLoc).hom.toNatTrans.naturality (EtaleSiteHom.α k (op T) z).hom
      have hα := congrArg (g.app ⟨op T'⟩).toFunctor.map (EtaleSiteHom.α_naturality k a.op z)
      let G' := (g.app ⟨op T'⟩).toFunctor
      let c' := ((y k hk).hom.as.app ⟨op T'⟩).toNatTrans.app
        (ULift.up (Discrete.mk (Z.V.obj.map a.op z)))
      let uc := (X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map
        (((y k hk).hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk z)))
      let uα := (X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map
        ((g.app ⟨op T⟩).toFunctor.map (EtaleSiteHom.α k (op T) z).hom)
      let gα' := G'.map (EtaleSiteHom.α k (op T') (Z.V.obj.map a.op z)).hom
      let gh := G'.map ((W.v.app ⟨op T'⟩).toFunctor.map h)
      let gWn := G'.map ((W.v.naturality a.op.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app (op T) z))))
      let gnW := (g.naturality a.op.toLoc).hom.toNatTrans.app
        ((W.v.app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app (op T) z))))
      let gZn := G'.map ((Z.v.naturality a.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk z)))
      let gnZ := (g.naturality a.op.toLoc).hom.toNatTrans.app
        ((Z.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk z)))
      let gu := G'.map ((X'.toSchPseudofunctor.map a.op.toLoc).toFunctor.map
        (EtaleSiteHom.α k (op T) z).hom)
      let nAk := ((Pseudofunctor.StrongTrans.vcomp
        (HodgeAtoms.Stack.ofPresheafHom (EtaleSiteHom.φ k ≫ φ).hom)
        V.v).naturality a.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk z))
      have hyF : c' ≫ gZn ≫ gnZ = nAk ≫ uc := by
        refine Eq.trans ?_ hy₀
        exact congrArg (fun t => c' ≫ t) hnBk.symm
      have hgF : gu ≫ gnW = gnZ ≫ uα := hg
      have hαF : gZn ≫ gu = gα' ≫ gh ≫ gWn := by
        refine (G'.map_comp _ _).symm.trans (hα.trans ?_)
        exact (G'.map_comp _ _).trans (congrArg (fun t => gα' ≫ t) (G'.map_comp _ _))
      have hfinal := value_naturality_aux c' gα' gh gWn gnW gZn gnZ gu uα nAk uc hyF hgF hαF
      have hAh : (A.app ⟨op T'⟩).toFunctor.map h ≫ (A.naturality a.op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app (op T) z))) = nAk := by
        refine (congrArg (fun t => (A.app ⟨op T'⟩).toFunctor.map h ≫ t) hnA).trans
          (Eq.trans ?_ hnAk.symm)
        refine (Category.assoc _ _ _).symm.trans ?_
        refine congrArg (· ≫ _) ?_
        refine ((V.v.app ⟨op T'⟩).toFunctor.map_comp _ _).symm.trans ?_
        exact congrArg (V.v.app ⟨op T'⟩).toFunctor.map
          (Subsingleton.elim (α := (Discrete.mk _ ⟶ Discrete.mk _)) _ _)
      have hmapc : (X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map (val k hk (op T) z) =
          uc ≫ uα := CategoryTheory.Functor.map_comp _ _ _
      have hL : val k hk (op T') (Z.V.obj.map a.op z) ≫ (B.app ⟨op T'⟩).toFunctor.map h ≫
            (B.naturality a.op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app (op T) z))) =
          (c' ≫ gα') ≫ gh ≫ gWn ≫ gnW :=
        congrArg (fun t => (c' ≫ gα') ≫ gh ≫ t) hnB
      have hR : nAk ≫ uc ≫ uα = (A.app ⟨op T'⟩).toFunctor.map h ≫
          (A.naturality a.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app (op T) z))) ≫
            (X.toSchPseudofunctor.map a.op.toLoc).toFunctor.map (val k hk (op T) z) := by
        refine (congrArg (fun t => t ≫ uc ≫ uα) hAh.symm).trans ((Category.assoc _ _ _).trans ?_)
        exact congrArg (fun t => (A.app ⟨op T'⟩).toFunctor.map h ≫
          (A.naturality a.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app (op T) z))) ≫ t) hmapc.symm
      exact hL.trans (hfinal.trans hR)
    have : ∀ T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ,
        IsGroupoid (X.toSchPseudofunctor.obj T) := fun T => X.isGroupoid T.as.unop
    have : ∀ T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ,
        IsDiscrete ((ofAlgSpace W.V).toSchPseudofunctor.obj T) := fun T =>
      StackInGroupoids.isDiscrete_ofSheaf_obj
        ⟨AlgSpace.toPresheaf.obj W.V, (isSheaf_iff_isSheaf_of_type _ _).2
          ((isSheaf_iff_isSheaf_of_type _ _).1 W.V.property.isSheaf)⟩ T
    obtain ⟨η, hη⟩ := exists_iso_of_local AlgebraicGeometry.Scheme.fppfTopology A B Q hQmap hQloc
      θ hθnat
    refine ⟨⟨φ, η⟩, rfl, fun Z k hk => ?_⟩
    rw [hy k hk]
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext z
    obtain ⟨⟨z⟩⟩ := z
    have hq : Q (T := T.as.unop) (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app T.as z))) :=
      ⟨Z, k, hk, z, rfl⟩
    have e1 := hη (T := T.as.unop) _ hq
    have e2 := eq_of_heq (hθspec (T := T.as.unop) _ hq k hk z rfl)
    change (η.hom.as.app ⟨T.as⟩).toNatTrans.app
        (ULift.up (Discrete.mk ((EtaleSiteHom.φ k).hom.app T.as z))) ≫
      (g.app ⟨T.as⟩).toFunctor.map (EtaleSiteHom.α k T.as z).inv = _
    refine (congrArg (· ≫ (g.app ⟨T.as⟩).toFunctor.map (EtaleSiteHom.α k T.as z).inv)
      (e1.trans e2)).trans ?_
    exact map_hom_inv_aux (g.app ⟨T.as⟩).toFunctor (EtaleSiteHom.α k T.as z) _
  obtain ⟨s, -, hs⟩ := hmod
  exact ⟨s, hs⟩

end HodgeAtoms.Stack

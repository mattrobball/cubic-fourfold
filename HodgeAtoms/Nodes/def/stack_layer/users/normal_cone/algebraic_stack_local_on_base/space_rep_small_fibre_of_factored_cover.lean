module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import TauCeti.AlgebraicGeometry.Stack.OfSheaf

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Limits

namespace HodgeAtoms.Stack

universe u

/-- Isomorphism classes of `F ×_G h_T` over `S` lying over one map `S → T` are `u`-small when
that map factors through the tests `U_i` on an fppf cover and each `F ×_G h_{U_i}` is
`u`-small. -/
@[blueprint "space_rep_small_fibre_of_factored_cover"]
theorem space_rep_small_fibre_of_factored_cover
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) (schemeStack T))
    (hlocalSmall : ∀ i (b : Scheme.{u}ᵒᵖ),
      Small.{u, u + 1} (Quotient (isIsomorphicSetoid
        (CategoricalPullback (f.app ⟨b⟩).toFunctor
          (((q i).vcomp t).app ⟨b⟩).toFunctor))))
    {S : Scheme.{u}} (φ : S ⟶ T)
    {J : Type u} (V : J → Scheme.{u}) (p : ∀ j, V j ⟶ S)
    (hcover : Sieve.ofArrows V p ∈ Scheme.fppfTopology S)
    (hfactor : ∀ j, ∃ (i : I)
        (w : (schemeStack (U i)).toSchPseudofunctor.obj ⟨op (V j)⟩),
        ((q i).app ⟨op (V j)⟩).toFunctor.obj w =
          ((schemeStack T).toSchPseudofunctor.map (p j).op.toLoc).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (op S)).symm φ)) :
    Small.{u, u + 1}
      { cq : Quotient (isIsomorphicSetoid
          (CategoricalPullback (f.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor)) //
        Pseudofunctor.ofPresheaf.objEquiv (op S) (Quotient.out cq).snd = φ } := by
  classical
  let P := TauCeti.Stack.twoFiberProduct.{u + 1, u} f t
  have hEq : (P.toDescentData p).IsEquivalence :=
    P.isEquivalence_toDescentData p hcover
  choose i₀ w₀ hw₀ using hfactor
  let L (j : J) := CategoricalPullback (f.app ⟨op (V j)⟩).toFunctor
    (((q (i₀ j)).vcomp t).app ⟨op (V j)⟩).toFunctor
  have hL (j : J) : Small.{u, u + 1} (Quotient (isIsomorphicSetoid (L j))) :=
    hlocalSmall (i₀ j) (op (V j))
  let Sk (j : J) := Shrink.{u} (Quotient (isIsomorphicSetoid (L j)))
  let rep (j : J) (s : Sk j) : L j := Quotient.out ((equivShrink _).symm s)
  let toGlob (j : J) (z : L j) : P.obj ⟨op (V j)⟩ :=
    ⟨z.fst, ((q (i₀ j)).app ⟨op (V j)⟩).toFunctor.obj z.snd, z.iso⟩
  -- Gluing isos between chosen representatives, indexed by the pairwise pullbacks of the cover.
  -- This type is `u`-small, and it surjects onto the isomorphism classes over `φ`.
  let glue (s : ∀ j, Sk j) :=
    ∀ j k,
      (P.map (pullback.fst (p j) (p k)).op.toLoc).toFunctor.obj (toGlob j (rep j (s j))) ⟶
        (P.map (pullback.snd (p j) (p k)).op.toLoc).toFunctor.obj (toGlob k (rep k (s k)))
  have hglue : Small.{u} (Σ s : ∀ j, Sk j, glue s) := inferInstance
  -- Classes over `φ` inject into the `u`-small gluing data: read the local class of each
  -- restriction, then the descent iso of the global object conjugated onto the representatives.
  let Fibre :=
    { cq : Quotient (isIsomorphicSetoid
        (CategoricalPullback (f.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor)) //
      Pseudofunctor.ofPresheaf.objEquiv (op S) (Quotient.out cq).snd = φ }
  let restr (cq : Fibre) (j : J) : P.obj ⟨op (V j)⟩ :=
    (P.map (p j).op.toLoc).toFunctor.obj (Quotient.out cq.1)
  have hsnd (cq : Fibre) (j : J) :
      (restr cq j).snd = ((q (i₀ j)).app ⟨op (V j)⟩).toFunctor.obj (w₀ j) := by
    change (((P.map (p j).op.toLoc).toFunctor.obj (Quotient.out cq.1))).snd = _
    rw [TauCeti.Stack.twoFiberProduct.map_obj_snd']
    exact (congrArg
      (((schemeStack T).toSchPseudofunctor.map (p j).op.toLoc).toFunctor.obj)
      ((Equiv.eq_symm_apply (Pseudofunctor.ofPresheaf.objEquiv (op S))).mpr cq.2)).trans
        (hw₀ j).symm
  -- The restricted object, rewritten so its second component is the chosen factor `w₀`.
  let ℓ (cq : Fibre) (j : J) : L j :=
    ⟨(restr cq j).fst, w₀ j,
      (restr cq j).iso ≪≫
        eqToIso (congrArg ((t.app ⟨op (V j)⟩).toFunctor.obj) (hsnd cq j))⟩
  let sOf (cq : Fibre) (j : J) : Sk j :=
    (equivShrink (Quotient (isIsomorphicSetoid (L j))))
      (Quotient.mk (isIsomorphicSetoid (L j)) (ℓ cq j))
  have hclass (cq : Fibre) (j : J) :
      Quotient.mk (isIsomorphicSetoid (L j)) (rep j (sOf cq j)) =
        Quotient.mk _ (ℓ cq j) := by
    rw [show rep j (sOf cq j) =
      Quotient.out ((equivShrink (Quotient (isIsomorphicSetoid (L j)))).symm (sOf cq j)) from rfl]
    rw [Quotient.out_eq]
    simp [sOf]
  let eRep (cq : Fibre) (j : J) : ℓ cq j ≅ rep j (sOf cq j) :=
    (Classical.choice (Quotient.exact (hclass cq j))).symm
  let eSnd (cq : Fibre) (j : J) : restr cq j ≅ toGlob j (ℓ cq j) :=
    CategoricalPullback.mkIso (Iso.refl _) (eqToIso (hsnd cq j))
      (by
        have hiso : (toGlob j (ℓ cq j)).iso =
            (restr cq j).iso ≪≫
              eqToIso (congrArg ((t.app ⟨op (V j)⟩).toFunctor.obj) (hsnd cq j)) := rfl
        rw [hiso, Iso.trans_hom, eqToIso.hom, Iso.refl_hom,
          (f.app ⟨op (V j)⟩).toFunctor.map_id, Category.id_comp, eqToIso.hom, eqToHom_map])
  let toGlobIso (cq : Fibre) (j : J) :
      toGlob j (ℓ cq j) ≅ toGlob j (rep j (sOf cq j)) :=
    CategoricalPullback.mkIso (asIso (eRep cq j).hom.fst)
      (asIso (((q (i₀ j)).app ⟨op (V j)⟩).toFunctor.map (eRep cq j).hom.snd))
      (eRep cq j).hom.w
  let eLoc (cq : Fibre) (j : J) :
      restr cq j ≅ toGlob j (rep j (sOf cq j)) :=
    eSnd cq j ≪≫ toGlobIso cq j
  let descHom (cq : Fibre) (j k : J) :
      (P.map (pullback.fst (p j) (p k)).op.toLoc).toFunctor.obj (restr cq j) ⟶
        (P.map (pullback.snd (p j) (p k)).op.toLoc).toFunctor.obj (restr cq k) :=
    ((P.toDescentData p).obj (Quotient.out cq.1)).hom
      (pullback.fst (p j) (p k) ≫ p j)
      (pullback.fst (p j) (p k))
      (pullback.snd (p j) (p k))
      rfl
      ((pullback.condition :
        pullback.fst (p j) (p k) ≫ p j = pullback.snd (p j) (p k) ≫ p k).symm)
  let glueOf (cq : Fibre) : glue (fun j => sOf cq j) :=
    fun j k =>
      (P.map (pullback.fst (p j) (p k)).op.toLoc).toFunctor.map (eLoc cq j).inv ≫
        descHom cq j k ≫
        (P.map (pullback.snd (p j) (p k)).op.toLoc).toFunctor.map (eLoc cq k).hom
  let embed (cq : Fibre) : Σ s : ∀ j, Sk j, glue s :=
    ⟨fun j => sOf cq j, glueOf cq⟩
  have hinj : Function.Injective embed := by
    intro cq₁ cq₂ h
    let E := (P.toDescentData p).asEquivalence
    let D (cq : Fibre) := (P.toDescentData p).obj (Quotient.out cq.1)
    have hsig :
        (⟨fun j => sOf cq₁ j, glueOf cq₁⟩ : Σ s : ∀ j, Sk j, glue s) =
          ⟨fun j => sOf cq₂ j, glueOf cq₂⟩ := h
    obtain ⟨hs, hg⟩ := Sigma.mk.inj_iff.mp hsig
    -- Equal skeleton indices make the chosen local representatives agree, so the
    -- comparison isos `eLoc` have the same target and conjugate to an iso of restrictions.
    let eObj (j : J) : (D cq₁).obj j ≅ (D cq₂).obj j :=
      eLoc cq₁ j ≪≫
        eqToIso (congrArg (fun s : ∀ j, Sk j => toGlob j (rep j (s j))) hs) ≪≫
        (eLoc cq₂ j).symm
    -- On each double overlap the embedded gluing homs agree, so `eObj` commutes with
    -- the canonical descent homs of the two global objects.
    have hpair : ∀ j k,
        (P.map (pullback.fst (p j) (p k)).op.toLoc).toFunctor.map (eObj j).hom ≫
          (D cq₂).hom (pullback.fst (p j) (p k) ≫ p j)
            (pullback.fst (p j) (p k)) (pullback.snd (p j) (p k)) rfl
            (IsPullback.of_hasPullback (p j) (p k)).w.symm =
        (D cq₁).hom (pullback.fst (p j) (p k) ≫ p j)
            (pullback.fst (p j) (p k)) (pullback.snd (p j) (p k)) rfl
            (IsPullback.of_hasPullback (p j) (p k)).w.symm ≫
          (P.map (pullback.snd (p j) (p k)).op.toLoc).toFunctor.map (eObj k).hom := by
      intro j k
      let fst := pullback.fst (p j) (p k)
      let snd := pullback.snd (p j) (p k)
      let m1 := (P.map fst.op.toLoc).toFunctor
      let m2 := (P.map snd.op.toLoc).toFunctor
      let ej := eqToIso (congrArg (fun s : ∀ t, Sk t => toGlob j (rep j (s j))) hs)
      let ek := eqToIso (congrArg (fun s : ∀ t, Sk t => toGlob k (rep k (s k))) hs)
      have htransport {s₁ s₂ : ∀ t, Sk t} (hseq : s₁ = s₂) (g₁ : glue s₁) (g₂ : glue s₂)
          (hg' : HEq g₁ g₂) :
          m1.map (eqToIso (congrArg (fun s => toGlob j (rep j (s j))) hseq)).hom ≫ g₂ j k =
            g₁ j k ≫ m2.map (eqToIso (congrArg (fun s => toGlob k (rep k (s k))) hseq)).hom := by
        subst hseq
        obtain rfl := eq_of_heq hg'
        rw [eqToIso_refl, eqToIso_refl, Iso.refl_hom, Iso.refl_hom]
        rw [m1.map_id (toGlob j (rep j (s₁ j))), m2.map_id (toGlob k (rep k (s₁ k))),
          Category.id_comp, Category.comp_id]
      have hglue := htransport hs (glueOf cq₁) (glueOf cq₂) hg
      have hD (cq : Fibre) :
          (D cq).hom (fst ≫ p j) fst snd rfl
              (IsPullback.of_hasPullback (p j) (p k)).w.symm =
            descHom cq j k := by
        simp only [descHom, fst, snd]
        exact congrArg
          (fun pf =>
            ((P.toDescentData p).obj (Quotient.out cq.1)).hom (fst ≫ p j) fst snd rfl pf)
          (Subsingleton.elim _ _)
      have hehom (t : J) :
          (eObj t).hom =
            (eLoc cq₁ t).hom ≫
              (eqToIso (congrArg (fun s : ∀ r, Sk r => toGlob t (rep t (s t))) hs)).hom ≫
              (eLoc cq₂ t).inv := by
        rfl
      have hinv₁ : m1.map (eLoc cq₁ j).hom ≫ m1.map (eLoc cq₁ j).inv = 𝟙 _ := by
        rw [← m1.map_comp, Iso.hom_inv_id, m1.map_id]
      have hinv₂ : m2.map (eLoc cq₂ k).hom ≫ m2.map (eLoc cq₂ k).inv = 𝟙 _ := by
        rw [← m2.map_comp, Iso.hom_inv_id, m2.map_id]
      dsimp only [fst, snd, m1, m2] at hglue hinv₁ hinv₂
      simp only [glueOf, Category.assoc] at hglue
      rw [hD cq₁, hD cq₂, hehom j, hehom k]
      change m1.map ((eLoc cq₁ j).hom ≫ ej.hom ≫ (eLoc cq₂ j).inv) ≫ descHom cq₂ j k =
        descHom cq₁ j k ≫ m2.map ((eLoc cq₁ k).hom ≫ ek.hom ≫ (eLoc cq₂ k).inv)
      rw [m1.map_comp, m1.map_comp, m2.map_comp, m2.map_comp]
      simp only [Category.assoc] at hglue ⊢
      have hglue' := congrArg
        (fun f => m1.map (eLoc cq₁ j).hom ≫ f ≫ m2.map (eLoc cq₂ k).inv) hglue
      dsimp only [fst, snd, m1, m2, ej, ek] at hglue' hinv₁ hinv₂ ⊢
      simp only [← Category.assoc] at hglue'
      rw [hinv₁] at hglue'
      rw [Category.assoc] at hglue'
      rw [hinv₂] at hglue'
      simp only [Category.id_comp, Category.comp_id, Category.assoc] at hglue' ⊢
      exact hglue'
    let eHom : D cq₁ ⟶ D cq₂ :=
      Pseudofunctor.DescentData.homMkOfIsPullback (fun j => (eObj j).hom)
        (P := fun j k => pullback (p j) (p k))
        (p₁ := fun j k => pullback.fst (p j) (p k))
        (p₂ := fun j k => pullback.snd (p j) (p k))
        (fun j k => IsPullback.of_hasPullback (p j) (p k))
        (fun j k => hpair j k)
    let φ : D cq₁ ≅ D cq₂ :=
      Pseudofunctor.DescentData.isoMk eObj (by
        intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
        have hc := eHom.comm q f₁ f₂ hf₁ hf₂
        rw [Pseudofunctor.DescentData.homMkOfIsPullback_hom,
          Pseudofunctor.DescentData.homMkOfIsPullback_hom] at hc
        exact hc)
    let eGlob : Quotient.out cq₁.1 ≅ Quotient.out cq₂.1 :=
      E.unitIso.app (Quotient.out cq₁.1) ≪≫
        E.inverse.mapIso φ ≪≫
        (E.unitIso.app (Quotient.out cq₂.1)).symm
    have hmk : cq₁.1 = cq₂.1 := by
      rw [← Quotient.out_eq cq₁.1, ← Quotient.out_eq cq₂.1]
      exact Quotient.sound ⟨eGlob⟩
    exact Subtype.ext hmk
  exact small_of_injective hinj

end HodgeAtoms.Stack

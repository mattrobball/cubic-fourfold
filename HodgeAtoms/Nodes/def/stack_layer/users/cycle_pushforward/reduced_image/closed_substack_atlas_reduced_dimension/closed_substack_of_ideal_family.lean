module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_order_reflection
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Given a stack in groupoids `X` and an isomorphism-invariant, pullback-compatible family of
ideal sheaves `J(S, x)` on all test schemes `S` and objects `x ∈ X(S)`, the predicate
`J(S, x) = ⊥` defines a closed substack `W` of `X`. -/
theorem closedSubstack_of_ideal_family {X : StackInGroupoids.{u}}
    (J_of : ∀ (S : Scheme.{u}), X.toSchPseudofunctor.obj ⟨op S⟩ → S.IdealSheafData)
    (hJ_of_iso : ∀ {S : Scheme.{u}} {x x' : X.toSchPseudofunctor.obj ⟨op S⟩},
      (x ≅ x') → J_of S x = J_of S x')
    (hJ_of_map : ∀ {S' S : Scheme.{u}} (q : S' ⟶ S) (x : X.toSchPseudofunctor.obj ⟨op S⟩),
      J_of S' ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) = (J_of S x).comap q) :
    ∃ W : ClosedSubstack X,
      (∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.toSchPseudofunctor.obj S),
        W.objects.prop S x ↔ J_of S.as.unop x = ⊥) ∧
      ∀ (S : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack S) X),
        let P : X.toSchPseudofunctor.ObjectProperty := W.objects
        letI : P.IsClosedUnderMapObj := W.isClosedUnderMapObj
        let J := J_of S ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)
        ∃ (R : SpaceRep P.ι t) (e : R.space ≅ yoneda.obj J.subscheme),
          e.inv ≫ R.toBase = yoneda.map J.subschemeι := by
  classical
  have discrete_hom_sub : ∀ {α : Type u} {x y : ULift.{u + 1} (Discrete α)} (f g : x ⟶ y),
      f = g := by
    intro α x y f g
    cases f; cases g; congr 1
  have hschemeNat : ∀ {U S : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X)
      (v : S ⟶ U),
      (X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) ≅
      (p.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨v⟩⟩) := by
    intro U S p v
    refine (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) ≪≫
      (p.app (.mk (op S))).toFunctor.mapIso
        (eqToIso (congrArg (fun m : S ⟶ U => (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩))
          (Category.comp_id v)))
  have hcomap_eq_bot_iff_le_ker : ∀ {S Q : Scheme.{u}} (I : S.IdealSheafData) (q : Q ⟶ S),
      I.comap q = ⊥ ↔ I ≤ q.ker := by
    intro S Q I q
    rw [← le_bot_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
  have hcomap_subschemeι : ∀ {S : Scheme.{u}} (I : S.IdealSheafData),
      I.comap I.subschemeι = ⊥ := fun I =>
    (hcomap_eq_bot_iff_le_ker I I.subschemeι).mpr (by rw [I.ker_subschemeι])
  let P : X.toSchPseudofunctor.ObjectProperty :=
    ⟨fun S x => J_of S.as.unop x = ⊥⟩
  have hIso : P.IsClosedUnderIsomorphisms :=
    ⟨fun S => ⟨fun e hx => by
      change J_of S.as.unop _ = ⊥
      rw [← hJ_of_iso e]
      exact hx⟩⟩
  have hRes : P.IsClosedUnderMapObj :=
    ⟨fun {S₁ S₂} x hx q => by
      change J_of S₂.as.unop ((X.toSchPseudofunctor.map q.as.unop.op.toLoc).toFunctor.obj x) = ⊥
      rw [hJ_of_map q.as.unop x, hx, Scheme.IdealSheafData.comap_bot]⟩
  have hbot_of_fppf : ∀ {S₀ : Scheme.{u}} (R : Sieve S₀),
      Scheme.fppfPrecoverage.Saturate S₀ R →
      ∀ {W : Scheme.{u}} (q : W ⟶ S₀) (I : W.IdealSheafData),
        (∀ {T' : Scheme.{u}} (f : T' ⟶ W), R (f ≫ q) → I.comap f = ⊥) → I = ⊥ := by
    intro S₀ R hR
    induction hR with
    | of S₀ S hS =>
      intro W q I hI
      let A := Σ (T' : Scheme.{u}), { f : T' ⟶ S₀ // S f }
      let Ta : A → Scheme.{u} := fun a => Limits.pullback a.2.1 q
      let r : ∀ a : A, Ta a ⟶ W := fun a => Limits.pullback.snd a.2.1 q
      have hprop : ∀ a : A, Flat a.2.1 ∧ LocallyOfFinitePresentation a.2.1 := fun a =>
        hS.2 a.2.2
      have hFlat : ∀ a : A, Flat (r a) := fun a => by
        have := (hprop a).1
        dsimp [r]; infer_instance
      have hLFP : ∀ a : A, LocallyOfFinitePresentation (r a) := fun a => by
        have := (hprop a).2
        dsimp [r]; infer_instance
      have hcov : ∀ w : W, ∃ (a : A) (z : Ta a), r a z = w := by
        intro w
        obtain ⟨T', f, hf, x, hx⟩ :=
          (Presieve.mem_comap_jointlySurjectivePrecoverage_iff Scheme.forget).mp hS.1 (q w)
        have hx' : f x = q w := hx
        obtain ⟨z, _, hz⟩ := @Scheme.Pullback.exists_preimage_pullback T' W S₀ f q x w hx'
        exact ⟨⟨T', f, hf⟩, z, hz⟩
      refine le_bot_iff.mp
        (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection r hcov I ⊥ fun a => ?_)
      rw [Scheme.IdealSheafData.comap_bot]
      have hmem : Sieve.generate S (r a ≫ q) := by
        rw [← Limits.pullback.condition]
        exact ⟨a.1, Limits.pullback.fst a.2.1 q, a.2.1, a.2.2, rfl⟩
      exact (hI (r a) hmem).le
    | top S₀ =>
      intro W q I hI
      have h1 := hI (𝟙 W) trivial
      simpa only [Scheme.IdealSheafData.comap_id] using h1
    | pullback S₀ S _ Y' f ih =>
      intro W q I hI
      exact ih (q ≫ f) I fun g hg => hI g (by simpa [Category.assoc] using hg)
    | transitive S₀ S R _ _ ihS ihR =>
      intro W q I hI
      refine ihS q I fun {T'} g hg => ?_
      exact ihR hg (𝟙 T') (I.comap g) fun {T''} k hk => by
        rw [← Scheme.IdealSheafData.comap_comp]
        exact hI (k ≫ g) (by simpa [Category.assoc] using hk)
  have hStack : P.fullsubcategory.IsStack Scheme.fppfTopology := by
    let _ := X.isStack
    refine (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun S => X.isGroupoid S.unop) P).mpr ?_
    intro S x R hR hRx
    change J_of S x = ⊥
    refine hbot_of_fppf R (Precoverage.mem_toGrothendieck_iff.mp hR) (𝟙 S) (J_of S x) ?_
    intro T' f hf
    rw [Category.comp_id] at hf
    rw [← hJ_of_map f x]
    exact hRx f hf
  have hrepresentation (S : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack S) X) :
      let J := J_of S ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)
      ∃ R : SpaceRep P.ι t,
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase ∧
        ∃ e : R.space ≅ yoneda.obj J.subscheme, e.inv ≫ R.toBase = yoneda.map J.subschemeι := by
    as_aux_lemma =>
      let x := (t.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)
      let J := J_of S x
      let Z : Scheme.{u} := J.subscheme
      let ι : Z ⟶ S := J.subschemeι
      have : AlgebraicGeometry.IsClosedImmersion ι := inferInstance
      have hJt : ∀ {Q : Scheme.{u}} (q : Q ⟶ S),
          J_of Q ((t.app ⟨op Q⟩).toFunctor.obj ⟨⟨q⟩⟩) = J.comap q := fun q =>
        (hJ_of_iso (hschemeNat t q).symm).trans (hJ_of_map q x)
      let objF (b : Scheme.{u}ᵒᵖ)
          (r : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).obj ⟨b⟩) :
          Limits.CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        ⟨⟨(t.app ⟨b⟩).toFunctor.obj ⟨⟨pt (yoneda.obj Z) r ≫ ι⟩⟩, by
            change J_of b.unop ((t.app ⟨b⟩).toFunctor.obj ⟨⟨pt (yoneda.obj Z) r ≫ ι⟩⟩) = ⊥
            rw [hJt, Scheme.IdealSheafData.comap_comp, hcomap_subschemeι,
              Scheme.IdealSheafData.comap_bot]⟩,
          ⟨⟨pt (yoneda.obj Z) r ≫ ι⟩⟩, Iso.refl _⟩
      have hthin (b : Scheme.{u}ᵒᵖ)
          {c d : Limits.CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
          (f g : c ⟶ d) : f = g := by
        have hsnd : f.snd = g.snd := discrete_hom_sub _ _
        apply Limits.CategoricalPullback.hom_ext _ hsnd
        apply (P.prop ⟨b⟩).fullyFaithfulι.map_injective
        apply (cancel_mono d.iso.hom).mp
        change (P.ι.app ⟨b⟩).toFunctor.map f.fst ≫ d.iso.hom =
          (P.ι.app ⟨b⟩).toFunctor.map g.fst ≫ d.iso.hom
        rw [f.w, g.w, hsnd]
      let equivF (b : Scheme.{u}ᵒᵖ) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).obj ⟨b⟩ ⥤
            Limits.CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        { obj := objF b
          map := fun f => eqToHom (congrArg (objF b) (pt_injective (hom_eq (yoneda.obj Z) f)))
          map_id := fun _ => hthin b _ _
          map_comp := fun _ _ => hthin b _ _ }
      have hEq (b : Scheme.{u}ᵒᵖ) : (equivF b).IsEquivalence := by
        have hfaithful : (equivF b).Faithful := ⟨fun _ => discrete_hom_sub _ _⟩
        have hfull : (equivF b).Full := ⟨fun {r r'} f => by
          have hr : pt (yoneda.obj Z) r = pt (yoneda.obj Z) r' :=
            (cancel_mono ι).mp (hom_eq (yoneda.obj S) f.snd)
          exact ⟨homOfEq (yoneda.obj Z) hr, hthin b _ _⟩⟩
        have hessSurj : (equivF b).EssSurj := ⟨fun c => by
          let q : b.unop ⟶ S := pt (yoneda.obj S) c.snd
          have hq : ι.ker ≤ q.ker := by
            rw [J.ker_subschemeι, ← hcomap_eq_bot_iff_le_ker, ← hJt q]
            exact (hJ_of_iso c.iso.symm).trans c.fst.property
          let r : b.unop ⟶ Z := AlgebraicGeometry.IsClosedImmersion.lift ι q hq
          have hsnd : (objF b ⟨⟨r⟩⟩).snd = c.snd :=
            pt_injective (P := yoneda.obj S) (AlgebraicGeometry.IsClosedImmersion.lift_fac ι q hq)
          let k := (t.app ⟨b⟩).toFunctor.mapIso (eqToIso hsnd)
          refine ⟨⟨⟨r⟩⟩, ⟨Limits.CategoricalPullback.mkIso
            (ObjectProperty.isoMk _ (k ≪≫ c.iso.symm)) (eqToIso hsnd) ?_⟩⟩
          change (k.hom ≫ c.iso.inv) ≫ c.iso.hom = 𝟙 _ ≫ k.hom
          simp⟩
        exact ⟨hfaithful, hfull, hessSurj⟩
      have hmap_iso {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
          (r : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).obj ⟨b⟩) :
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P.ι t u).obj (objF b r)).iso.hom =
            (Cat.Hom.toNatIso (t.naturality u.toLoc)).inv.app (objF b r).snd := by
        let c := objF b r
        have hnat :
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P.ι t u).obj c).iso.hom =
              (P.ι.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
                (X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app c.snd := by
          rfl
        rw [hnat]
        let F := (X.toSchPseudofunctor.map u.toLoc).toFunctor
        let α := (Cat.Hom.toNatIso (t.naturality u.toLoc)).inv.app c.snd
        change 𝟙 _ ≫ F.map (𝟙 _) ≫ α = α
        calc
          𝟙 _ ≫ F.map (𝟙 _) ≫ α = F.map (𝟙 _) ≫ α := Category.id_comp _
          _ = 𝟙 _ ≫ α := congrArg (· ≫ α) (CategoryTheory.Functor.map_id F _)
          _ = α := Category.id_comp α
      let equivNat {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).map u.toLoc).toFunctor ⋙ equivF b' ≅
            equivF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P.ι t u := by
        refine NatIso.ofComponents (fun r => ?_) (fun _ => hthin b' _ _)
        let r' : b.unop ⟶ Z := pt (yoneda.obj Z) r
        have hcomp : (⟨⟨(u.unop ≫ r') ≫ ι⟩⟩ :
            (schemeStack S).toSchPseudofunctor.obj ⟨b'⟩) =
          ⟨⟨u.unop ≫ (r' ≫ ι)⟩⟩ := by rw [Category.assoc]
        let k := (t.app ⟨b'⟩).toFunctor.mapIso (eqToIso hcomp)
        let n := (Cat.Hom.toNatIso (t.naturality u.toLoc)).app ⟨⟨r' ≫ ι⟩⟩
        refine Limits.CategoricalPullback.mkIso (ObjectProperty.isoMk _ (k ≪≫ n))
          (eqToIso hcomp) ?_
        change (k.hom ≫ n.hom) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P.ι t u).obj (objF b r)).iso.hom = 𝟙 _ ≫ k.hom
        rw [hmap_iso]
        change (k.hom ≫ n.hom) ≫ n.inv = 𝟙 _ ≫ k.hom
        exact (Category.assoc k.hom n.hom n.inv).trans
          ((congrArg (fun f => k.hom ≫ f) n.hom_inv_id).trans
            ((Category.comp_id k.hom).trans (Category.id_comp k.hom).symm))
      let R : SpaceRep P.ι t :=
        { space := yoneda.obj Z
          isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj Z
          equiv := equivF
          isEquivalence := hEq
          naturality := equivNat }
      have htoBase : R.toBase = yoneda.map ι := by
        ext b r
        rfl
      refine ⟨R, ?_, Iso.refl _, ?_⟩
      · rw [htoBase]
        exact MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion)
          (F := yoneda) (inferInstance : AlgebraicGeometry.IsClosedImmersion ι)
      · exact (Category.id_comp _).trans htoBase
  have hClosed : HodgeAtoms.Stack.IsClosedImmersion
      (X := ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid X P, hStack⟩)
      (Y := X) P.ι :=
    ⟨fun S => objectProperty_fullsubcategory_isGroupoid X P S, X.isGroupoid, fun S t => by
      obtain ⟨R, hR, _⟩ := hrepresentation S t
      exact ⟨R, hR⟩⟩
  refine ⟨ClosedSubstack.mk P hIso hRes hStack hClosed, fun _ _ => Iff.rfl, ?_⟩
  intro S t
  obtain ⟨R, _, e, he⟩ := hrepresentation S t
  exact ⟨R, e, he⟩

end HodgeAtoms.Stack

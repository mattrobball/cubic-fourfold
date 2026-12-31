module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# Covering sieves give epimorphic coproduct maps under the section-pair functor

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPair_coveringSieve_epi` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers). The indexing type contains exactly the pairs `(d, a)` of an object `d` of `X_et`
and an arrow `a : d ⟶ c` belonging to the sieve.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a covering sieve `S` on an object `c` of `X_et`, the canonical map from the coproduct of
the section-pair sheaves `u_g(d)` over all arrows `a : d ⟶ c` in `S` to `u_g(c)`, with components
`u_g(a)`, is an epimorphism of sheaves on `X'_et`. -/
@[blueprint "def.stack_layer.users.relative_duality.covering_sieve_epimorphism"]
theorem sectionPair_coveringSieve_epi {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c)
    (hS : S ∈ etaleTopology X.toSchPseudofunctor c) :
    let J := etaleTopology X'.toSchPseudofunctor
    letI : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) := Sheaf.instHasColimitsOfSize
    Epi (Sigma.desc (fun a : (S.arrows.uncurry : Type _) =>
      (sectionPairFunctor g hX hX').map a.1.2)) := by
  intro J
  let : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
  let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  let F := sectionPairFunctor g hX hX'
  let liftSieve : ∀ (c₀ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S₀ : Sieve c₀)
      (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (s : (F.obj c₀).obj.obj (Opposite.op W)), Sieve W := fun c₀ S₀ W s =>
    { arrows := fun {W'} k =>
        ∃ (d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a : d ⟶ c₀) (_ : S₀ a)
          (t : (F.obj d).obj.obj (Opposite.op W')),
          (F.map a).hom.app (Opposite.op W') t = (F.obj c₀).obj.map k.op s
      downward_closed := by
        rintro W' W'' k ⟨d, a, ha, t, ht⟩ l
        refine ⟨d, a, ha, (F.obj d).obj.map l.op t, ?_⟩
        rw [NatTrans.naturality_apply, ht]
        exact (ConcreteCategory.congr_hom ((F.obj c₀).obj.map_comp k.op l.op) s).symm }
  let K : GrothendieckTopology (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    { sieves := fun c₀ => { S₀ |
        ∀ {c₁ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : c₁ ⟶ c₀)
          (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
          (s : (F.obj c₁).obj.obj (Opposite.op W)),
          liftSieve c₁ (S₀.pullback f) W s ∈ J W }
      top_mem' := by
        intro c₀ c₁ f W s
        have htop : liftSieve c₁ ((⊤ : Sieve c₀).pullback f) W s = ⊤ := by
          ext W' k
          simp only [Sieve.top_apply, iff_true]
          refine ⟨c₁, 𝟙 c₁, trivial, (F.obj c₁).obj.map k.op s, ?_⟩
          rw [F.map_id]
          rfl
        rw [htop]
        exact J.top_mem W
      pullback_stable' := by
        intro c₀ c₁ S₀ f hS₀ c₂ h W s
        have hpb : (S₀.pullback f).pullback h = S₀.pullback (h ≫ f) := by
          ext d a
          simp [Sieve.pullback_apply, Category.assoc]
        rw [hpb]
        exact hS₀ (h ≫ f) W s
      transitive' := by
        intro c₀ S₀ hS₀ R₀ hR₀ c₁ f W s
        have h1 : liftSieve c₁ (S₀.pullback f) W s ∈ J W := hS₀ f W s
        refine J.transitive h1 (liftSieve c₁ (R₀.pullback f) W s) ?_
        intro W' k hk
        rcases hk with ⟨d, b, hb, t, ht⟩
        have h2 : liftSieve d ((R₀.pullback (b ≫ f)).pullback (𝟙 d)) W' t ∈ J W' :=
          hR₀ hb (𝟙 d) W' t
        refine J.superset_covering ?_ h2
        intro W'' l hl
        rcases hl with ⟨e, m, hm, r, hr⟩
        refine ⟨e, m ≫ b, ?_, r, ?_⟩
        · simpa [Sieve.pullback_apply, Category.assoc] using hm
        · rw [F.map_comp]
          change (F.map b).hom.app (Opposite.op W'') ((F.map m).hom.app (Opposite.op W'') r) = _
          rw [hr, NatTrans.naturality_apply, ht]
          exact (ConcreteCategory.congr_hom ((F.obj c₁).obj.map_comp k.op l.op) s).symm }
  have hBase : etalePrecoverage X.toSchPseudofunctor ≤ K.toPrecoverage := by
    have isSpecOfField_subsingleton :
        ∀ {S : AlgebraicGeometry.Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
      intro S hS
      obtain ⟨K, hK, ⟨e⟩⟩ := hS
      let _ := hK.toField
      let e : S ≅ AlgebraicGeometry.Spec (CommRingCat.of K) := e
      refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
      rw [← AlgebraicGeometry.Scheme.hom_inv_apply e a,
        ← AlgebraicGeometry.Scheme.hom_inv_apply e b,
        Subsingleton.elim (e.hom a) (e.hom b)]
    have pointsRel_trans :
        ∀ {Y : SchemePresheaf.{u}} {a b c : FieldPoint Y},
          (∃ (L : AlgebraicGeometry.Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
            Y.map i.op a.x = Y.map j.op b.x) →
          (∃ (L : AlgebraicGeometry.Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ b.S) (j : L ⟶ c.S),
            Y.map i.op b.x = Y.map j.op c.x) →
          ∃ (L : AlgebraicGeometry.Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ c.S),
            Y.map i.op a.x = Y.map j.op c.x := by
      intro Y a b c ⟨L1, hL1, i1, j1, e1⟩ ⟨L2, hL2, i2, j2, e2⟩
      let pt1 : L1 := Classical.choice (isSpecOfField_subsingleton hL1).2
      let pt2 : L2 := Classical.choice (isSpecOfField_subsingleton hL2).2
      have hpt : j1 pt1 = i2 pt2 :=
        @Subsingleton.elim _ (isSpecOfField_subsingleton b.isSpecOfField).1 _ _
      obtain ⟨z, -, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := j1) (g := i2) pt1 pt2 hpt
      let P := Limits.pullback j1 i2
      let t : AlgebraicGeometry.Spec (P.residueField z) ⟶ L1 :=
        P.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
      let s : AlgebraicGeometry.Spec (P.residueField z) ⟶ L2 :=
        P.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
      have hcomp : t ≫ j1 = s ≫ i2 := by
        simp [t, s, Category.assoc, Limits.pullback.condition]
      refine ⟨AlgebraicGeometry.Spec (P.residueField z),
        ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, t ≫ i1, s ≫ j2, ?_⟩
      calc Y.map (t ≫ i1).op a.x
          = Y.map t.op (Y.map i1.op a.x) := by simp [op_comp, Functor.map_comp]
        _ = Y.map t.op (Y.map j1.op b.x) := by rw [e1]
        _ = Y.map (t ≫ j1).op b.x := by simp [op_comp, Functor.map_comp]
        _ = Y.map (s ≫ i2).op b.x := by rw [hcomp]
        _ = Y.map s.op (Y.map i2.op b.x) := by simp [op_comp, Functor.map_comp]
        _ = Y.map s.op (Y.map j2.op c.x) := by rw [e2]
        _ = Y.map (s ≫ j2).op c.x := by simp [op_comp, Functor.map_comp]
    have points_pullback_lift :
        ∀ {P A B C : SchemePresheaf.{u}} {p₁ : P ⟶ A} {p₂ : P ⟶ B} {a : A ⟶ C} {b : B ⟶ C},
          IsPullback p₁ p₂ a b → ∀ (x : Points A) (y : Points B),
          Points.map a x = Points.map b y →
          ∃ z : Points P, Points.map p₁ z = x ∧ Points.map p₂ z = y := by
      intro P A B C p₁ p₂ a b hPB x y hxy
      induction x using Points.ind with
      | _ x =>
        induction y using Points.ind with
        | _ y =>
          have hEq : Equivalence (fun u v : FieldPoint C =>
              ∃ (L : AlgebraicGeometry.Scheme.{u}) (_ : IsSpecOfField L)
                (i : L ⟶ u.S) (j : L ⟶ v.S),
                C.map i.op u.x = C.map j.op v.x) :=
            { refl := fun u => ⟨u.S, u.isSpecOfField, 𝟙 u.S, 𝟙 u.S, rfl⟩
              symm := fun ⟨L, hL, i, j, e⟩ => ⟨L, hL, j, i, e.symm⟩
              trans := fun h1 h2 => pointsRel_trans h1 h2 }
          obtain ⟨L, hL, i, j, he⟩ := hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq (by simpa only [Points.map_mk] using hxy))
          have hEqL : a.app (Opposite.op L) (A.map i.op x.x) =
              b.app (Opposite.op L) (B.map j.op y.x) := by
            rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
            exact he
          obtain ⟨z, hz₁, hz₂⟩ := ((Types.isPullback_iff _ _ _ _).1 (hPB.app (Opposite.op L))).2.2
            (A.map i.op x.x) (B.map j.op y.x) hEqL
          refine ⟨Points.mk ⟨L, hL, z⟩, ?_, ?_⟩
          · rw [Points.map_mk]
            exact Points.sound ⟨L, hL, 𝟙 L, i, by simpa using hz₁⟩
          · rw [Points.map_mk]
            exact Points.sound ⟨L, hL, 𝟙 L, j, by simpa using hz₂⟩
    have pullback_fst_isEtale :
        ∀ {P A B C : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
          {p₁ : P ⟶ A} {p₂ : P ⟶ B} {f : A ⟶ C} {q : B ⟶ C},
          IsPullback p₁.hom p₂.hom f.hom q.hom → IsEtaleSpaceHom q → IsEtaleSpaceHom p₁ := by
      intro P A B C p₁ p₂ f q hPB hq
      obtain ⟨_, _, hq⟩ := (isEtaleSpaceHom_iff _).1 hq
      rw [isEtaleSpaceHom_iff]
      refine ⟨fun T => isGroupoid _ T, fun T => isGroupoid _ T, ?_⟩
      intro T t
      let k := homOfStrongTrans t
      let tC : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace C) :=
        HodgeAtoms.Stack.ofPresheafHom (k ≫ f.hom)
      obtain ⟨R, hR⟩ := hq T tC
      obtain ⟨r, hr⟩ := R.exists_isPullback
      change IsPullback r R.toBase q.hom (k ≫ f.hom) at hr
      let l := hPB.lift (R.toBase ≫ k) r hr.w.symm
      have hLeft : IsPullback l R.toBase p₁.hom k :=
        IsPullback.of_right (h₁₂ := p₂.hom) (v₁₃ := q.hom) (h₂₂ := f.hom)
          (by rw [hPB.lift_snd]; exact hr) (hPB.lift_fst _ _ _) hPB.flip
      let m : StackInGroupoids.Hom (ofAlgSpace P) (ofAlgSpace A) :=
        HodgeAtoms.Stack.ofPresheafHom p₁.hom
      obtain ⟨R', e, he⟩ := exists_spaceRep_toBase_eq (m := m) (t := t) R.isAlgebraicSpace hLeft
      refine ⟨R', ?_⟩
      have transfer {P₁ P₂ : SchemePresheaf.{u}} (heq : P₁ = P₂) (q₀ : P₂ ⟶ yoneda.obj T) :
          HoldsViaSome @AlgebraicGeometry.Etale (eqToHom heq ≫ q₀) ↔
            HoldsViaSome @AlgebraicGeometry.Etale q₀ := by
        subst P₂
        simp
      rw [he]
      exact (transfer e _).mpr hR
    intro c₀ R hR c₁ f W s
    let Q : Presieve W := fun {W'} k =>
      IsEtaleSpaceHom k.φ ∧ liftSieve c₁ ((Sieve.generate R).pullback f) W s k
    have hQ : Q ∈ etalePrecoverage X'.toSchPseudofunctor W := by
      refine ⟨fun W' k hk => hk.1, fun w => ?_⟩
      obtain ⟨d, a, ha, y, hy⟩ := hR.2 (Points.map f.φ.hom (Points.map s.1.hom w))
      obtain ⟨d', p₁, p₂, hp_eq, ⟨_, hPB₁⟩⟩ :=
        underlyingPresheafOverlapPullback X.toSchPseudofunctor d c₁ c₀ a f
      obtain ⟨y', -, hy'₂⟩ := points_pullback_lift hPB₁ y (Points.map s.1.hom w) hy
      have hp₂Et : IsEtaleSpaceHom p₂.φ := pullback_fst_isEtale hPB₁.flip (hR.1 a ha)
      let P : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
        ⟨Limits.pullback s.1.hom p₂.φ.hom,
          isAlgebraicSpace_pullback s.1.hom p₂.φ.hom W.V.property d'.V.property c₁.V.property⟩
      let k₁ : P ⟶ W.V := ObjectProperty.homMk (Limits.pullback.fst s.1.hom p₂.φ.hom)
      let k₂ : P ⟶ d'.V := ObjectProperty.homMk (Limits.pullback.snd s.1.hom p₂.φ.hom)
      have hPB₂ : IsPullback k₁.hom k₂.hom s.1.hom p₂.φ.hom :=
        IsPullback.of_hasPullback s.1.hom p₂.φ.hom
      have hk₁Et : IsEtaleSpaceHom k₁ := pullback_fst_isEtale hPB₂ hp₂Et
      let W_b : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor :=
        ⟨P, Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom k₁.hom) W.v,
          compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hk₁Et) W.isEtale⟩
      let k : W_b ⟶ W := ⟨k₁, Iso.refl _⟩
      obtain ⟨z, hz₁, -⟩ := points_pullback_lift hPB₂ w y' hy'₂.symm
      have hcomm : k₂ ≫ p₂.φ = k₁ ≫ s.1 := by
        apply ObjectProperty.hom_ext
        exact hPB₂.w.symm
      let s' := (F.obj c₁).obj.map k.op s
      have hs'1 : s'.1 = k₁ ≫ s.1 := rfl
      have hlift_sec : ∃ t : (F.obj d').obj.obj (Opposite.op W_b),
          (F.map p₂).hom.app (Opposite.op W_b) t = s' := by
        let m₂ : (ofAlgSpace P).toSchPseudofunctor ⟶ (ofAlgSpace d'.V).toSchPseudofunctor :=
          HodgeAtoms.Stack.ofPresheafHom k₂.hom
        let mp : (ofAlgSpace d'.V).toSchPseudofunctor ⟶ (ofAlgSpace c₁.V).toSchPseudofunctor :=
          HodgeAtoms.Stack.ofPresheafHom p₂.φ.hom
        let θ₁ : m₂ ≫ d'.v ≅ m₂ ≫ (mp ≫ c₁.v) :=
          Bicategory.whiskerLeftIso m₂ p₂.iso
        let θ₂ : m₂ ≫ (mp ≫ c₁.v) ≅ (m₂ ≫ mp) ≫ c₁.v :=
          (Bicategory.associator m₂ mp c₁.v).symm
        let θ₃ : (m₂ ≫ mp) ≫ c₁.v ≅
            HodgeAtoms.Stack.ofPresheafHom (k₂ ≫ p₂.φ).hom ≫ c₁.v :=
          Bicategory.whiskerRightIso
            (show HodgeAtoms.Stack.ofPresheafHom (k₂.hom ≫ p₂.φ.hom) ≅
              HodgeAtoms.Stack.ofPresheafHom k₂.hom ≫ HodgeAtoms.Stack.ofPresheafHom p₂.φ.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} k₂.hom p₂.φ.hom).symm c₁.v
        let θ₄ : HodgeAtoms.Stack.ofPresheafHom (k₂ ≫ p₂.φ).hom ≫ c₁.v ≅
            HodgeAtoms.Stack.ofPresheafHom s'.1.hom ≫ c₁.v :=
          eqToIso (by rw [hs'1, hcomm])
        let θ : m₂ ≫ d'.v ≅ W_b.v ≫ g := θ₁ ≪≫ θ₂ ≪≫ θ₃ ≪≫ θ₄ ≪≫ s'.2
        refine ⟨⟨k₂, θ⟩, ?_⟩
        refine Sigma.ext hcomm ?_
        have hcomp_eq : ∀ (ψ' : P ⟶ c₁.V) (hψ : k₂ ≫ p₂.φ = ψ')
            (η' : HodgeAtoms.Stack.ofPresheafHom ψ'.hom ≫ c₁.v ≅ W_b.v ≫ g),
            let θ' : m₂ ≫ d'.v ≅ W_b.v ≫ g := θ₁ ≪≫ θ₂ ≪≫ θ₃ ≪≫
              (eqToIso (by rw [hψ]) :
                HodgeAtoms.Stack.ofPresheafHom (k₂ ≫ p₂.φ).hom ≫ c₁.v ≅
                  HodgeAtoms.Stack.ofPresheafHom ψ'.hom ≫ c₁.v) ≪≫ η'
            HEq (((F.map p₂).hom.app (Opposite.op W_b) ⟨k₂, θ'⟩).2) η' := by
          intro ψ' hψ η'
          subst hψ
          refine heq_of_eq ?_
          apply Iso.ext
          apply Pseudofunctor.StrongTrans.homCategory.ext
          intro T
          apply Cat.Hom₂.ext
          ext x
          have hα : (p₂.α T.as (k₂.hom.app T.as x.down.as)).hom =
              (p₂.iso.hom.as.app T).toNatTrans.app (ULift.up (Discrete.mk (k₂.hom.app T.as x.down.as))) :=
            congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk (k₂.hom.app T.as x.down.as))))
              (Pseudofunctor.StrongTrans.isoApp_hom p₂.iso T)
          have hθ₃ : ((θ₃.hom.as.app T).toNatTrans.app x) = 𝟙 _ := by
            have hdisc : (((CategoryTheory.Pseudofunctor.ofPresheafMapComp
                k₂.hom p₂.φ.hom).symm.hom.as.app T).toNatTrans.app x :
                (ULift.up (Discrete.mk (p₂.φ.hom.app T.as (k₂.hom.app T.as x.down.as)))) ⟶
                  (ULift.up (Discrete.mk (p₂.φ.hom.app T.as (k₂.hom.app T.as x.down.as))))) = 𝟙 _ :=
              rfl
            change (c₁.v.app T).toFunctor.map _ = 𝟙 _
            rw [hdisc]
            exact CategoryTheory.Functor.map_id _ _
          change (p₂.α T.as (k₂.hom.app T.as x.down.as)).inv ≫
              ((θ₁ ≪≫ θ₂ ≪≫ θ₃ ≪≫ eqToIso rfl ≪≫ η').hom.as.app T).toNatTrans.app x =
            (η'.hom.as.app T).toNatTrans.app x
          simp only [eqToIso_refl]
          erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
          rw [hθ₃]
          erw [Cat.associator_inv_app, Cat.whiskerLeft_app]
          change (p₂.α T.as (k₂.hom.app T.as x.down.as)).inv ≫
              ((p₂.iso.hom.as.app T).toNatTrans.app
                (ULift.up (Discrete.mk (k₂.hom.app T.as x.down.as))) ≫
                𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (η'.hom.as.app T).toNatTrans.app x) = _
          rw [← hα]
          erw [Category.id_comp, Category.id_comp, Category.id_comp, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
        exact hcomp_eq s'.1 hcomm s'.2
      obtain ⟨t, ht⟩ := hlift_sec
      refine ⟨W_b, k, ⟨hk₁Et, ⟨d', p₂, ?_, t, ht⟩⟩, ⟨z, hz₁⟩⟩
      exact ⟨d, p₁, a, ha, hp_eq⟩
    have hgen : Sieve.generate Q ∈ J W := Precoverage.generate_mem_toGrothendieck hQ
    refine J.superset_covering ?_ hgen
    rintro W' k ⟨W'', l, m, hm, rfl⟩
    exact (liftSieve c₁ ((Sieve.generate R).pullback f) W s).downward_closed hm.2 l
  have hle : etaleTopology X.toSchPseudofunctor ≤ K :=
    (Precoverage.toGrothendieck_le_iff_le_toPrecoverage).2 hBase
  have hLift : ∀ (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (s : (F.obj c).obj.obj (Opposite.op W)), liftSieve c S W s ∈ J W := by
    intro W s
    have hmem := hle c hS (𝟙 c) W s
    simpa [Sieve.pullback_id] using hmem
  constructor
  intro H u v huv
  apply Sheaf.hom_ext
  ext W s
  rcases W with ⟨W⟩
  have hsep := (CategoryTheory.isSheaf_iff_isSheaf_of_type J H.obj).1 H.property
  have hcov : liftSieve c S W s ∈ J W := hLift W s
  refine (hsep _ hcov).isSeparatedFor.ext fun W' k hk => ?_
  rcases hk with ⟨d, a, ha, t, ht⟩
  change (H.obj.map k.op) (u.hom.app (Opposite.op W) s) =
    (H.obj.map k.op) (v.hom.app (Opposite.op W) s)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← ht]
  have hfa : F.map a ≫ u = F.map a ≫ v := by
    have hi := congrArg (Sigma.ι (fun p : (S.arrows.uncurry : Type _) =>
      F.obj p.1.1) ⟨⟨d, a⟩, ha⟩ ≫ ·) huv
    simpa [F, ← Category.assoc] using hi
  have hfa' : (F.map a ≫ u).hom.app (Opposite.op W') = (F.map a ≫ v).hom.app (Opposite.op W') :=
    congrArg (fun m => m.hom.app (Opposite.op W')) hfa
  exact ConcreteCategory.congr_hom hfa' t

end HodgeAtoms.Stack

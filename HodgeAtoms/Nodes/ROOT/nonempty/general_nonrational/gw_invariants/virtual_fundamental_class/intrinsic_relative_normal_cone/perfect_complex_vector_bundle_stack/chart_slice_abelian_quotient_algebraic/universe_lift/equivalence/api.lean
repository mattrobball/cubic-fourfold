module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift
import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# The universe lift of quotient objects is an equivalence

The sections of a torsor under a universe-lifted abelian sheaf are empty or in bijection with the
sections of the original sheaf, so such a torsor is the universe lift of a torsor under the
original sheaf.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

/-- The universe lift of morphisms of torsors is injective. -/
theorem csaLiftTorsorFunctor_faithful {A : Sheaf J AddCommGrpCat.{0}} :
    (csaLiftTorsorFunctor (J := J) (A := A)).Faithful where
  map_injective {P Q f g} h := by
    apply Sheaf.Torsor.hom_ext
    apply (sheafCompose J uliftFunctor.{1, 0}).map_injective
    exact congrArg (fun k : csaLiftTorsor P ⟶ csaLiftTorsor Q => k.hom) h

/-- Every morphism between universe-lifted torsors is the universe lift of a morphism. -/
theorem csaLiftTorsorFunctor_full {A : Sheaf J AddCommGrpCat.{0}} :
    (csaLiftTorsorFunctor (J := J) (A := A)).Full where
  map_surjective {P Q} ψ := by
    let h : P.sheaf ⟶ Q.sheaf := (sheafCompose J uliftFunctor.{1, 0}).preimage ψ.hom
    have hh : (sheafCompose J uliftFunctor.{1, 0}).map h = ψ.hom :=
      (sheafCompose J uliftFunctor.{1, 0}).map_preimage ψ.hom
    have happ : ∀ (W : Cᵒᵖ) (p : P.sheaf.obj.obj W),
        ψ.hom.hom.app W (ULift.up p) = ULift.up (h.hom.app W p) := by
      intro W p
      rw [← hh]
      rfl
    refine ⟨⟨h, ?_⟩, Sheaf.Torsor.hom_ext hh⟩
    intro W g p
    let r : Q.sheaf.obj.obj W := (ψ.hom.hom.app W (ULift.up p)).down
    have hr : r = h.hom.app W p := congrArg ULift.down (happ W p)
    have h1 : ψ.hom.hom.app W (ULift.up
          (csaLiftGroupEquiv J A W ((csaLiftGroupEquiv J A W).symm g) • p)) =
        ULift.up (csaLiftGroupEquiv J A W ((csaLiftGroupEquiv J A W).symm g) •
          r) :=
      ψ.map_smul W ((csaLiftGroupEquiv J A W).symm g) (ULift.up p)
    rw [happ, hr, MulEquiv.apply_symm_apply] at h1
    exact ULift.up_injective h1

/-- The sections of a torsor under a universe-lifted abelian sheaf are small. -/
theorem csaLiftedTorsor_small {A : Sheaf J AddCommGrpCat.{0}}
    (Q : Sheaf.Torsor (csaLiftGroupSheaf J A)) (W : Cᵒᵖ) :
    Small.{0} (Q.sheaf.obj.obj W) := by
  haveI : Small.{0} ((csaLiftGroupSheaf J A).obj.obj W) :=
    ⟨_, ⟨(csaLiftGroupEquiv J A W).toEquiv⟩⟩
  rcases isEmpty_or_nonempty (Q.sheaf.obj.obj W) with h | ⟨⟨q⟩⟩
  · infer_instance
  · exact small_of_surjective (f := fun g : (csaLiftGroupSheaf J A).obj.obj W => g • q)
      (fun p => ⟨Q.sdiv p q, Q.sdiv_smul p q⟩)

/-- A torsor under a universe-lifted abelian sheaf, with a small model `G` of its sheaf of
sections, is the universe lift of a torsor under the original sheaf. -/
theorem csaLiftTorsor_exists_iso {A : Sheaf J AddCommGrpCat.{0}}
    (Q : Sheaf.Torsor (csaLiftGroupSheaf J A)) :
    ∃ P : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj A), Nonempty (csaLiftTorsor P ≅ Q) := by
  obtain ⟨G, ⟨e⟩⟩ :=
    (Sheaf.essImage_sheafCompose_uliftFunctor_iff.{0, 1} Q.sheaf).2 (csaLiftedTorsor_small Q)
  let a : ∀ W : Cᵒᵖ, G.obj.obj W → Q.sheaf.obj.obj W := fun W p => e.hom.hom.app W (ULift.up p)
  let b : ∀ W : Cᵒᵖ, Q.sheaf.obj.obj W → G.obj.obj W := fun W q => (e.inv.hom.app W q).down
  have hab : ∀ W q, a W (b W q) = q := fun W q =>
    congrArg (fun k : Q.sheaf ⟶ Q.sheaf => k.hom.app W q) e.inv_hom_id
  have hba : ∀ W p, b W (a W p) = p := fun W p =>
    congrArg ULift.down (congrArg (fun k : (sheafCompose J uliftFunctor.{1, 0}).obj G ⟶
      (sheafCompose J uliftFunctor.{1, 0}).obj G => k.hom.app W (ULift.up p)) e.hom_inv_id)
  have ha : ∀ {W W' : Cᵒᵖ} (f : W ⟶ W') (p : G.obj.obj W),
      a W' (G.obj.map f p) = Q.sheaf.obj.map f (a W p) := fun {W W'} f p =>
    congrArg (fun k => k (ULift.up p)) (e.hom.hom.naturality f)
  let φ := fun W : Cᵒᵖ => csaLiftGroupEquiv J A W
  have hφ : ∀ {W W' : Cᵒᵖ} (f : W ⟶ W') (g : ((abelianSheafToGrpSheaf J).obj A).obj.obj W),
      (φ W').symm (((abelianSheafToGrpSheaf J).obj A).obj.map f g) =
        (csaLiftGroupSheaf J A).obj.map f ((φ W).symm g) := by
    intro W W' f g
    rw [MulEquiv.symm_apply_eq]
    change _ = csaLiftGroupEquiv J A W' _
    rw [csaLiftGroupEquiv_natural f, MulEquiv.apply_symm_apply]
  let act : ∀ W : Cᵒᵖ, MulAction (((abelianSheafToGrpSheaf J).obj A).obj.obj W) (G.obj.obj W) :=
    fun W =>
      { smul := fun g p => b W ((φ W).symm g • a W p)
        one_smul := fun p => by
          change b W ((φ W).symm 1 • a W p) = p
          rw [map_one, one_smul, hba]
        mul_smul := fun g h p => by
          change b W ((φ W).symm (g * h) • a W p) =
            b W ((φ W).symm g • a W (b W ((φ W).symm h • a W p)))
          rw [hab, map_mul, mul_smul] }
  have hact : ∀ (W : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf J).obj A).obj.obj W) (p : G.obj.obj W),
      a W ((act W).toSMul.smul g p) = (φ W).symm g • a W p := fun W g p => hab W _
  have hainj : ∀ W, Function.Injective (a W) := fun W =>
    Function.LeftInverse.injective (g := b W) (hba W)
  let P : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj A) :=
    { sheaf := G
      mulAction := act
      map_smul := by
        intro W W' f g p
        apply hainj W'
        refine (ha f _).trans ?_
        refine (congrArg (Q.sheaf.obj.map f) (hact W g p)).trans ?_
        refine (Q.map_smul f _ _).trans ?_
        refine Eq.trans ?_ (hact W' _ _).symm
        rw [hφ f g, ha f p]
      coversTop := by
        intro X
        refine J.superset_covering ?_ (Q.coversTop X)
        intro Z f hf
        simp only [Sieve.mem_ofObjects_iff] at hf ⊢
        obtain ⟨⟨W, ⟨q⟩⟩, h⟩ := hf
        exact ⟨⟨W, ⟨b _ q⟩⟩, h⟩
      bijective := by
        intro W
        constructor
        · rintro ⟨g, x⟩ ⟨g', x'⟩ h
          have hx : x = x' := congrArg Prod.snd h
          subst hx
          have hq : (φ W).symm g • a W x = (φ W).symm g' • a W x :=
            (hact W g x).symm.trans ((congrArg (a W) (congrArg Prod.fst h)).trans (hact W g' x))
          exact Prod.ext ((φ W).symm.injective (Q.smul_left_injective (a W x) hq)) rfl
        · rintro ⟨y, x⟩
          refine ⟨(φ W (Q.sdiv (a W y) (a W x)), x), ?_⟩
          apply Prod.ext
          · apply hainj W
            refine (hact W _ x).trans ?_
            rw [MulEquiv.symm_apply_apply, Q.sdiv_smul]
          · rfl }
  refine ⟨P, ⟨Sheaf.Torsor.isoMk e ?_⟩⟩
  intro W g p
  refine (hact W (csaLiftGroupEquiv J A W g) p.down).trans ?_
  change (φ W).symm (φ W g) • _ = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- The universe lift of quotient objects is faithful. -/
theorem csaLiftQuotientFunctor_faithful {A B : Sheaf J AddCommGrpCat.{0}} {d : A ⟶ B} :
    (csaLiftQuotientFunctor (J := J) (d := d)).Faithful where
  map_injective {x y f g} h := by
    apply QuotientIso.ext
    apply Iso.ext
    apply csaLiftTorsorFunctor_faithful.map_injective
    exact congrArg (fun k : QuotientIso (csaLiftQuotientObject x) (csaLiftQuotientObject y) =>
      k.toIso.hom) h

/-- The universe lift of quotient objects is full. -/
theorem csaLiftQuotientFunctor_full {A B : Sheaf J AddCommGrpCat.{0}} {d : A ⟶ B} :
    (csaLiftQuotientFunctor (J := J) (d := d)).Full where
  map_surjective {x y} f := by
    haveI := csaLiftTorsorFunctor_faithful (J := J) (A := A)
    haveI := csaLiftTorsorFunctor_full (J := J) (A := A)
    let f' : QuotientIso (csaLiftQuotientObject x) (csaLiftQuotientObject y) := f
    let i : x.torsor ≅ y.torsor :=
      (csaLiftTorsorFunctor (J := J) (A := A)).preimageIso f'.toIso
    have hi : (csaLiftTorsorFunctor (J := J) (A := A)).map i.hom = f'.toIso.hom :=
      (csaLiftTorsorFunctor (J := J) (A := A)).map_preimage _
    refine ⟨(⟨i, ?_⟩ : QuotientIso x y), ?_⟩
    · intro W p
      have h1 := congrArg ULift.down (f'.compatible W (ULift.up p))
      rw [← hi] at h1
      exact h1
    · apply QuotientIso.ext
      apply Iso.ext
      exact hi

/-- Every quotient object of the universe-lifted sheaves is the universe lift of a quotient
object. -/
theorem csaLiftQuotientFunctor_essSurj {A B : Sheaf J AddCommGrpCat.{0}} {d : A ⟶ B} :
    (csaLiftQuotientFunctor (J := J) (d := d)).EssSurj where
  mem_essImage y := by
    obtain ⟨P, ⟨i⟩⟩ := csaLiftTorsor_exists_iso (A := A) y.torsor
    let x : QuotientObject J A B d :=
      { torsor := P
        toB := fun W p => (y.toB W (i.hom.hom.hom.app (op W) (ULift.up p))).down
        toB_natural := by
          intro X Y f p
          have h1 := congrArg ULift.down (y.toB_natural f (i.hom.hom.hom.app (op Y) (ULift.up p)))
          have h2 : i.hom.hom.hom.app (op X) (ULift.up (P.sheaf.obj.map f.op p)) =
              y.torsor.sheaf.obj.map f.op (i.hom.hom.hom.app (op Y) (ULift.up p)) :=
            congrArg (fun k => k (ULift.up p)) (i.hom.hom.hom.naturality f.op)
          rw [h2]
          exact h1
        equivariant := by
          intro X a p
          have h1 : i.hom.hom.hom.app (op X) (ULift.up
                (csaLiftGroupEquiv J A (op X) (abelianSheafToGrpSheafObjEquiv
                  ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A) (op X)
                  (Multiplicative.ofAdd (ULift.up a))) • p)) =
              abelianSheafToGrpSheafObjEquiv
                ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A) (op X)
                (Multiplicative.ofAdd (ULift.up a)) • i.hom.hom.hom.app (op X) (ULift.up p) :=
            i.hom.map_smul (op X) _ (ULift.up p)
          have h2 : csaLiftGroupEquiv J A (op X) (abelianSheafToGrpSheafObjEquiv
                ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A) (op X)
                (Multiplicative.ofAdd (ULift.up a))) =
              abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) :=
            csaLiftGroupEquiv_ofAdd (A := A) (op X) (ULift.up a)
          have h4 := congrArg (fun k : ((abelianSheafToGrpSheaf J).obj A).obj.obj (op X) =>
            (y.toB X (i.hom.hom.hom.app (op X) (ULift.up (k • p)))).down) h2
          have h3 := congrArg ULift.down (y.equivariant X (ULift.up a)
            (i.hom.hom.hom.app (op X) (ULift.up p)))
          have h5 := congrArg (fun q : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1}
              J).obj B).obj.obj (op X) =>
              ULift.down (q + y.toB X (i.hom.hom.hom.app (op X) (ULift.up p))))
            (csaUliftMap_app d (op X) (ULift.up a))
          exact h4.symm.trans ((congrArg (fun q => (y.toB X q).down) h1).trans (h3.trans h5)) }
    let k : csaLiftQuotientObject x ⟶ y :=
      (⟨i, fun W p => rfl⟩ : QuotientIso (csaLiftQuotientObject x) y)
    exact ⟨x, ⟨(Groupoid.isoEquivHom (csaLiftQuotientObject x) y).symm k⟩⟩

/-- The universe lift of quotient objects is an equivalence of categories. -/
theorem csaLiftQuotientFunctor_isEquivalence {A B : Sheaf J AddCommGrpCat.{0}} {d : A ⟶ B} :
    (csaLiftQuotientFunctor (J := J) (d := d)).IsEquivalence where
  faithful := csaLiftQuotientFunctor_faithful
  full := csaLiftQuotientFunctor_full
  essSurj := csaLiftQuotientFunctor_essSurj

end HodgeAtoms.Stack

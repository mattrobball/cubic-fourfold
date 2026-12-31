module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.slice_contracted_product_laws

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product_public.sliceMonoidalContractedProduct

/-!
# Inverses and strict commutativity in `[B/A](U)`

For the symmetric monoidal structure on the groupoid `[B/A](U)` given by the contracted product
(`sliceMonoidalContractedProduct`), every object `x = (P, f)` has an inverse: an object
`y = (Q, g)` with an isomorphism of sheaves of sets `e : P ≅ Q` transporting the action of `A`
along negation (`e (a • p) = (-a) • e p`) and carrying `f` to `-f`, and with `x ⊗ y` isomorphic to
the unit. Moreover the braiding of `x` with itself is the identity: `[B/A](U)` is a strictly
commutative Picard groupoid.

This restates, on TauCeti's torsors, the project's old `slice_picard_inverses_strict_commutativity`
(whose torsors were the project's own `SheafTorsor`, with sheaves in universe `max u v`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- Inversion and strict commutativity for specified contracted-product fibre data. -/
@[blueprint "slice_picard_inverses_strict_commutativity_of_laws"]
theorem slicePicardInversesStrictCommutativity_of_laws (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]
    (M : MonoidalCategory (sliceQuotientObjects J A B d U))
    (S : letI := M; SymmetricCategory (sliceQuotientObjects J A B d U))
    (μ : letI := M; ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμ : SliceContractedProductLaws J A B d U M S μ) :
    letI := M
    letI := S
    (∀ x : sliceQuotientObjects J A B d U,
      ∃ (y : sliceQuotientObjects J A B d U) (e : x.torsor.sheaf ≅ y.torsor.sheaf),
        (∀ (W : Over U) (a : (A.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W)),
          e.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) =
            abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-a)) •
              e.hom.hom.app (op W) p) ∧
        (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
          y.toB W (e.hom.hom.app (op W) p) = -x.toB W p) ∧
        Nonempty (x ⊗ y ≅ 𝟙_ (sliceQuotientObjects J A B d U))) ∧
    ∀ x : sliceQuotientObjects J A B d U, (β_ x x).hom = 𝟙 (x ⊗ x) := by
  let _ : MonoidalCategory (sliceQuotientObjects J A B d U) := M
  let _ : SymmetricCategory (sliceQuotientObjects J A B d U) := S
  have hnat := hμ.1.1
  have hbal := hμ.1.2.1
  have htoB := hμ.1.2.2.1
  have he := hμ.1.2.2.2.1
  have hassoc := hμ.1.2.2.2.2.1
  have hbraid := hμ.1.2.2.2.2.2
  have huniv := hμ.2.1
  refine ⟨?_, ?_⟩
  · intro x
    have hcomm : ∀ (X : (Over U)ᵒᵖ)
        (g h : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj X),
        g * h = h * g := by
      intro X g h
      obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) X).surjective g
      obtain ⟨b, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) X).surjective h
      rw [← map_mul, ← map_mul, mul_comm]
    let invHom : ∀ (X : (Over U)ᵒᵖ),
        ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj X →*
          ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj X :=
      fun X =>
        { toFun := fun g => g⁻¹
          map_one' := inv_one
          map_mul' := by
            intro g h
            exact (mul_inv_rev g h).trans (hcomm X _ _) }
    let Q : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)) :=
      { sheaf := x.torsor.sheaf
        mulAction := fun W => MulAction.compHom (x.torsor.sheaf.obj.obj W) (invHom W)
        map_smul := by
          intro X Y f g p
          show x.torsor.sheaf.obj.map f (g⁻¹ • p) =
            (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f g)⁻¹ •
              x.torsor.sheaf.obj.map f p
          rw [x.torsor.map_smul, map_inv]
        coversTop := x.torsor.coversTop
        bijective := by
          intro X
          change Function.Bijective fun x : ((abelianSheafToGrpSheaf (J.over U)).obj
              (A.over U)).obj.obj X × x.torsor.sheaf.obj.obj X ↦ (x.1⁻¹ • x.2, x.2)
          refine ⟨?_, ?_⟩
          · rintro ⟨g₁, p₁⟩ ⟨g₂, p₂⟩ h
            obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
            obtain rfl : p₁ = p₂ := h2
            have hg : g₁⁻¹ = g₂⁻¹ := x.torsor.smul_left_injective _ h1
            exact Prod.ext (inv_inj.1 hg) rfl
          · rintro ⟨q, p⟩
            obtain ⟨h, hh⟩ := MulAction.exists_smul_eq
              (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj X) p q
            exact ⟨⟨h⁻¹, p⟩, Prod.ext (by simp [hh]) rfl⟩ }
    let y : sliceQuotientObjects J A B d U :=
      { torsor := Q
        toB := fun W p => - x.toB W p
        toB_natural := by
          intro X Y f p
          show (B.over U).obj.map f.op (- x.toB Y p) =
            - x.toB X (x.torsor.sheaf.obj.map f.op p)
          rw [map_neg, x.toB_natural]
        equivariant := by
          intro W a p
          have hneg : ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W))
              (Multiplicative.ofAdd a))⁻¹ =
            abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-a)) := by
            simp
          have hinst : Q.mulAction (op W) =
              MulAction.compHom (x.torsor.sheaf.obj.obj (op W)) (invHom (op W)) := rfl
          rw [hinst, @MulAction.compHom_smul_def _ _ _ _ _ (x.torsor.mulAction (op W)) _ _ _]
          have hco : invHom (op W)
              (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a)) =
            ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a))⁻¹) := rfl
          rw [hco, hneg]
          have h1 := x.equivariant W (-a) (p : x.torsor.sheaf.obj.obj (op W))
          have h3 := congrArg Neg.neg h1
          have hd : (((J.overPullback AddCommGrpCat U).map d).hom.app (op W) (-a)) =
              - ((((J.overPullback AddCommGrpCat U).map d).hom.app (op W) a)) := map_neg _ _
          rw [h3, hd]
          abel }
    refine ⟨y, Iso.refl _, ?_, ?_, ?_⟩
    · intro W a p
      have hneg : ∀ (b : (A.over U).obj.obj (op W)),
          ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W))
            (Multiplicative.ofAdd b))⁻¹ =
          abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-b)) := by
        intro b
        simp
      have hinstW : Q.mulAction (op W) =
          MulAction.compHom (x.torsor.sheaf.obj.obj (op W)) (invHom (op W)) := rfl
      rw [hinstW, @MulAction.compHom_smul_def _ _ _ _ _ (x.torsor.mulAction (op W)) _ _ _]
      have hco : ∀ (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)),
          invHom (op W) g = g⁻¹ := fun g => rfl
      rw [hco, hneg, neg_neg]
      rfl
    · intro W p
      rfl
    · obtain ⟨e₀, -⟩ := he
      let νx : ∀ (W : Over U), x.torsor.sheaf.obj.obj (op W) →
          y.torsor.sheaf.obj.obj (op W) →
          ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W) :=
        fun W p q => Classical.choose
          (@MulAction.exists_smul_eq _ _ (x.torsor.mulAction (op W)).toSMul
            (x.torsor.isPretransitive (op W)) (q : x.torsor.sheaf.obj.obj (op W)) p)
      have hνnat : ∀ {W W' : Over U} (hW : W' ⟶ W)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))).sheaf.obj.map
              hW.op (νx W p q) =
            νx W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q) := by
        intro W W' hW p q
        have hTmap : ∀ (f : W' ⟶ W)
            (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)),
            (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
              (A.over U))).sheaf.obj.map f.op g =
            (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op) g :=
          fun f g => rfl
        have hQmap : ∀ (f : W' ⟶ W) (q : y.torsor.sheaf.obj.obj (op W)),
            y.torsor.sheaf.obj.map f.op q = x.torsor.sheaf.obj.map f.op q :=
          fun f q => rfl
        let qx : x.torsor.sheaf.obj.obj (op W) := q
        let qQx : x.torsor.sheaf.obj.obj (op W') := y.torsor.sheaf.obj.map hW.op q
        have hg := Classical.choose_spec (MulAction.exists_smul_eq
          (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W))
          qx p)
        have hg2 := Classical.choose_spec (MulAction.exists_smul_eq
          (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W'))
          qQx (x.torsor.sheaf.obj.map hW.op p))
        have h1 := x.torsor.map_smul hW.op (Classical.choose (MulAction.exists_smul_eq
          (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W))
          qx p))
          qx
        have h2 := congrArg (x.torsor.sheaf.obj.map hW.op) hg
        have hgoal : (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map hW.op)
              (νx W p q) =
            νx W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q) := by
          apply x.torsor.smul_left_injective qQx
          dsimp only
          exact (h1.symm.trans h2).trans hg2.symm
        simp only [hTmap]
        exact hgoal
      have hνbal : ∀ (W : Over U) (a : (A.over U).obj.obj (op W))
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          νx W ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a)) • p) q =
          νx W p ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a)) • q) := by
        intro W a p q
        let qx : x.torsor.sheaf.obj.obj (op W) := q
        have hinstW : Q.mulAction (op W) =
            MulAction.compHom (x.torsor.sheaf.obj.obj (op W)) (invHom (op W)) := rfl
        have hneg : ∀ (b : (A.over U).obj.obj (op W)),
            ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W))
              (Multiplicative.ofAdd b))⁻¹ =
            abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-b)) := by
          intro b
          simp
        have hsm : (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a)) • q =
            ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a))⁻¹) • qx := by
          rw [hinstW, @MulAction.compHom_smul_def _ _ _ _ _ (x.torsor.mulAction (op W)) _ _ _]
          have hco : ∀ (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)),
              invHom (op W) g = g⁻¹ := fun g => rfl
          rw [hco]
        have hspec1 := Classical.choose_spec
          (@MulAction.exists_smul_eq _ _ (x.torsor.mulAction (op W)).toSMul
            (x.torsor.isPretransitive (op W)) (q : x.torsor.sheaf.obj.obj (op W))
            ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a)) • p))
        have hspec2 := Classical.choose_spec
          (@MulAction.exists_smul_eq _ _ (x.torsor.mulAction (op W)).toSMul
            (x.torsor.isPretransitive (op W))
            (((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a)) • q) : x.torsor.sheaf.obj.obj (op W)) p)
        have hbase : (((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a)) • q) : x.torsor.sheaf.obj.obj (op W)) =
            ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a))⁻¹) • qx := hsm
        apply x.torsor.smul_left_injective
          (((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
            (Multiplicative.ofAdd a)) • q) : x.torsor.sheaf.obj.obj (op W))
        dsimp only
        rw [hbase]
        have hL : (Classical.choose
              (@MulAction.exists_smul_eq _ _ (x.torsor.mulAction (op W)).toSMul
                (x.torsor.isPretransitive (op W)) (q : x.torsor.sheaf.obj.obj (op W))
                ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
                  (Multiplicative.ofAdd a)) • p))) •
            (((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a))⁻¹) • qx) = p := by
          have hstep := congrArg (fun r : x.torsor.sheaf.obj.obj (op W) =>
            ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a))⁻¹) • r) hspec1
          rw [← mul_smul, ← mul_smul, inv_mul_cancel, one_smul] at hstep
          rw [← mul_smul, hcomm (op W) _ _]
          exact hstep
        have hR : (Classical.choose
              (@MulAction.exists_smul_eq _ _ (x.torsor.mulAction (op W)).toSMul
                (x.torsor.isPretransitive (op W))
                (((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
                  (Multiplicative.ofAdd a)) • q) : x.torsor.sheaf.obj.obj (op W)) p)) •
            (((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a))⁻¹) • qx) = p := by
          rw [hbase] at hspec2
          exact hspec2
        exact hL.trans hR.symm
      obtain ⟨φ, hφ, -⟩ := huniv x y
        (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))).sheaf
        (fun W p q => νx W p q)
        hνnat hνbal
      have hνeq : ∀ (W : Over U)
          (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W))
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          νx W (g • p) q = g * νx W p q := by
        intro W g p q
        let qx : x.torsor.sheaf.obj.obj (op W) := q
        have hspec1 := Classical.choose_spec
          (@MulAction.exists_smul_eq _ _ (x.torsor.mulAction (op W)).toSMul
            (x.torsor.isPretransitive (op W)) qx (g • p))
        have hspecν := Classical.choose_spec
          (@MulAction.exists_smul_eq _ _ (x.torsor.mulAction (op W)).toSMul
            (x.torsor.isPretransitive (op W)) qx p)
        have hR : (g * Classical.choose
              (@MulAction.exists_smul_eq _ _ (x.torsor.mulAction (op W)).toSMul
                (x.torsor.isPretransitive (op W)) qx p)) •
            qx = g • p := by
          rw [mul_smul]
          exact congrArg (fun r : x.torsor.sheaf.obj.obj (op W) => g • r) hspecν
        exact x.torsor.smul_left_injective qx
          (hspec1.trans hR.symm)
      have hφeq : ∀ (X : (Over U)ᵒᵖ)
          (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj X)
          (r : (x ⊗ y).torsor.sheaf.obj.obj X),
          φ.hom.app X (g • r) = g • φ.hom.app X r := by
        intro X g r
        have hTmap : ∀ (f : X.unop ⟶ X.unop)
            (h : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj X),
            (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
              (A.over U))).sheaf.obj.map f.op h =
            (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op) h := fun f h => rfl
        let hSieve : Sieve X.unop :=
          Sieve.ofObjects (fun U : {U : Over U // Nonempty
            (x.torsor.sheaf.obj.obj (op U))} ↦ U.val) X.unop ⊓
          Sieve.ofObjects (fun U : {U : Over U // Nonempty
            (y.torsor.sheaf.obj.obj (op U))} ↦ U.val) X.unop
        have hS : hSieve ∈ (J.over U) X.unop :=
          (J.over U).intersection_covering (x.torsor.coversTop X.unop)
            (y.torsor.coversTop X.unop)
        have hsep :=
          (((Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
            (A.over U))).sheaf).property.isSeparated)
        have hsepS := @hsep X.unop hSieve hS
        exact hsepS (φ.hom.app X (g • r)) (g • φ.hom.app X r) (by
          intro V f hf
          obtain ⟨hP, hQ⟩ := hf
          obtain ⟨iP, ⟨hPmap⟩⟩ := (Sieve.mem_ofObjects_iff _ f).1 hP
          obtain ⟨p_i⟩ := iP.property
          obtain ⟨iQ, ⟨hQmap⟩⟩ := (Sieve.mem_ofObjects_iff _ f).1 hQ
          obtain ⟨q_i⟩ := iQ.property
          let p := x.torsor.sheaf.obj.map hPmap.op p_i
          let q := y.torsor.sheaf.obj.map hQmap.op q_i
          let rV := (x ⊗ y).torsor.sheaf.obj.map f.op r
          obtain ⟨⟨h, s₀⟩, hs⟩ := ((x ⊗ y).torsor.bijective (op V)).surjective
            (rV, μ x y V p q)
          have hhs : h • μ x y V p q = rV := by
            have := congrArg Prod.fst hs
            obtain rfl : s₀ = μ x y V p q := congrArg Prod.snd hs
            exact this
          obtain rfl : s₀ = μ x y V p q := congrArg Prod.snd hs
          obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op V)).surjective h
          have hb : (abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
              (Multiplicative.ofAdd m.toAdd)) = h := by
            rw [← hm]
            simp
          subst hb
          have hrV : rV = μ x y V
              ((abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
                (Multiplicative.ofAdd m.toAdd)) • p)
              q := by
            rw [← hhs]
            exact (hbal x y V m.toAdd p q).1.symm
          have hrV' : (x ⊗ y).torsor.sheaf.obj.map f.op r = μ x y V
              ((abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
                (Multiplicative.ofAdd m.toAdd)) • p)
              q := hrV
          have hTmap : ∀ (h : ((abelianSheafToGrpSheaf (J.over U)).obj
                (A.over U)).obj.obj X),
              (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
                (A.over U))).sheaf.obj.map f.op h =
              (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op) h :=
            fun h => rfl
          have hL : (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
                (A.over U))).sheaf.obj.map f.op (φ.hom.app X (g • r)) =
                νx V ((((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g) •
                  ((abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
                    (Multiplicative.ofAdd m.toAdd)) • p)) q := by
            have h1 : (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
                  (A.over U))).sheaf.obj.map f.op (φ.hom.app X (g • r)) =
                φ.hom.app (op V) ((x ⊗ y).torsor.sheaf.obj.map f.op (g • r)) :=
              (NatTrans.naturality_apply φ.hom f.op (g • r)).symm
            rw [h1]
            have h2 : (x ⊗ y).torsor.sheaf.obj.map f.op (g • r) =
                (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g) •
                  ((x ⊗ y).torsor.sheaf.obj.map f.op r) :=
              (x ⊗ y).torsor.map_smul f.op g r
            rw [h2, hrV']
            have h3 : (φ.hom.app (op V)
                  ((((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g) •
                    μ x y V (((abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
                      (Multiplicative.ofAdd m.toAdd)) • p)) q)) =
                φ.hom.app (op V) (μ x y V
                  ((((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g) •
                    ((abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
                      (Multiplicative.ofAdd m.toAdd)) • p)) q) := by
              obtain ⟨n, hn⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op V)).surjective
                (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g)
              have hn' : (abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
                (Multiplicative.ofAdd n.toAdd)) =
                (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g) := by
                rw [← hn]
                simp
              rw [← hn']
              exact congrArg _ (hbal x y V n.toAdd _ q).1.symm
            rw [h3]
            exact hφ V _ q
          have hR : (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
                (A.over U))).sheaf.obj.map f.op (g • φ.hom.app X r) =
              (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g) •
                νx V (((abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
                  (Multiplicative.ofAdd m.toAdd)) • p)) q := by
            have h1 : (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
                  (A.over U))).sheaf.obj.map f.op (g • φ.hom.app X r) =
                (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g) •
                  ((Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
                    (A.over U))).sheaf.obj.map f.op (φ.hom.app X r)) :=
              (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
                (A.over U))).map_smul f.op g (φ.hom.app X r)
            rw [h1]
            have h2 : (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
                  (A.over U))).sheaf.obj.map f.op (φ.hom.app X r) =
                φ.hom.app (op V) ((x ⊗ y).torsor.sheaf.obj.map f.op r) :=
              (NatTrans.naturality_apply φ.hom f.op r).symm
            rw [h2, hrV']
            exact congrArg _ (hφ V _ q)
          have hbridge : νx V ((((abelianSheafToGrpSheaf (J.over U)).obj
                  (A.over U)).obj.map f.op g) •
                ((abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
                  (Multiplicative.ofAdd m.toAdd)) • p)) q =
              (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g) •
                νx V (((abelianSheafToGrpSheafObjEquiv (A.over U) (op V)
                  (Multiplicative.ofAdd m.toAdd)) • p)) q :=
            hνeq V (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f.op g) _ q
          exact hL.trans (hbridge.trans hR.symm))
      let φt : (x ⊗ y).torsor ⟶ (𝟙_ (sliceQuotientObjects J A B d U)).torsor :=
        { hom := φ ≫ e₀.iso.hom.hom
          map_smul := by
            intro X g r
            show e₀.iso.hom.hom.hom.app X (φ.hom.app X (g • r)) =
              g • e₀.iso.hom.hom.hom.app X (φ.hom.app X r)
            exact (congrArg _ (hφeq X g r)).trans (e₀.iso.hom.map_smul X g _) }
      have hν2nat : ∀ {W W' : Over U} (hW : W' ⟶ W)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          ((sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj
              (B.over U)).obj.map hW.op (x.toB W p + y.toB W q) =
            x.toB W' (x.torsor.sheaf.obj.map hW.op p) +
              y.toB W' (y.torsor.sheaf.obj.map hW.op q) := by
        intro W W' hW p q
        have hBmap : ((sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj
              (B.over U)).obj.map hW.op (x.toB W p + y.toB W q) =
            ((B.over U).obj.map hW.op) (x.toB W p + y.toB W q) := rfl
        rw [hBmap, map_add, x.toB_natural, y.toB_natural]
      have hν2bal : ∀ (W : Over U) (a : (A.over U).obj.obj (op W))
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          x.toB W ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a)) • p) + y.toB W q =
            x.toB W p + y.toB W ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a)) • q) := by
        intro W a p q
        let qx : x.torsor.sheaf.obj.obj (op W) := q
        have hneg : ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W))
            (Multiplicative.ofAdd a))⁻¹ =
          abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-a)) := by
          simp
        have hinstW : Q.mulAction (op W) =
            MulAction.compHom (x.torsor.sheaf.obj.obj (op W)) (invHom (op W)) := rfl
        have hsm : (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a)) • q =
            ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a))⁻¹) • qx := by
          rw [hinstW, @MulAction.compHom_smul_def _ _ _ _ _ (x.torsor.mulAction (op W)) _ _ _]
          have hco : ∀ (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)),
              invHom (op W) g = g⁻¹ := fun g => rfl
          rw [hco]
        have hyB : ∀ (t : y.torsor.sheaf.obj.obj (op W)),
            y.toB W t = - x.toB W (t : x.torsor.sheaf.obj.obj (op W)) :=
          fun t => rfl
        rw [hyB, hyB, hsm, hneg, x.equivariant, x.equivariant]
        have hd : (((J.overPullback AddCommGrpCat U).map d).hom.app (op W) (-a)) =
            - ((((J.overPullback AddCommGrpCat U).map d).hom.app (op W) a)) := map_neg _ _
        rw [hd]
        abel
      let ψ₁ : (x ⊗ y).torsor.sheaf ⟶
          (sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj (B.over U) :=
        ObjectProperty.homMk
          { app := fun X => TypeCat.ofHom ((x ⊗ y).toB X.unop)
            naturality := by
              intro X Y f
              ext p
              exact ((x ⊗ y).toB_natural f.unop p).symm }
      let ψ₂ : (x ⊗ y).torsor.sheaf ⟶
          (sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj (B.over U) :=
        φt.hom ≫
          ObjectProperty.homMk
            { app := fun X => TypeCat.ofHom ((𝟙_ (sliceQuotientObjects J A B d U)).toB X.unop)
              naturality := by
                intro X Y f
                ext p
                exact ((𝟙_ (sliceQuotientObjects J A B d U)).toB_natural f.unop p).symm }
      have hcomp : ∀ (W : Over U) (r : (x ⊗ y).torsor.sheaf.obj.obj (op W)),
          (𝟙_ (sliceQuotientObjects J A B d U)).toB W
            (φt.hom.hom.app (op W) r) = (x ⊗ y).toB W r := by
        obtain ⟨η, hη, huniq⟩ := huniv x y
          ((sheafCompose (J.over U) (forget AddCommGrpCat.{w})).obj (B.over U))
          (fun W p q => x.toB W p + y.toB W q) hν2nat hν2bal
        have hψ₁ : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
            (q : y.torsor.sheaf.obj.obj (op W)),
            ψ₁.hom.app (op W) (μ x y W p q) = x.toB W p + y.toB W q :=
          fun W p q => htoB x y W p q
        have hψ₂ : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
            (q : y.torsor.sheaf.obj.obj (op W)),
            ψ₂.hom.app (op W) (μ x y W p q) = x.toB W p + y.toB W q := by
          intro W p q
          have hφ'' : φ.hom.app (op W) (μ x y W p q) = νx W p q := hφ W p q
          have hspec := Classical.choose_spec
            (@MulAction.exists_smul_eq _ _ (x.torsor.mulAction (op W)).toSMul
              (x.torsor.isPretransitive (op W)) (q : x.torsor.sheaf.obj.obj (op W)) p)
          have ey : (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd
                ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm
                  (νx W p q)).toAdd)) = νx W p q := by
            simp
          show (𝟙_ (sliceQuotientObjects J A B d U)).toB W
              (e₀.iso.hom.hom.hom.app (op W) (φ.hom.app (op W) (μ x y W p q))) =
            x.toB W p + y.toB W q
          rw [hφ'', ← ey, e₀.toB_eq _ _]
          have h0 : ((B.over U).obj.map (Over.homMk W.hom (by simp)).op)
                (0 : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) = 0 := map_zero _
          rw [h0, add_zero]
          have h1 : x.toB W p =
              (((J.overPullback AddCommGrpCat U).map d).hom.app (op W)
                ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm
                  (νx W p q)).toAdd) + x.toB W q := by
            let qx : x.torsor.sheaf.obj.obj (op W) := q
            have h2 := congrArg (fun r : ((abelianSheafToGrpSheaf (J.over U)).obj
                (A.over U)).obj.obj (op W) =>
              x.toB W (r • qx)) ey
            have h3 := congrArg (x.toB W) hspec
            rw [← h2] at h3
            rw [x.equivariant] at h3
            exact h3.symm
          have hyB : y.toB W q = - x.toB W (q : x.torsor.sheaf.obj.obj (op W)) := rfl
          rw [h1, hyB]
          abel
        have hΨ : ψ₁ = ψ₂ := by
          have e1 := huniq _ hψ₁
          have e2 := huniq _ hψ₂
          exact e1.trans e2.symm
        intro W r
        have h := congrArg (fun ψ => ψ.hom.app (op W) r) hΨ
        exact h.symm
      exact ⟨asIso ⟨asIso φt, hcomp⟩⟩
  · intro x
    have hsymm : ∀ (W : Over U) (p q : x.torsor.sheaf.obj.obj (op W)),
        μ x x W q p = μ x x W p q := by
      intro W p q
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
        (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj (op W)) p q
      set a := ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm g).toAdd with ha
      have hga : abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) = g := by
        simp only [ha]
        simp
      have h1 := (hbal x x W a p p).1
      have h2 := (hbal x x W a p p).2
      rw [hga] at h1 h2
      have heq : μ x x W (g • p) p = μ x x W p (g • p) := h1.trans h2.symm
      rw [hg] at heq
      exact heq
    have hnat' : ∀ {W W' : Over U} (hW : W' ⟶ W)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : x.torsor.sheaf.obj.obj (op W)),
        (x ⊗ x).torsor.sheaf.obj.map hW.op (μ x x W p q) =
          μ x x W' (x.torsor.sheaf.obj.map hW.op p) (x.torsor.sheaf.obj.map hW.op q) :=
      fun hW p q => hnat x x hW p q
    have hbal' : ∀ (W : Over U) (a : (A.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : x.torsor.sheaf.obj.obj (op W)),
        μ x x W ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)) (Multiplicative.ofAdd a) • p) q =
          μ x x W p ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)) (Multiplicative.ofAdd a) • q) := by
      intro W a p q
      exact ((hbal x x W a p q).1).trans ((hbal x x W a p q).2).symm
    obtain ⟨φ₀, hφ₀, huniq⟩ := huniv x x (x ⊗ x).torsor.sheaf
      (fun W p q => μ x x W p q) hnat' hbal'
    have hb_eq : (β_ x x).hom.toIso.hom.hom =
        (𝟙 (x ⊗ x) : x ⊗ x ⟶ x ⊗ x).toIso.hom.hom := by
      have h1 : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
          (q : x.torsor.sheaf.obj.obj (op W)),
          (β_ x x).hom.toIso.hom.hom.hom.app (op W) (μ x x W p q) =
            μ x x W p q := by
        intro W p q
        have hb : (β_ x x).hom.toIso.hom.hom.hom.app (op W) (μ x x W p q) =
            μ x x W q p := hbraid x x W p q
        exact hb.trans (hsymm W p q)
      have h2 : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
          (q : x.torsor.sheaf.obj.obj (op W)),
          ((𝟙 (x ⊗ x) : x ⊗ x ⟶ x ⊗ x).toIso.hom.hom.hom.app (op W)) (μ x x W p q) =
            μ x x W p q := fun W p q => rfl
      have e1 := huniq _ h1
      have e2 := huniq _ h2
      exact e1.trans e2.symm ▸ rfl
    apply QuotientIso.ext
    apply Iso.ext
    exact Sheaf.Torsor.hom_ext hb_eq


/-- For the monoidal and symmetric structures chosen from the witnesses of
`sliceMonoidalContractedProduct`, every object `x` has an inverse object `y` with an isomorphism of
the underlying sheaves transporting the `A`-action along negation and the map to `B` to its
negative, and `x ⊗ y` is isomorphic to the unit. Moreover the braiding of `x` with itself is the
identity of `x ⊗ x`. -/
@[blueprint "def.stack_layer.users.normal_cone.slice_picard_inverses_strict_commutativity"]
theorem slicePicardInversesStrictCommutativity (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)] :
    let h := sliceMonoidalContractedProduct J A B d U
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) := Classical.choose h
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      Classical.choose (Classical.choose_spec h)
    (∀ x : sliceQuotientObjects J A B d U,
      ∃ (y : sliceQuotientObjects J A B d U) (e : x.torsor.sheaf ≅ y.torsor.sheaf),
        (∀ (W : Over U) (a : (A.over U).obj.obj (op W)) (p : x.torsor.sheaf.obj.obj (op W)),
          e.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) =
            abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd (-a)) •
              e.hom.hom.app (op W) p) ∧
        (∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
          y.toB W (e.hom.hom.app (op W) p) = -x.toB W p) ∧
        Nonempty (x ⊗ y ≅ 𝟙_ (sliceQuotientObjects J A B d U))) ∧
    ∀ x : sliceQuotientObjects J A B d U, (β_ x x).hom = 𝟙 (x ⊗ x) := by
  let h := sliceMonoidalContractedProduct J A B d U
  let data := Classical.choose_spec h
  let sectionData := Classical.choose_spec data
  exact slicePicardInversesStrictCommutativity_of_laws J A B d U
    (Classical.choose h) (Classical.choose data) (Classical.choose sectionData)
    (Classical.choose_spec sectionData)

end HodgeAtoms.Stack

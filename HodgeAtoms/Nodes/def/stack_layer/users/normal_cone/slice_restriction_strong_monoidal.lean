module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.slice_contracted_product_laws

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product_public.sliceMonoidalContractedProduct

/-!
# Restriction between fibres of `[B/A]` is strong monoidal

For a morphism `g : V ⟶ U` of the site, the restriction functor
`g^* : [B/A](U) ⥤ [B/A](V)` (`QuotientObject.pullbackFunctor`) has a strong monoidal structure for
the contracted-product structures of `sliceMonoidalContractedProduct` on both fibres, whose tensor
comparison `g^* x ⊗ g^* y ≅ g^* (x ⊗ y)` sends the local class `[p, q]` over `V` to the local class
`[p, q]` over `U` (restricting the contracted product section).

This restates, on TauCeti's torsors, the project's old `slice_restriction_strong_monoidal` (whose
torsors were the project's own `SheafTorsor`, with sheaves in universe `max u v`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The restriction construction applies to any specified fibre data satisfying
the contracted-product laws. -/
@[blueprint "slice_restriction_strong_monoidal_of_laws"]
theorem sliceRestrictionStrongMonoidal_of_laws {U V : C} (g : V ⟶ U)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]
    [HasWeakSheafify (J.over V) (Type w)] [(J.over V).WEqualsLocallyBijective (Type w)]
    (MU : MonoidalCategory (sliceQuotientObjects J A B d U))
    (SU : letI := MU; SymmetricCategory (sliceQuotientObjects J A B d U))
    (μU : letI := MU; ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμU : SliceContractedProductLaws J A B d U MU SU μU)
    (MV : MonoidalCategory (sliceQuotientObjects J A B d V))
    (SV : letI := MV; SymmetricCategory (sliceQuotientObjects J A B d V))
    (μV : letI := MV; ∀ (x y : sliceQuotientObjects J A B d V) (W : Over V),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W))
    (hμV : SliceContractedProductLaws J A B d V MV SV μV) :
    letI := MU
    letI := MV
    let F := QuotientObject.pullbackFunctor J A B d g
    ∃ hF : Functor.Monoidal F,
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (letI := hF;
          (Functor.Monoidal.μIso F x y).hom.toIso.hom.hom.hom.app (op W)
            (μV (F.obj x) (F.obj y) W p q)) =
          μU x y ((Over.map g).obj W) p q := by
  let _ : MonoidalCategory (sliceQuotientObjects J A B d U) := MU
  let _ : MonoidalCategory (sliceQuotientObjects J A B d V) := MV
  let F := QuotientObject.pullbackFunctor J A B d g
  -- Where both factors have sections, transitivity makes every tensor section a class.
  have local_ext (x y : sliceQuotientObjects J A B d V)
      (T : Sheaf (J.over V) (Type w)) (W : Over V)
      (r : (x ⊗ y).torsor.sheaf.obj.obj (op W)) (a b : T.obj.obj (op W))
      (h : ∀ (Z : Over V) (f : Z ⟶ W) (p : x.torsor.sheaf.obj.obj (op Z))
        (q : y.torsor.sheaf.obj.obj (op Z)),
        (x ⊗ y).torsor.sheaf.obj.map f.op r = μV x y Z p q →
        T.obj.map f.op a = T.obj.map f.op b) : a = b := by
    have hS := (J.over V).intersection_covering (x.torsor.coversTop W) (y.torsor.coversTop W)
    apply (T.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z f ⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩
    let p' := x.torsor.sheaf.obj.map i.op p
    let q' := y.torsor.sheaf.obj.map j.op q
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.obj (op Z))
      (μV x y Z p' q') ((x ⊗ y).torsor.sheaf.obj.map f.op r)
    obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over V) (op Z)).surjective k
    exact h Z f (_ • p') q' (hk.symm.trans (hμV.1.2.1 x y Z c.toAdd p' q').1.symm)
  -- The restricted tensor already has a balanced pairing, so the universal property
  -- over V supplies the comparison on underlying sheaves.
  have comparison (x y : sliceQuotientObjects J A B d U) :
      ∃ e : F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y),
        ∀ (W : Over V)
          (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
          (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
          e.hom.toIso.hom.hom.hom.app (op W) (μV (F.obj x) (F.obj y) W p q) =
            μU x y ((Over.map g).obj W) p q := by
    let ν (W : Over V) (p : (F.obj x).torsor.sheaf.obj.obj (op W))
        (q : (F.obj y).torsor.sheaf.obj.obj (op W)) :
        (F.obj (x ⊗ y)).torsor.sheaf.obj.obj (op W) :=
      μU x y ((Over.map g).obj W) p q
    obtain ⟨φ, hφ, _⟩ := hμV.2.1 (F.obj x) (F.obj y) (F.obj (x ⊗ y)).torsor.sheaf ν
      (fun f p q => hμU.1.1 x y ((Over.map g).map f) p q) (by
        intro W a p q
        let W' := (Over.map g).obj W
        have h := hμU.1.2.1 x y W' a p q
        exact (congrArg (fun r => μU x y W' r q)
          (Torsor.pullback_smul J A g x.torsor W a p)).trans
            (h.1.trans (h.2.symm.trans (congrArg (μU x y W' p)
              (Torsor.pullback_smul J A g y.torsor W a q).symm))))
    have equivariant (W : (Over V)ᵒᵖ)
        (a : ((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.obj W)
        (r : (F.obj x ⊗ F.obj y).torsor.sheaf.obj.obj W) :
        φ.hom.app W (a • r) = a • φ.hom.app W r := by
      apply local_ext (F.obj x) (F.obj y) (F.obj (x ⊗ y)).torsor.sheaf W.unop r
      intro Z f p q hpq
      rw [← φ.hom.naturality_apply, (F.obj x ⊗ F.obj y).torsor.map_smul, hpq,
        (F.obj (x ⊗ y)).torsor.map_smul, ← φ.hom.naturality_apply, hpq]
      obtain ⟨c, hc⟩ := (abelianSheafToGrpSheafObjEquiv (A.over V) (op Z)).surjective
        (((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.map f.op a)
      have he := (hμV.1.2.1 (F.obj x) (F.obj y) Z c.toAdd p q).1
      change μV (F.obj x) (F.obj y) Z
        (abelianSheafToGrpSheafObjEquiv (A.over V) (op Z) c • p) q =
          abelianSheafToGrpSheafObjEquiv (A.over V) (op Z) c • μV (F.obj x) (F.obj y) Z p q at he
      rw [← hc, ← he, hφ, hφ]
      let Z' := (Over.map g).obj Z
      exact (congrArg (fun r => μU x y Z' r q)
        (Torsor.pullback_smul J A g x.torsor Z c.toAdd p)).trans
          ((hμU.1.2.1 x y Z' c.toAdd p q).1.trans
            (Torsor.pullback_smul J A g (x ⊗ y).torsor Z c.toAdd (ν Z p q)).symm)
    have compatible (W : Over V) (r : (F.obj x ⊗ F.obj y).torsor.sheaf.obj.obj (op W)) :
        (F.obj (x ⊗ y)).toB W (φ.hom.app (op W) r) = (F.obj x ⊗ F.obj y).toB W r := by
      apply local_ext (F.obj x) (F.obj y)
        ((sheafCompose (J.over V) (forget AddCommGrpCat.{w})).obj (B.over V)) W r
      intro Z f p q hpq
      change (B.over V).obj.map f.op _ = (B.over V).obj.map f.op _
      rw [(F.obj (x ⊗ y)).toB_natural, (F.obj x ⊗ F.obj y).toB_natural,
        ← φ.hom.naturality_apply, hpq, hφ]
      exact (hμU.1.2.2.1 x y ((Over.map g).obj Z) p q).trans
        (hμV.1.2.2.1 (F.obj x) (F.obj y) Z p q).symm
    let f : F.obj x ⊗ F.obj y ⟶ F.obj (x ⊗ y) := ⟨asIso ⟨φ, equivariant⟩, compatible⟩
    exact ⟨asIso f, hφ⟩
  -- The unit comparison sends the section corresponding to zero to its restricted section.
  obtain ⟨eU, unitalU⟩ := hμU.1.2.2.2.1
  obtain ⟨eV, unitalV⟩ := hμV.1.2.2.2.1
  let I_U : sliceQuotientObjects J A B d U := 𝟙_ _
  let I_V : sliceQuotientObjects J A B d V := 𝟙_ _
  let uU (W : Over U) := eU.iso.hom.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
  let uV (W : Over V) := eV.iso.hom.hom.hom.app (op W)
    (abelianSheafToGrpSheafObjEquiv (A.over V) (op W) (Multiplicative.ofAdd 0))
  let sectionU : (F.obj I_U).torsor.sheaf.obj.sections :=
    ⟨fun W => uU ((Over.map g).obj W.unop), by
      intro W Z f
      let f' := ((Over.map g).map f.unop).op
      have h := (eU.iso.hom.hom.hom.naturality_apply f'
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op ((Over.map g).obj W.unop))
          (Multiplicative.ofAdd 0))).symm
      change _ = eU.iso.hom.hom.hom.app _ (((abelianSheafToGrpSheaf (J.over U)).obj
        (A.over U)).obj.map f' _) at h
      change I_U.torsor.sheaf.obj.map f' (uU ((Over.map g).obj W.unop)) =
        uU ((Over.map g).obj Z.unop)
      simpa only [uU, ofAdd_zero, map_one] using h⟩
  let lift := (Sheaf.Torsor.trivialHomEquiv (F.obj I_U).torsor).symm sectionU
  let unitHom : I_V.torsor ⟶ (F.obj I_U).torsor := eV.iso.inv ≫ lift
  have unitHom_formula (W : Over V) :
      unitHom.hom.hom.app (op W) (uV W) = uU ((Over.map g).obj W) := by
    let a := abelianSheafToGrpSheafObjEquiv (A.over V) (op W) (Multiplicative.ofAdd 0)
    have hi := congrArg
      (fun k : Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)) ⟶
        Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)) =>
        k.hom.hom.app (op W) a) eV.iso.hom_inv_id
    change eV.iso.inv.hom.hom.app (op W) (uV W) = a at hi
    change lift.hom.hom.app (op W) (eV.iso.inv.hom.hom.app (op W) (uV W)) = _
    have ha : a = 1 := by simp only [a, ofAdd_zero, map_one]
    rw [hi, ha, Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app, one_smul]
  have unit_compatible (W : Over V) (p : I_V.torsor.sheaf.obj.obj (op W)) :
      (F.obj I_U).toB W (unitHom.hom.hom.app (op W) p) = I_V.toB W p := by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.obj (op W)) (uV W) p
    obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over V) (op W)).surjective a
    rw [← ha, unitHom.map_smul, unitHom_formula]
    calc
      _ = ((J.overPullback AddCommGrpCat V).map d).hom.app (op W) c.toAdd +
          (F.obj I_U).toB W (uU ((Over.map g).obj W)) :=
        (F.obj I_U).equivariant W c.toAdd _
      _ = ((J.overPullback AddCommGrpCat V).map d).hom.app (op W) c.toAdd + I_V.toB W (uV W) := by
        congr 1
        change I_U.toB ((Over.map g).obj W) (uU ((Over.map g).obj W)) = I_V.toB W (uV W)
        dsimp only [uU, uV]
        rw [eU.toB_eq, eV.toB_eq]
        simp only [map_zero, add_zero]
        rfl
      _ = _ := (I_V.equivariant W c.toAdd (uV W)).symm
  let ε : I_V ≅ F.obj I_U := asIso (show I_V ⟶ F.obj I_U from
    ⟨asIso unitHom, unit_compatible⟩)
  let ev {S : C} {x y : sliceQuotientObjects J A B d S} (f : x ⟶ y) (W : Over S)
      (p : x.torsor.sheaf.obj.obj (op W)) := f.toIso.hom.hom.hom.app (op W) p
  have ev_comp {S : C} {x y z : sliceQuotientObjects J A B d S} (f : x ⟶ y) (h : y ⟶ z)
      (W : Over S) (p : x.torsor.sheaf.obj.obj (op W)) : ev (f ≫ h) W p = ev h W (ev f W p) :=
    rfl
  have ev_id {S : C} (x : sliceQuotientObjects J A B d S) (W : Over S)
      (p : x.torsor.sheaf.obj.obj (op W)) : ev (𝟙 x) W p = p := rfl
  have ev_map {x y : sliceQuotientObjects J A B d U} (f : x ⟶ y) (W : Over V)
      (p : (F.obj x).torsor.sheaf.obj.obj (op W)) :
      ev (F.map f) W p = ev f ((Over.map g).obj W) p := rfl
  -- Equivariance reduces agreement near a point to agreement on one section of the source.
  have local_hom_ext {x y : sliceQuotientObjects J A B d V} {f h : x ⟶ y}
      (S : ∀ W : Over V, Sieve W) (hS : ∀ W, S W ∈ (J.over V) W)
      (test : ∀ {W Z : Over V} (k : Z ⟶ W), S W k →
        ∃ p : x.torsor.sheaf.obj.obj (op Z), ev f Z p = ev h Z p) : f = h := by
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X p
    apply (y.torsor.sheaf.property.isSheafFor _ (hS X.unop)).isSeparatedFor.ext
    intro Z k hk
    change y.torsor.sheaf.obj.map k.op (f.toIso.hom.hom.hom.app X p) =
      y.torsor.sheaf.obj.map k.op (h.toIso.hom.hom.hom.app X p)
    rw [← f.toIso.hom.hom.hom.naturality_apply, ← h.toIso.hom.hom.hom.naturality_apply]
    obtain ⟨q, hq⟩ := test k hk
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)).obj.obj (op Z))
      q (x.torsor.sheaf.obj.map k.op p)
    change f.toIso.hom.hom.hom.app (op Z) q = h.toIso.hom.hom.hom.app (op Z) q at hq
    rw [← ha, f.toIso.hom.map_smul, h.toIso.hom.map_smul, hq]
  let locallyNonempty (x : sliceQuotientObjects J A B d V) (W : Over V) : Sieve W :=
    Sieve.ofObjects (fun Z : {Z : Over V // Nonempty (x.torsor.sheaf.obj.obj (op Z))} => Z.val) W
  have tensor_hom_ext (x y : sliceQuotientObjects J A B d V)
      {z : sliceQuotientObjects J A B d V} {f h : x ⊗ y ⟶ z}
      (test : ∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        ev f W (μV x y W p q) = ev h W (μV x y W p q)) : f = h := by
    apply local_hom_ext (fun W => locallyNonempty x W ⊓ locallyNonempty y W)
      (fun W => (J.over V).intersection_covering (x.torsor.coversTop W) (y.torsor.coversTop W))
    rintro W Z k ⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩
    exact ⟨μV x y Z (x.torsor.sheaf.obj.map i.op p) (y.torsor.sheaf.obj.map j.op q), test Z _ _⟩
  let m (x y : sliceQuotientObjects J A B d U) := Classical.choose (comparison x y)
  have m_eval (x y : sliceQuotientObjects J A B d U) (W : Over V)
      (p : (F.obj x).torsor.sheaf.obj.obj (op W)) (q : (F.obj y).torsor.sheaf.obj.obj (op W)) :
      ev (m x y).hom W (μV (F.obj x) (F.obj y) W p q) = μU x y ((Over.map g).obj W) p q :=
    Classical.choose_spec (comparison x y) W p q
  have ε_eval (W : Over V) : ev ε.hom W (uV W) = uU ((Over.map g).obj W) :=
    unitHom_formula W
  have tensorU {x x' y y' : sliceQuotientObjects J A B d U} (f : x ⟶ x') (h : y ⟶ y')
      (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      ev (f ⊗ₘ h) W (μU x y W p q) = μU x' y' W (ev f W p) (ev h W q) :=
    hμU.2.2 f h W p q
  have tensorV {x x' y y' : sliceQuotientObjects J A B d V} (f : x ⟶ x') (h : y ⟶ y')
      (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      ev (f ⊗ₘ h) W (μV x y W p q) = μV x' y' W (ev f W p) (ev h W q) :=
    hμV.2.2 f h W p q
  have assocU (x y z : sliceQuotientObjects J A B d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (r : z.torsor.sheaf.obj.obj (op W)) :
      ev (α_ x y z).hom W (μU (x ⊗ y) z W (μU x y W p q) r) =
        μU x (y ⊗ z) W p (μU y z W q r) :=
    hμU.1.2.2.2.2.1 x y z W p q r
  have assocV (x y z : sliceQuotientObjects J A B d V) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (r : z.torsor.sheaf.obj.obj (op W)) :
      ev (α_ x y z).hom W (μV (x ⊗ y) z W (μV x y W p q) r) =
        μV x (y ⊗ z) W p (μV y z W q r) :=
    hμV.1.2.2.2.2.1 x y z W p q r
  let core : F.CoreMonoidal :=
    { εIso := ε
      μIso := m
      μIso_hom_natural_left := by
        intro x y f z
        apply tensor_hom_ext
        intro W p q
        simp only [← tensorHom_id, ev_comp, tensorV, ev_id, m_eval, ev_map]
        let W' := (Over.map g).obj W
        exact (m_eval y z W (ev f W' p) q).trans (tensorU f (𝟙 z) W' p q).symm
      μIso_hom_natural_right := by
        intro x y z f
        apply tensor_hom_ext
        intro W p q
        simp only [← id_tensorHom, ev_comp, tensorV, ev_id, m_eval, ev_map]
        let W' := (Over.map g).obj W
        exact (m_eval z y W p (ev f W' q)).trans (tensorU (𝟙 z) f W' p q).symm
      associativity := by
        intro x y z
        apply local_hom_ext
          (fun W => (locallyNonempty (F.obj x) W ⊓ locallyNonempty (F.obj y) W) ⊓
            locallyNonempty (F.obj z) W)
          (fun W => (J.over V).intersection_covering
            ((J.over V).intersection_covering ((F.obj x).torsor.coversTop W)
              ((F.obj y).torsor.coversTop W)) ((F.obj z).torsor.coversTop W))
        rintro W Z k ⟨⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩, ⟨⟨T, ⟨r⟩⟩, ⟨l⟩⟩⟩
        let pZ := (F.obj x).torsor.sheaf.obj.map i.op p
        let qZ := (F.obj y).torsor.sheaf.obj.map j.op q
        let rZ := (F.obj z).torsor.sheaf.obj.map l.op r
        refine ⟨μV (F.obj x ⊗ F.obj y) (F.obj z) Z (μV (F.obj x) (F.obj y) Z pZ qZ) rZ, ?_⟩
        simp only [← tensorHom_id, ← id_tensorHom, ev_comp, tensorV, ev_id, m_eval, ev_map,
          assocV]
        let Z' := (Over.map g).obj Z
        exact (congrArg (ev (α_ x y z).hom Z') (m_eval (x ⊗ y) z Z (μU x y Z' pZ qZ) rZ)).trans
          ((assocU x y z Z' pZ qZ rZ).trans (m_eval x (y ⊗ z) Z pZ (μU y z Z' qZ rZ)).symm)
      left_unitality := by
        intro x
        apply local_hom_ext (locallyNonempty (F.obj x)) (F.obj x).torsor.coversTop
        rintro W Z k ⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩
        let pZ := (F.obj x).torsor.sheaf.obj.map i.op p
        refine ⟨μV I_V (F.obj x) Z (uV Z) pZ, ?_⟩
        have hv : ev (λ_ (F.obj x)).hom Z (μV I_V (F.obj x) Z (uV Z) pZ) = pZ :=
          (unitalV (F.obj x) Z pZ).1
        have hu : ev (λ_ x).hom ((Over.map g).obj Z)
            (μU I_U x ((Over.map g).obj Z) (uU ((Over.map g).obj Z)) pZ) = pZ :=
          (unitalU x ((Over.map g).obj Z) pZ).1
        simp only [← tensorHom_id, ev_comp, ev_map, hv]
        let Z' := (Over.map g).obj Z
        have h := (tensorV ε.hom (𝟙 (F.obj x)) Z (uV Z) pZ).trans
          (congrArg (fun t => μV (F.obj I_U) (F.obj x) Z t pZ) (ε_eval Z))
        exact ((congrArg (fun t => ev (λ_ x).hom Z' (ev (m I_U x).hom Z t)) h).trans
          ((congrArg (ev (λ_ x).hom Z') (m_eval I_U x Z (uU Z') pZ)).trans hu)).symm
      right_unitality := by
        intro x
        apply local_hom_ext (locallyNonempty (F.obj x)) (F.obj x).torsor.coversTop
        rintro W Z k ⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩
        let pZ := (F.obj x).torsor.sheaf.obj.map i.op p
        refine ⟨μV (F.obj x) I_V Z pZ (uV Z), ?_⟩
        have hv : ev (ρ_ (F.obj x)).hom Z (μV (F.obj x) I_V Z pZ (uV Z)) = pZ :=
          (unitalV (F.obj x) Z pZ).2
        have hu : ev (ρ_ x).hom ((Over.map g).obj Z)
            (μU x I_U ((Over.map g).obj Z) pZ (uU ((Over.map g).obj Z))) = pZ :=
          (unitalU x ((Over.map g).obj Z) pZ).2
        simp only [← id_tensorHom, ev_comp, ev_map, hv]
        let Z' := (Over.map g).obj Z
        have h := (tensorV (𝟙 (F.obj x)) ε.hom Z pZ (uV Z)).trans
          (congrArg (μV (F.obj x) (F.obj I_U) Z pZ) (ε_eval Z))
        exact ((congrArg (fun t => ev (ρ_ x).hom Z' (ev (m x I_U).hom Z t)) h).trans
          ((congrArg (ev (ρ_ x).hom Z') (m_eval x I_U Z pZ (uU Z'))).trans hu)).symm }
  refine ⟨core.toMonoidal, ?_⟩
  intro x y W p q
  exact m_eval x y W p q


/-- Restriction along `g : V ⟶ U` between the fibres of `[B/A]` is strong monoidal for the
monoidal structures and local-section maps chosen from the witnesses of
`sliceMonoidalContractedProduct`; its tensor comparison carries the local-section map over `V`
to the one over `U`. -/
@[blueprint "def.stack_layer.users.normal_cone.slice_restriction_strong_monoidal"]
theorem sliceRestrictionStrongMonoidal {U V : C} (g : V ⟶ U)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]
    [HasWeakSheafify (J.over V) (Type w)] [(J.over V).WEqualsLocallyBijective (Type w)] :
    let hU := sliceMonoidalContractedProduct J A B d U
    let hV := sliceMonoidalContractedProduct J A B d V
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) := Classical.choose hU
    letI : MonoidalCategory (sliceQuotientObjects J A B d V) := Classical.choose hV
    let μU := Classical.choose (Classical.choose_spec (Classical.choose_spec hU))
    let μV := Classical.choose (Classical.choose_spec (Classical.choose_spec hV))
    let F := QuotientObject.pullbackFunctor J A B d g
    ∃ hF : Functor.Monoidal F,
      ∀ (x y : sliceQuotientObjects J A B d U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (letI := hF;
          (Functor.Monoidal.μIso F x y).hom.toIso.hom.hom.hom.app (op W)
            (μV (F.obj x) (F.obj y) W p q)) =
          μU x y ((Over.map g).obj W) p q := by
  let hU := sliceMonoidalContractedProduct J A B d U
  let hV := sliceMonoidalContractedProduct J A B d V
  let Udata := Classical.choose_spec hU
  let Vdata := Classical.choose_spec hV
  let Usection := Classical.choose_spec Udata
  let Vsection := Classical.choose_spec Vdata
  exact sliceRestrictionStrongMonoidal_of_laws J A B d g
    (Classical.choose hU) (Classical.choose Udata) (Classical.choose Usection)
    (Classical.choose_spec Usection)
    (Classical.choose hV) (Classical.choose Vdata) (Classical.choose Vsection)
    (Classical.choose_spec Vsection)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.section_maps

/-!
# Comparing objects of quotient stacks on two sites

Let `H` be a functor from one site to another, and let the sheaves `A`, `B` have the sections of
`A'`, `B'` along `H`. An object of `[B/A]` over `U` is compared with an object of `[B'/A']` over `U'`
by an isomorphism of `H U` with `U'` and a natural equivariant bijection of the sections of the first
torsor with those of the second along `H`. Maps on the two sides correspond if they have the same
effect on sections. Identities correspond, and composites of corresponding maps correspond.
-/

public section

universe w v u w' v' u'

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

set_option hygiene false in
local notation "obj(" y ")" => (show sliceQuotientObjects J A B d (Pseudofunctor.CoGrothendieck.base y)
  from Pseudofunctor.CoGrothendieck.fiber y)

/-- Restriction along a map which has the identity as its map of `C` is injective. -/
theorem quotient_restrict_injective {y : (abelianQuotientStack J A B d).CoGrothendieck}
    {W W' : Over y.base} (u : W ⟶ W') [IsIso u] {p q : obj(y).torsor.sheaf.obj.obj (op W')}
    (h : obj(y).torsor.sheaf.obj.map u.op p = obj(y).torsor.sheaf.obj.map u.op q) : p = q := by
  have hid (t : obj(y).torsor.sheaf.obj.obj (op W')) :
      obj(y).torsor.sheaf.obj.map (inv u).op (obj(y).torsor.sheaf.obj.map u.op t) = t := by
    refine (ConcreteCategory.congr_hom (obj(y).torsor.sheaf.obj.map_comp u.op (inv u).op) t).symm.trans
      ?_
    rw [← op_comp, IsIso.inv_hom_id, op_id]
    exact ConcreteCategory.congr_hom (obj(y).torsor.sheaf.obj.map_id _) t
  exact (hid p).symm.trans ((congrArg _ h).trans (hid q))

/-- The section to which a section is sent is determined, over any isomorphism. -/
theorem SendsSection.unique_iso {y y' : (abelianQuotientStack J A B d).CoGrothendieck} {m : y ⟶ y'}
    {W : Over y.base} {p : obj(y).torsor.sheaf.obj.obj (op W)} {W' : Over y'.base}
    {u : (Over.map m.base).obj W ⟶ W'} [IsIso u] {q q' : obj(y').torsor.sheaf.obj.obj (op W')}
    (h : SendsSection m p u q) (h' : SendsSection m p u q') : q = q' :=
  quotient_restrict_injective u (h.unique h')

/-- If `m` sends `p` to `q` and `m ≫ n` sends `p` to `r`, then `n` sends `q` to `r`. -/
theorem SendsSection.comp_cancel {y y' y'' : (abelianQuotientStack J A B d).CoGrothendieck}
    {m : y ⟶ y'} {n : y' ⟶ y''} {W : Over y.base} {W'' : Over y''.base}
    {p : obj(y).torsor.sheaf.obj.obj (op W)}
    {q : obj(y').torsor.sheaf.obj.obj (op ((Over.map m.base).obj W))}
    {r : obj(y'').torsor.sheaf.obj.obj (op W'')} {t : (Over.map (m ≫ n).base).obj W ⟶ W''}
    {t' : (Over.map n.base).obj ((Over.map m.base).obj W) ⟶ W''}
    (h : SendsSection (m ≫ n) p t r) (h' : SendsSection m p (𝟙 _) q) (ht : t'.left = t.left) :
    SendsSection n q t' r := by
  obtain ⟨q₁, h₁⟩ := SendsSection.exists_source n t' r
  obtain ⟨p₁, h₂⟩ := SendsSection.exists_source m (𝟙 ((Over.map m.base).obj W)) q₁
  have h₃ : SendsSection (m ≫ n) p₁ t r :=
    h₂.comp h₁ (ht.symm.trans (Category.id_comp _).symm)
  obtain rfl := h₃.injective h
  exact (h₂.unique_id h') ▸ h₁

/-- An element of `A` acts compatibly on a section and on the section to which it is sent. -/
theorem SendsSection.smul_restrict {y y' : (abelianQuotientStack J A B d).CoGrothendieck}
    {m : y ⟶ y'} {W : Over y.base} {p : obj(y).torsor.sheaf.obj.obj (op W)} {W' : Over y'.base}
    {u : (Over.map m.base).obj W ⟶ W'} {q : obj(y').torsor.sheaf.obj.obj (op W')}
    (h : SendsSection m p u q) (a : A.obj.obj (op W'.left)) :
    SendsSection m (abelianSheafToGrpSheafObjEquiv (A.over y.base) (op W)
      (Multiplicative.ofAdd (show A.obj.obj (op W.left) from A.obj.map u.left.op a)) • p) u
      (abelianSheafToGrpSheafObjEquiv (A.over y'.base) (op W') (Multiplicative.ofAdd a) • q) := by
  have h₁ : SendsSection m p (𝟙 _) (obj(y').torsor.sheaf.obj.map u.op q) :=
    SendsSection.of_restrict.2 ⟨h.eq.trans (congrArg
      (fun k : (Over.map m.base).obj W ⟶ W' => obj(y').torsor.sheaf.obj.map k.op q)
        (Category.id_comp u).symm)⟩
  have h₂ := h₁.smul (A.obj.map u.left.op a)
  have h₃ : abelianSheafToGrpSheafObjEquiv (A.over y'.base) (op ((Over.map m.base).obj W))
      (Multiplicative.ofAdd (A.obj.map u.left.op a)) • obj(y').torsor.sheaf.obj.map u.op q =
        obj(y').torsor.sheaf.obj.map u.op (abelianSheafToGrpSheafObjEquiv (A.over y'.base) (op W')
          (Multiplicative.ofAdd a) • q) := by
    refine Eq.trans ?_ (obj(y').torsor.map_smul u.op _ q).symm
    exact congrArg (· • obj(y').torsor.sheaf.obj.map u.op q)
      (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over y'.base) u.op
        (Multiplicative.ofAdd a)).symm
  rw [h₃] at h₂
  exact ⟨(SendsSection.of_restrict.1 h₂).eq.trans (congrArg
    (fun k : (Over.map m.base).obj W ⟶ W' => obj(y').torsor.sheaf.obj.map k.op _)
      (Category.id_comp u))⟩

end

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
  {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
  {A' B' : Sheaf J' AddCommGrpCat.{w'}} {d' : A' ⟶ B'}

/-- A comparison of an object `y` of `[B/A]` with an object `y'` of `[B'/A']` along a functor `H` of
the sites: an isomorphism of `H` of the base of `y` with the base of `y'`, and a natural equivariant
bijection of the sections of the torsor of `y` with those of the torsor of `y'` along `H`. -/
structure QuotientComparison (H : C ⥤ C')
    (c₀ : ∀ S : C, A.obj.obj (op S) ≃+ A'.obj.obj (op (H.obj S)))
    (c₁ : ∀ S : C, B.obj.obj (op S) ≃+ B'.obj.obj (op (H.obj S)))
    (y : (abelianQuotientStack J A B d).CoGrothendieck)
    (y' : (abelianQuotientStack J' A' B' d').CoGrothendieck) where
  /-- The isomorphism of the bases. -/
  base : H.obj y.base ≅ y'.base
  /-- The bijection of the sections. -/
  equiv : ∀ W : Over y.base,
    (show sliceQuotientObjects J A B d y.base from y.fiber).torsor.sheaf.obj.obj (op W) ≃
      (show sliceQuotientObjects J' A' B' d' y'.base from y'.fiber).torsor.sheaf.obj.obj
        (op (Over.mk (H.map W.hom ≫ base.hom)))
  /-- The bijection commutes with restriction. -/
  natural : ∀ {W W' : Over y.base} (f : W ⟶ W')
    (g : Over.mk (H.map W.hom ≫ base.hom) ⟶ Over.mk (H.map W'.hom ≫ base.hom))
    (_ : g.left = H.map f.left)
    (p : (show sliceQuotientObjects J A B d y.base from y.fiber).torsor.sheaf.obj.obj (op W')),
    equiv W ((show sliceQuotientObjects J A B d y.base from y.fiber).torsor.sheaf.obj.map f.op p) =
      (show sliceQuotientObjects J' A' B' d' y'.base from y'.fiber).torsor.sheaf.obj.map g.op
        (equiv W' p)
  /-- The bijection is equivariant. -/
  smul : ∀ (W : Over y.base) (a : A.obj.obj (op W.left))
    (p : (show sliceQuotientObjects J A B d y.base from y.fiber).torsor.sheaf.obj.obj (op W)),
    equiv W (abelianSheafToGrpSheafObjEquiv (A.over y.base) (op W) (Multiplicative.ofAdd a) • p) =
      abelianSheafToGrpSheafObjEquiv (A'.over y'.base) (op (Over.mk (H.map W.hom ≫ base.hom)))
        (Multiplicative.ofAdd (c₀ W.left a)) • equiv W p
  /-- The bijection respects the maps to `B` and `B'`. -/
  toB : ∀ (W : Over y.base)
    (p : (show sliceQuotientObjects J A B d y.base from y.fiber).torsor.sheaf.obj.obj (op W)),
    (show sliceQuotientObjects J' A' B' d' y'.base from y'.fiber).toB
      (Over.mk (H.map W.hom ≫ base.hom)) (equiv W p) =
      c₁ W.left ((show sliceQuotientObjects J A B d y.base from y.fiber).toB W p)

variable {H : C ⥤ C'} {c₀ : ∀ S : C, A.obj.obj (op S) ≃+ A'.obj.obj (op (H.obj S))}
  {c₁ : ∀ S : C, B.obj.obj (op S) ≃+ B'.obj.obj (op (H.obj S))}

/-- The maps `m` and `n` correspond along two comparisons: their bases correspond, and `n` sends the
image of a section `p` to the image of the section to which `m` sends `p`. -/
structure QuotientComparison.Commutes {y z : (abelianQuotientStack J A B d).CoGrothendieck}
    {y' z' : (abelianQuotientStack J' A' B' d').CoGrothendieck}
    (r : QuotientComparison H c₀ c₁ y y') (s : QuotientComparison H c₀ c₁ z z')
    (m : y ⟶ z) (n : y' ⟶ z') : Prop where
  /-- The bases correspond. -/
  base : H.map m.base ≫ s.base.hom = r.base.hom ≫ n.base
  /-- The effects on sections correspond. -/
  sends : ∀ {W : Over y.base}
    (p : (show sliceQuotientObjects J A B d y.base from y.fiber).torsor.sheaf.obj.obj (op W))
    {W' : Over z.base} (u : (Over.map m.base).obj W ⟶ W')
    (q : (show sliceQuotientObjects J A B d z.base from z.fiber).torsor.sheaf.obj.obj (op W')),
    SendsSection m p u q → ∀ t : (Over.map n.base).obj (Over.mk (H.map W.hom ≫ r.base.hom)) ⟶
      Over.mk (H.map W'.hom ≫ s.base.hom), t.left = H.map u.left →
        SendsSection n (r.equiv W p) t (s.equiv W' q)

/-- Identities correspond. -/
theorem QuotientComparison.commutes_id {y : (abelianQuotientStack J A B d).CoGrothendieck}
    {y' : (abelianQuotientStack J' A' B' d').CoGrothendieck}
    (r : QuotientComparison H c₀ c₁ y y') : r.Commutes r (𝟙 y) (𝟙 y') := by
  refine ⟨(congrArg (· ≫ r.base.hom) (H.map_id _)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm), fun {W} p {W'} u q h t ht => ?_⟩
  let P := (show sliceQuotientObjects J A B d y.base from y.fiber)
  let u₀ : (Over.map (𝟙 y : y ⟶ y).base).obj W ⟶ W :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.comp_id W.hom).symm)
  let v : W ⟶ W' := Over.homMk u.left ((Over.w u).trans (Category.comp_id W.hom))
  have hu : u = u₀ ≫ v := Over.OverMorphism.ext (Category.id_comp _).symm
  have h₁ : SendsSection (𝟙 y) (P.torsor.sheaf.obj.map v.op q) u q :=
    hu ▸ SendsSection.of_restrict.1 (SendsSection.id y (P.torsor.sheaf.obj.map v.op q) u₀ rfl)
  obtain rfl := h.injective h₁
  let t₀ : (Over.map (𝟙 y' : y' ⟶ y').base).obj (Over.mk (H.map W.hom ≫ r.base.hom)) ⟶
      Over.mk (H.map W.hom ≫ r.base.hom) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  let k : Over.mk (H.map W.hom ≫ r.base.hom) ⟶ Over.mk (H.map W'.hom ≫ r.base.hom) :=
    Over.homMk (H.map v.left) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ r.base.hom) ((H.map_comp _ _).symm.trans (congrArg H.map (Over.w v)))))
  rw [r.natural v k rfl q]
  have ht' : t = t₀ ≫ k := Over.OverMorphism.ext (ht.trans (Category.id_comp _).symm)
  exact ht' ▸ SendsSection.of_restrict.1 (SendsSection.id y' _ t₀ rfl)

/-- Composites of corresponding maps correspond. -/
theorem QuotientComparison.Commutes.comp {x y z : (abelianQuotientStack J A B d).CoGrothendieck}
    {x' y' z' : (abelianQuotientStack J' A' B' d').CoGrothendieck}
    {r : QuotientComparison H c₀ c₁ x x'} {s : QuotientComparison H c₀ c₁ y y'}
    {k : QuotientComparison H c₀ c₁ z z'} {m : x ⟶ y} {n : y ⟶ z} {m' : x' ⟶ y'} {n' : y' ⟶ z'}
    (h : r.Commutes s m m') (h' : s.Commutes k n n') : r.Commutes k (m ≫ n) (m' ≫ n') := by
  have hb : H.map (m.base ≫ n.base) ≫ k.base.hom = r.base.hom ≫ m'.base ≫ n'.base := by
    rw [H.map_comp, Category.assoc, h'.base, ← Category.assoc, h.base, Category.assoc]
  refine ⟨hb, fun {W} p {W'} u q hq t ht => ?_⟩
  obtain ⟨q₀, h₀⟩ := SendsSection.exists m p
  let v : (Over.map n.base).obj ((Over.map m.base).obj W) ⟶ W' :=
    Over.homMk u.left ((Over.w u).trans (Category.assoc W.hom m.base n.base).symm)
  have h₁ : SendsSection n q₀ v q := hq.comp_cancel h₀ rfl
  let t₁ : (Over.map m'.base).obj (Over.mk (H.map W.hom ≫ r.base.hom)) ⟶
      Over.mk (H.map ((Over.map m.base).obj W).hom ≫ s.base.hom) :=
    Over.homMk (H.map (𝟙 _)) (by
      change H.map (𝟙 W.left) ≫ H.map (W.hom ≫ m.base) ≫ s.base.hom =
        (H.map W.hom ≫ r.base.hom) ≫ m'.base
      rw [H.map_id, Category.id_comp, H.map_comp, Category.assoc, h.base, Category.assoc])
  let t₂ : (Over.map n'.base).obj (Over.mk (H.map ((Over.map m.base).obj W).hom ≫ s.base.hom)) ⟶
      Over.mk (H.map W'.hom ≫ k.base.hom) :=
    Over.homMk (H.map v.left) (by
      change H.map u.left ≫ H.map W'.hom ≫ k.base.hom =
        (H.map (W.hom ≫ m.base) ≫ s.base.hom) ≫ n'.base
      have hu : u.left ≫ W'.hom = W.hom ≫ m.base ≫ n.base := Over.w u
      rw [← Category.assoc, ← H.map_comp, hu, Category.assoc, ← h'.base, ← Category.assoc W.hom,
        H.map_comp (W.hom ≫ m.base), Category.assoc])
  refine (h.sends p _ q₀ h₀ t₁ rfl).comp (h'.sends q₀ v q h₁ t₂ rfl) (ht.trans ?_)
  change H.map u.left = H.map (𝟙 W.left) ≫ H.map u.left
  rw [H.map_id, Category.id_comp]

end

end HodgeAtoms.Stack

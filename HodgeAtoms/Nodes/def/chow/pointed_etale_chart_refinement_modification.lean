module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Comparison between the two composites over a common chart. -/
@[blueprint "pointed_etale_chart_refinement_modification"]
theorem pointedEtaleChartRefinementModification {G : SchPseudofunctor.{u}}
    {U V W : Scheme.{u}} (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (q : (schemeStack V).toSchPseudofunctor.StrongTrans G)
    (a : W ⟶ U) (b : W ⟶ V)
    (O : SpaceRep p q) (O' : SpaceRep q p) (hspace : O'.space = O.space)
    (hswap : ∀ (T : Scheme.{u}ᵒᵖ) (x : O'.space.obj T),
      pt (yoneda.obj U) ((O.equiv T).obj (ULift.up (Discrete.mk (hspace ▸ x)))).fst =
        pt (yoneda.obj U) ((O'.equiv T).obj (ULift.up (Discrete.mk x))).snd)
    (φ : yoneda.obj W ⟶ O.space)
    (hφ_b : φ ≫ O.toBase = yoneda.map b)
    (hφ_a : (hspace.symm ▸ φ) ≫ O'.toBase = yoneda.map a) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (G := G) ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp p)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map b)).vcomp q)) := by
  classical
  have hE : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      (M : ((schemeStack S).toSchPseudofunctor.obj ⟨b⟩)),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b M = pt (yoneda.obj S) M := by
    intro S b M
    rfl
  -- `legA` is precomposition of `p` with `a`; `legB` is precomposition of `q` with `b`.
  let legA : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)
  let legB : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W) ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map b)
  -- A test map `f : T ⟶ W` lands, via `φ`, on a point of the representing space whose
  -- `h_V`-leg is `f ≫ b`.
  have hV {T : Scheme.{u}} (f : T ⟶ W) :
      pt (yoneda.obj V)
        ((O.equiv (op T)).obj (ULift.up (Discrete.mk (φ.app (op T) f)))).snd = f ≫ b := by
    have happ := congr_arg (fun (η : yoneda.obj W ⟶ yoneda.obj V) => η.app (op T) f) hφ_b
    simpa [SpaceRep.toBase, hE] using happ
  -- The same point, read through the swapped representation, has `h_U`-leg `f ≫ a`.
  have hU {T : Scheme.{u}} (f : T ⟶ W) :
      pt (yoneda.obj U)
        ((O.equiv (op T)).obj (ULift.up (Discrete.mk (φ.app (op T) f)))).fst = f ≫ a := by
    let x' : O'.space.obj (op T) := (hspace.symm ▸ φ).app (op T) f
    have happ := congr_arg (fun (η : yoneda.obj W ⟶ yoneda.obj U) => η.app (op T) f) hφ_a
    have hpt : pt (yoneda.obj U)
        ((O'.equiv (op T)).obj (ULift.up (Discrete.mk x'))).snd = f ≫ a := by
      simpa [SpaceRep.toBase, hE, x'] using happ
    -- Casting the chart along `O'.space = O.space` and back does not change the point.
    have hx : hspace ▸ x' = φ.app (op T) f := by
      have cast_roundtrip {P Q : SchemePresheaf.{u}} (h : P = Q) (η : yoneda.obj W ⟶ Q) :
          h ▸ ((h.symm ▸ η).app (op T) f) = η.app (op T) f := by
        subst h
        rfl
      simpa [x'] using cast_roundtrip hspace φ
    have hsw := hswap (op T) x'
    simpa [hx, x'] using hsw.trans hpt
  -- `legA` sends a test map `f` to `f ≫ a`.
  have hA {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
      (M : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj S) :
      (legA.app S).toFunctor.obj M =
        (ULift.up (Discrete.mk (pt (yoneda.obj W) M ≫ a)) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op S.as.unop⟩) := by
    simp [legA, pt, Quiver.Hom.toLoc,
      Functor.toCatHom_toFunctor, TypeCat.hom_ofHom]
    exact ULift.ext (Discrete.ext rfl)
  -- The pullback object for `φ(f)` has the same first leg.
  have hfst {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
      (M : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj S) :
      ((O.equiv (op S.as.unop)).obj
          (ULift.up (Discrete.mk (φ.app (op S.as.unop) (pt (yoneda.obj W) M))))).fst =
        (ULift.up (Discrete.mk (pt (yoneda.obj W) M ≫ a)) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op S.as.unop⟩) := by
    let T := S.as.unop
    let f := pt (yoneda.obj W) M
    have hpt := hU f
    rcases hcf :
        ((O.equiv (op T)).obj (ULift.up (Discrete.mk (φ.app (op T) f)))).fst with ⟨⟨m⟩⟩
    rw [hcf] at hpt
    exact congrArg (fun z : T ⟶ U =>
      (ULift.up (Discrete.mk z) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op T⟩)) hpt
  -- `legB` sends a test map `f` to `f ≫ b`.
  have hB {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
      (M : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj S) :
      (legB.app S).toFunctor.obj M =
        (ULift.up (Discrete.mk (pt (yoneda.obj W) M ≫ b)) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op S.as.unop⟩) := by
    simp [legB, pt, Quiver.Hom.toLoc,
      Functor.toCatHom_toFunctor, TypeCat.hom_ofHom]
    exact ULift.ext (Discrete.ext rfl)
  -- The pullback object for `φ(f)` has the same second leg.
  have hsnd {S : LocallyDiscrete Scheme.{u}ᵒᵖ}
      (M : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj S) :
      ((O.equiv (op S.as.unop)).obj
          (ULift.up (Discrete.mk (φ.app (op S.as.unop) (pt (yoneda.obj W) M))))).snd =
        (ULift.up (Discrete.mk (pt (yoneda.obj W) M ≫ b)) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op S.as.unop⟩) := by
    let T := S.as.unop
    let f := pt (yoneda.obj W) M
    have hpt := hV f
    rcases hcs :
        ((O.equiv (op T)).obj (ULift.up (Discrete.mk (φ.app (op T) f)))).snd with ⟨⟨m⟩⟩
    rw [hcs] at hpt
    exact congrArg (fun z : T ⟶ V =>
      (ULift.up (Discrete.mk z) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨op T⟩)) hpt
  -- Component at a test point: the pullback iso, with legs matched to `f ≫ a` and `f ≫ b`.
  let component (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (M : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj S) :=
    let T := S.as.unop
    let f := pt (yoneda.obj W) M
    let c := (O.equiv (op T)).obj (ULift.up (Discrete.mk (φ.app (op T) f)))
    (p.app S).toFunctor.map (eqToHom ((hA M).trans (hfst M).symm)) ≫ c.iso.hom ≫
      (q.app S).toFunctor.map (eqToHom ((hsnd M).trans (hB M).symm))
  -- Those components are a modification from `p ∘ a` to `q ∘ b`.
  have hmod : Pseudofunctor.StrongTrans.Modification
      (G := G) (legA.vcomp p) (legB.vcomp q) := by
    refine
      { app := fun S =>
          NatTrans.toCatHom₂
            { app := fun M => component S M
              naturality := fun {M N} ψ => by
                -- A fibre of `h_W` is discrete, so `ψ` is the identity on one object.
                have hMN : M = N := by
                  exact ULift.ext (Discrete.ext (Discrete.eq_of_hom ψ))
                subst hMN
                have hψ : ψ = 𝟙 M := Discrete.hom_eq
                rw [hψ]
                erw [((legA.vcomp p).app S).toFunctor.map_id M,
                  ((legB.vcomp q).app S).toFunctor.map_id M,
                  Category.id_comp, Category.comp_id] }
        naturality := fun {S S'} u => by
          apply Cat.Hom₂.ext
          conv_rhs =>
            erw [Cat.Hom.toNatTrans_comp]
            erw [Cat.whiskerRight_toNatTrans]
            erw [NatTrans.toCatHom₂_toNatTrans]
          conv_lhs =>
            erw [Cat.Hom.toNatTrans_comp]
            erw [Cat.whiskerLeft_toNatTrans]
            erw [NatTrans.toCatHom₂_toNatTrans]
          ext M
          erw [NatTrans.comp_app]
          erw [Functor.whiskerLeft_app]
          conv_rhs =>
            erw [NatTrans.comp_app]
            rhs
            erw [Functor.whiskerRight_app]
          have hCellB := Pseudofunctor.StrongTrans.comp_naturality_hom_app legB q u M
          have hCellA := Pseudofunctor.StrongTrans.comp_naturality_hom_app legA p u M
          conv_lhs =>
            rhs
            change ((legB ≫ q).naturality u).hom.toNatTrans.app M
            rw [hCellB]
          conv_rhs =>
            lhs
            change ((legA ≫ p).naturality u).hom.toNatTrans.app M
            rw [hCellA]
          -- The restricted pullback iso is `c.iso` transported by the naturality of `p` and `q`.
          let x :=
            ULift.up (Discrete.mk (φ.app (op S.as.unop) (pt (yoneda.obj W) M)))
          let c := (O.equiv (op S.as.unop)).obj x
          have hfp : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u.as).obj c).iso.hom =
              (p.naturality u.as.toLoc).hom.toNatTrans.app c.fst ≫
                (G.map u.as.toLoc).toFunctor.map c.iso.hom ≫
                (q.naturality u.as.toLoc).inv.toNatTrans.app c.snd := by
            rfl
          let ν := (O.naturality u.as).hom.app x
          have hw := ν.w
          let M' :=
            ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).map u).toFunctor.obj M
          have hpt' : pt (yoneda.obj W) M' =
              (yoneda.obj W).map u.as (pt (yoneda.obj W) M) := rfl
          have hφnat : φ.app S'.as (pt (yoneda.obj W) M') =
              O.space.map u.as (φ.app S.as (pt (yoneda.obj W) M)) := by
            have happly := congr_arg
              (fun (e : (yoneda.obj W).obj S.as ⟶ O.space.obj S'.as) =>
                ConcreteCategory.hom e (pt (yoneda.obj W) M))
              (φ.naturality u.as)
            simpa [hpt'] using happly
          have hxeq :
              ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} O.space).map u.as.toLoc).toFunctor.obj x =
                ULift.up (Discrete.mk (φ.app S'.as (pt (yoneda.obj W) M'))) := by
            apply ULift.ext
            apply Discrete.ext
            simp only [x, hφnat]
            rfl
          have hu : u = u.as.toLoc := rfl
          let x' := ULift.up (Discrete.mk (φ.app S'.as (pt (yoneda.obj W) M')))
          let c' := (O.equiv S'.as).obj x'
          have hc' :
              (O.equiv S'.as).obj
                  (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} O.space).map u.as.toLoc).toFunctor.obj x) = c' :=
            congrArg (O.equiv S'.as).obj hxeq
          have hfstMap :
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u.as).obj c).fst =
                ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u.as.toLoc).toFunctor.obj c.fst := rfl
          have hsndMap :
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u.as).obj c).snd =
                ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).map u.as.toLoc).toFunctor.obj c.snd := rfl
          let eA : (legA.app S).toFunctor.obj M = c.fst := (hA M).trans (hfst M).symm
          let eB : c.snd = (legB.app S).toFunctor.obj M := (hsnd M).trans (hB M).symm
          let eA' : (legA.app S').toFunctor.obj M' = c'.fst := (hA M').trans (hfst M').symm
          let eB' : c'.snd = (legB.app S').toFunctor.obj M' := (hsnd M').trans (hB M').symm
          have hlegA :
              (legA.naturality u).hom.toNatTrans.app M =
                eqToHom eA' ≫ eqToHom (congrArg (fun z => z.fst) hc').symm ≫ ν.fst ≫
                  eqToHom hfstMap ≫
                    eqToHom (congrArg
                      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u.as.toLoc).toFunctor.obj
                      eA.symm) := by
            let s' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj S'.as)) :=
              ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).map u ≫
                  legA.app S').toFunctor.obj M
            let t' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj S'.as)) :=
              (legA.app S ≫
                  (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.obj M
            exact Subsingleton.elim (α := s'.down ⟶ t'.down) _ _
          have hlegB :
              (legB.naturality u).hom.toNatTrans.app M =
                eqToHom eB'.symm ≫ eqToHom (congrArg (fun z => z.snd) hc').symm ≫ ν.snd ≫
                  eqToHom hsndMap ≫
                    eqToHom (congrArg
                      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).map u.as.toLoc).toFunctor.obj eB) := by
            let s' : ULift.{u + 1} (Discrete ((yoneda.obj V).obj S'.as)) :=
              ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).map u ≫
                  legB.app S').toFunctor.obj M
            let t' : ULift.{u + 1} (Discrete ((yoneda.obj V).obj S'.as)) :=
              (legB.app S ≫
                  (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).map u).toFunctor.obj M
            exact Subsingleton.elim (α := s'.down ⟶ t'.down) _ _
          -- Transport the pullback iso along the identification of the restricted point.
          let csrc :=
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} O.space).map u.as.toLoc).toFunctor ⋙ O.equiv S'.as).obj x
          have hfstEq : (eqToHom hc').fst = eqToHom (congrArg (fun z => z.fst) hc') := by
            let s' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj S'.as)) := csrc.fst
            let t' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj S'.as)) := c'.fst
            exact Subsingleton.elim (α := s'.down ⟶ t'.down) _ _
          have hsndEq : (eqToHom hc').snd = eqToHom (congrArg (fun z => z.snd) hc') := by
            let s' : ULift.{u + 1} (Discrete ((yoneda.obj V).obj S'.as)) := csrc.snd
            let t' : ULift.{u + 1} (Discrete ((yoneda.obj V).obj S'.as)) := c'.snd
            exact Subsingleton.elim (α := s'.down ⟶ t'.down) _ _
          have hround {X Y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj ⟨S'.as⟩} (h : X = Y) :
              eqToHom h ≫ eqToHom h.symm = 𝟙 X := by
            let s' : ULift.{u + 1} (Discrete ((yoneda.obj V).obj S'.as)) := X
            exact Subsingleton.elim (α := s'.down ⟶ s'.down) _ _
          have hsourceIso :
              csrc.iso.hom =
                (p.app S').toFunctor.map (eqToHom (congrArg (fun z => z.fst) hc')) ≫
                  c'.iso.hom ≫
                    (q.app S').toFunctor.map
                      (eqToHom (congrArg (fun z => z.snd) hc').symm) := by
            have hwtransport := (eqToHom hc').w
            rw [hfstEq, hsndEq] at hwtransport
            erw [← Category.comp_id csrc.iso.hom, ← CategoryTheory.Functor.map_id]
            erw [← hround (congrArg (fun z => z.snd) hc')]
            erw [CategoryTheory.Functor.map_comp]
            erw [← Category.assoc, ← hwtransport, Category.assoc]
            rfl
          have hpNat {z₁ z₂} (hz : z₁ = z₂) :
              (p.naturality u).hom.toNatTrans.app z₁ ≫
                  (G.map u).toFunctor.map ((p.app S).toFunctor.map (eqToHom hz)) =
                (p.app S').toFunctor.map
                    (eqToHom (congrArg
                      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.obj hz)) ≫
                  (p.naturality u).hom.toNatTrans.app z₂ := by
            cases hz
            erw [eqToHom_refl, eqToHom_refl]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
          have hqNat {z₁ z₂} (hz : z₁ = z₂) :
              (q.naturality u).hom.toNatTrans.app z₁ ≫
                  (G.map u).toFunctor.map ((q.app S).toFunctor.map (eqToHom hz)) =
                (q.app S').toFunctor.map
                    (eqToHom (congrArg
                      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).map u).toFunctor.obj hz)) ≫
                  (q.naturality u).hom.toNatTrans.app z₂ := by
            cases hz
            erw [eqToHom_refl, eqToHom_refl]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
          have hinvq :
              (q.naturality u).inv.toNatTrans.app c.snd ≫
                  (q.naturality u).hom.toNatTrans.app c.snd = 𝟙 _ := by
            simp
          have hqRound :
              (q.app S').toFunctor.map (eqToHom eB') ≫
                  (q.app S').toFunctor.map (eqToHom eB'.symm) = 𝟙 _ :=
            (CategoryTheory.Functor.map_comp (q.app S').toFunctor
                (eqToHom eB') (eqToHom eB'.symm)).symm.trans <|
              (congrArg (q.app S').toFunctor.map (hround eB')).trans <|
                CategoryTheory.Functor.map_id (q.app S').toFunctor _
          have hroundU {X Y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨S'.as⟩} (h : X = Y) :
              eqToHom h ≫ eqToHom h.symm = 𝟙 X := by
            let s' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj S'.as)) := X
            exact Subsingleton.elim (α := s'.down ⟶ s'.down) _ _
          have hpRound {X Y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨S'.as⟩} (h : X = Y) :
              (p.app S').toFunctor.map (eqToHom h) ≫
                  (p.app S').toFunctor.map (eqToHom h.symm) = 𝟙 _ :=
            (CategoryTheory.Functor.map_comp (p.app S').toFunctor
                (eqToHom h) (eqToHom h.symm)).symm.trans <|
              (congrArg (p.app S').toFunctor.map (hroundU h)).trans <|
                CategoryTheory.Functor.map_id (p.app S').toFunctor _
          have hsameA :
              eqToHom (congrArg
                  ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.obj eA) =
                eqToHom (congrArg
                    ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u.as.toLoc).toFunctor.obj
                      eA.symm).symm := by
            let s' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj S'.as)) :=
              ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.obj
                ((legA.app S).toFunctor.obj M)
            let t' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj S'.as)) :=
              ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.obj c.fst
            exact Subsingleton.elim (α := s'.down ⟶ t'.down) _ _
          have hpSlide :
              (p.app S').toFunctor.map
                  (eqToHom (congrArg
                    ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u.as.toLoc).toFunctor.obj
                      eA.symm)) ≫
                (p.app S').toFunctor.map
                  (eqToHom (congrArg
                    ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u).toFunctor.obj eA)) = 𝟙 _ :=
            (congrArg
                (fun g =>
                  (p.app S').toFunctor.map
                      (eqToHom (congrArg
                        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u.as.toLoc).toFunctor.obj
                          eA.symm)) ≫
                    (p.app S').toFunctor.map g)
                hsameA).trans
              (hpRound
                (congrArg
                  ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map u.as.toLoc).toFunctor.obj
                    eA.symm))
          have hsameFst :
              eqToHom (congrArg (fun z => z.fst) hc') =
                eqToHom (congrArg (fun z => z.fst) hc').symm.symm := by
            let s' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj S'.as)) := csrc.fst
            let t' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj S'.as)) := c'.fst
            exact Subsingleton.elim (α := s'.down ⟶ t'.down) _ _
          have hpFstSlide :
              (p.app S').toFunctor.map
                  (eqToHom (congrArg (fun z => z.fst) hc').symm) ≫
                (p.app S').toFunctor.map
                  (eqToHom (congrArg (fun z => z.fst) hc')) = 𝟙 _ :=
            (congrArg
                (fun g =>
                  (p.app S').toFunctor.map
                      (eqToHom (congrArg (fun z => z.fst) hc').symm) ≫
                    (p.app S').toFunctor.map g)
                hsameFst).trans
              (hpRound (congrArg (fun z => z.fst) hc').symm)
          have hinsert :
              (G.map u).toFunctor.map ((q.app S).toFunctor.map (eqToHom eB)) =
                (q.naturality u).inv.toNatTrans.app c.snd ≫
                  ((q.naturality u).hom.toNatTrans.app c.snd ≫
                    (G.map u).toFunctor.map ((q.app S).toFunctor.map (eqToHom eB))) := by
            exact (Category.id_comp _).symm.trans <|
              (congrArg
                  (fun g => g ≫
                    (G.map u).toFunctor.map ((q.app S).toFunctor.map (eqToHom eB)))
                  hinvq.symm).trans
                (Category.assoc _ _ _)
          have hfp' :
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u.as).obj c).iso.hom =
                (p.naturality u).hom.toNatTrans.app c.fst ≫
                  (G.map u).toFunctor.map c.iso.hom ≫
                    (q.naturality u).inv.toNatTrans.app c.snd :=
            hfp
          have hw' :
              (p.app S').toFunctor.map ν.fst ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p q u.as).obj c).iso.hom =
                csrc.iso.hom ≫ (q.app S').toFunctor.map ν.snd :=
            hw
          simp only [component]
          rw [hlegA, hlegB]
          conv_rhs =>
            rhs
            arg 2
            change (p.app S).toFunctor.map (eqToHom eA) ≫ c.iso.hom ≫
              (q.app S).toFunctor.map (eqToHom eB)
          conv_rhs =>
            lhs
            lhs
            erw [CategoryTheory.Functor.map_comp]
            rhs
            erw [CategoryTheory.Functor.map_comp]
            rhs
            erw [CategoryTheory.Functor.map_comp]
            rhs
            erw [CategoryTheory.Functor.map_comp]
          conv_lhs =>
            rhs
            lhs
            erw [CategoryTheory.Functor.map_comp]
            rhs
            erw [CategoryTheory.Functor.map_comp]
            rhs
            erw [CategoryTheory.Functor.map_comp]
            rhs
            erw [CategoryTheory.Functor.map_comp]
          conv_rhs =>
            rhs
            erw [CategoryTheory.Functor.map_comp]
            rhs
            erw [CategoryTheory.Functor.map_comp]
          erw [eqToHom_refl, eqToHom_refl]
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.id_comp]
          conv_lhs =>
            erw [Category.assoc]
          -- `(iso ≫ q.map eB') ≫ (q.map eB'.symm ≫ _)` becomes
          -- `iso ≫ ((q.map eB' ≫ q.map eB'.symm) ≫ _)`.
          conv_lhs =>
            rhs
            erw [Category.assoc]
          conv_lhs =>
            rhs
            rhs
            erw [← Category.assoc]
          conv_lhs =>
            rhs
            rhs
            lhs
            erw [← Category.assoc]
          conv_lhs =>
            rhs
            rhs
            lhs
            lhs
            erw [hqRound]
          conv_lhs =>
            rhs
            rhs
            lhs
            erw [Category.id_comp]
          -- Slide `p.naturality` across `eqToHom eA`, then cancel the resulting round trip.
          conv_rhs =>
            erw [Category.assoc]
          conv_rhs =>
            rhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            lhs
            erw [hpNat eA]
          conv_rhs =>
            erw [Category.assoc]
          conv_rhs =>
            rhs
            erw [Category.assoc]
          conv_rhs =>
            rhs
            rhs
            erw [Category.assoc]
          conv_rhs =>
            rhs
            rhs
            rhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            rhs
            rhs
            lhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            rhs
            rhs
            lhs
            lhs
            erw [hpSlide]
          conv_rhs =>
            rhs
            rhs
            rhs
            lhs
            erw [Category.id_comp]
          -- Insert `q.inv ≫ q.hom` and turn the pullback legs into the chart naturality iso.
          conv_rhs =>
            rhs
            rhs
            rhs
            rhs
            rhs
            erw [hinsert]
          conv_rhs =>
            rhs
            rhs
            rhs
            rhs
            rhs
            rhs
            erw [hqNat eB]
          conv_rhs =>
            rhs
            rhs
            rhs
            rhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            rhs
            rhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            rhs
            rhs
            lhs
            erw [← hfp']
          conv_rhs =>
            rhs
            rhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            rhs
            lhs
            erw [hw']
          conv_rhs =>
            rhs
            rhs
            lhs
            lhs
            erw [hsourceIso]
          conv_rhs =>
            rhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            lhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            lhs
            lhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            lhs
            lhs
            lhs
            erw [hpFstSlide]
          conv_rhs =>
            rhs
            lhs
            lhs
            erw [Category.id_comp]
          conv_rhs =>
            rhs
            erw [Category.assoc]
          conv_rhs =>
            rhs
            erw [Category.assoc]
          conv_rhs =>
            rhs
            rhs
            rhs
            erw [← Category.assoc]
          conv_rhs =>
            rhs
            rhs
            erw [← Category.assoc]
          rfl }
  exact ⟨hmod⟩

end HodgeAtoms.Stack

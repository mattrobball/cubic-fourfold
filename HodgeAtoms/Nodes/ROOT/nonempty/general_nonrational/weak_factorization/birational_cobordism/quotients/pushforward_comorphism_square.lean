module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace

/-!
Naturality of the comorphism, pushed forward to a common target, along a
commutative square of schemes over that target whose vertical arrows are
isomorphisms.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Pullback of functions along the top of a commutative square of schemes over `Q`,
pushed forward to `Q`, commutes with transport along the vertical isomorphisms.

The two vertical arrows `φ` and `η` are isomorphisms. The top square commutes,
both ways from `W` and from `P` down to `Q` commute with those vertical arrows,
and `h` (resp. `h'`) is identified with the composite `σ ≫ π` (resp. `σ' ≫ π'`). -/
@[blueprint "pushforward_comorphism_square"]
theorem pushforwardComorphism_square
    {P P' W W' Q : Scheme.{u}}
    (φ : P ⟶ P') (η : W ⟶ W')
    (σ : P ⟶ W) (σ' : P' ⟶ W')
    (π : W ⟶ Q) (π' : W' ⟶ Q)
    (h : P ⟶ Q) (h' : P' ⟶ Q)
    (hσ : σ ≫ η = φ ≫ σ')
    (hπ : π = η ≫ π')
    (ee : σ ≫ π = h)
    (e' : σ' ≫ π' = h')
    (hh : h = φ ≫ h')
    [IsIso φ] [IsIso η] :
    let A : TopCat.Sheaf CommRingCat Q.toPresheafedSpace.carrier :=
      (TopCat.Sheaf.pushforward CommRingCat π.base).obj W.sheaf
    let A' : TopCat.Sheaf CommRingCat Q.toPresheafedSpace.carrier :=
      (TopCat.Sheaf.pushforward CommRingCat π'.base).obj W'.sheaf
    let B : TopCat.Sheaf CommRingCat Q.toPresheafedSpace.carrier :=
      (TopCat.Sheaf.pushforward CommRingCat h.base).obj P.sheaf
    let B' : TopCat.Sheaf CommRingCat Q.toPresheafedSpace.carrier :=
      (TopCat.Sheaf.pushforward CommRingCat h'.base).obj P'.sheaf
    let E : (TopCat.Sheaf.pushforward CommRingCat (σ ≫ π).base).obj P.sheaf = B :=
      congrArg (fun f : P ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) ee
    let E' : (TopCat.Sheaf.pushforward CommRingCat (σ' ≫ π').base).obj P'.sheaf = B' :=
      congrArg (fun f : P' ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj P'.sheaf) e'
    let σC : W.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat σ.base).obj P.sheaf := ⟨σ.c⟩
    let σC' : W'.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat σ'.base).obj P'.sheaf := ⟨σ'.c⟩
    let a : A ⟶ B :=
      (TopCat.Sheaf.pushforward CommRingCat π.base).map σC ≫ eqToHom E
    let a' : A' ⟶ B' :=
      (TopCat.Sheaf.pushforward CommRingCat π'.base).map σC' ≫ eqToHom E'
    let hA : A =
        (TopCat.Sheaf.pushforward CommRingCat π'.base).obj
          ((TopCat.Sheaf.pushforward CommRingCat η.base).obj W.sheaf) :=
      congrArg (fun f : W ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj W.sheaf) hπ
    let hB : B =
        (TopCat.Sheaf.pushforward CommRingCat h'.base).obj
          ((TopCat.Sheaf.pushforward CommRingCat φ.base).obj P.sheaf) :=
      congrArg (fun f : P ⟶ Q =>
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) hh
    -- Instance `inv` (via `c_isIso_of_iso`); one elaboration so proof terms match.
    let ηInvC := inv η.c
    let φInvC := inv φ.c
    let α : A ⟶ A' :=
      eqToHom hA ≫
        (TopCat.Sheaf.pushforward CommRingCat π'.base).map ⟨ηInvC⟩
    let β : B ⟶ B' :=
      eqToHom hB ≫
        (TopCat.Sheaf.pushforward CommRingCat h'.base).map ⟨φInvC⟩
    a ≫ β = α ≫ a' := by
  obtain rfl := hπ
  obtain rfl := ee
  obtain rfl := e'
  apply Sheaf.hom_ext
  -- Prefer rw over simp (sheaf/presheaf transparency trap).
  have comp_hom {X Y Z : TopCat.Sheaf CommRingCat.{u} Q.toPresheafedSpace.carrier}
      (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl
  have map_hom {X Y : TopCat} (f : X ⟶ Y)
      {F G : TopCat.Sheaf CommRingCat.{u} X} (m : F ⟶ G) :
      ((TopCat.Sheaf.pushforward CommRingCat.{u} f).map m).hom =
        (TopCat.Presheaf.pushforward CommRingCat.{u} f).map m.hom :=
    TopCat.Sheaf.pushforward_map f m
  have eqToHom_hom {X Y : TopCat.Sheaf CommRingCat.{u} Q.toPresheafedSpace.carrier} (e : X = Y) :
      (eqToHom e).hom = eqToHom (congrArg (fun F => F.obj) e) := by
    cases e
    rfl
  have congrArg_refl {α : Type u} {β : Type (u + 1)} (f : α → β) (a : α) :
      congrArg f (Eq.refl a) = Eq.refl (f a) := rfl
  have eqToHom_rfl_sheaf_hom
      {X : TopCat.Sheaf CommRingCat.{u} Q.toPresheafedSpace.carrier} :
      (eqToHom (Eq.refl X)).hom = 𝟙 X.obj := rfl
  repeat rw [comp_hom]
  repeat rw [map_hom]
  have hP := congrArg_refl
    (fun f : P ⟶ Q => (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj P.sheaf)
    (σ ≫ η ≫ π')
  have hW := congrArg_refl
    (fun f : W ⟶ Q => (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj W.sheaf)
    (η ≫ π')
  have hP' := congrArg_refl
    (fun f : P' ⟶ Q => (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj P'.sheaf)
    (σ' ≫ π')
  rw [hP, hW, hP']
  -- Delete reflexive eqToHom.hom via erw (rw can hit the transparency trap).
  erw [eqToHom_rfl_sheaf_hom, eqToHom_rfl_sheaf_hom, eqToHom_rfl_sheaf_hom]
  erw [Category.id_comp, Category.comp_id, Category.comp_id]
  -- Goal (presheaf level, one eqToHom along hh remaining):
  -- push(η≫π').map ⟨σ.c⟩.hom ≫ eqToHom(hh).hom ≫ push(σ'≫π').map ⟨inv φ.c⟩.hom
  --   = push(π').map ⟨inv η.c⟩.hom ≫ push(π').map ⟨σ'.c⟩.hom
  -- Forget sheaf eqToHom to presheaf eqToHom (local lemma; no cases on hh).
  erw [eqToHom_hom]
  -- Bind inverses once (inv is sealed; re-elaboration would mint a non-defeq term).
  let ηinv := inv η.c
  let φinv := inv φ.c
  -- Comorphism of composites via LRS (rfl) + Scheme.Hom.comp_toLRSHom (rfl).
  have Lc : (σ ≫ η).c =
      η.c ≫ (TopCat.Presheaf.pushforward CommRingCat η.base).map σ.c := by
    simpa [Scheme.Hom.comp_toLRSHom] using
      LocallyRingedSpace.comp_c σ.toLRSHom η.toLRSHom
  have Rc : (φ ≫ σ').c =
      σ'.c ≫ (TopCat.Presheaf.pushforward CommRingCat σ'.base).map φ.c := by
    simpa [Scheme.Hom.comp_toLRSHom] using
      LocallyRingedSpace.comp_c φ.toLRSHom σ'.toLRSHom
  have c_transport {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g) :
      f.c ≫ eqToHom (congrArg (fun h : X ⟶ Y =>
        (TopCat.Presheaf.pushforward CommRingCat h.base).obj X.presheaf) e) = g.c := by
    subst e
    erw [Category.comp_id]
  -- Square at W': cancel η.c on the left of the transported composite law.
  have sq :
      (TopCat.Presheaf.pushforward CommRingCat η.base).map σ.c ≫
          eqToHom (congrArg (fun f : P ⟶ W' =>
            (TopCat.Presheaf.pushforward CommRingCat f.base).obj P.presheaf) hσ) =
        ηinv ≫ σ'.c ≫
          (TopCat.Presheaf.pushforward CommRingCat σ'.base).map φ.c := by
    have t := c_transport hσ
    have t' :
        (η.c ≫ (TopCat.Presheaf.pushforward CommRingCat η.base).map σ.c) ≫
            eqToHom (congrArg (fun f : P ⟶ W' =>
              (TopCat.Presheaf.pushforward CommRingCat f.base).obj P.presheaf) hσ) =
          σ'.c ≫ (TopCat.Presheaf.pushforward CommRingCat σ'.base).map φ.c := by
      rw [← Lc, ← Rc]
      exact t
    have := congrArg (fun u => ηinv ≫ u) t'
    rw [Category.assoc, IsIso.inv_hom_id_assoc] at this
    exact this
  -- Pushforward along a composite base is the iterated push (rfl via Opens.map_comp_eq).
  have push_σ :
      (TopCat.Presheaf.pushforward CommRingCat (η ≫ π').base).map σ.c =
        (TopCat.Presheaf.pushforward CommRingCat π'.base).map
          ((TopCat.Presheaf.pushforward CommRingCat η.base).map σ.c) :=
    rfl
  have push_invφ :
      (TopCat.Presheaf.pushforward CommRingCat (σ' ≫ π').base).map φinv =
        (TopCat.Presheaf.pushforward CommRingCat π'.base).map
          ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map φinv) :=
    rfl
  -- Push sq along π'; expand map of composites by explicit map_comp terms.
  have sq_push0 :=
    congrArg ((TopCat.Presheaf.pushforward CommRingCat π'.base).map) sq
  have map_comp_left :=
    (Functor.map_comp (TopCat.Presheaf.pushforward CommRingCat π'.base)
      ((TopCat.Presheaf.pushforward CommRingCat η.base).map σ.c)
      (eqToHom (congrArg (fun f : P ⟶ W' =>
        (TopCat.Presheaf.pushforward CommRingCat f.base).obj P.presheaf) hσ))).symm
  have map_comp_right1 :=
    Functor.map_comp (TopCat.Presheaf.pushforward CommRingCat π'.base)
      ηinv (σ'.c ≫ (TopCat.Presheaf.pushforward CommRingCat σ'.base).map φ.c)
  have map_comp_right2 :=
    Functor.map_comp (TopCat.Presheaf.pushforward CommRingCat π'.base)
      σ'.c ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map φ.c)
  have sq_push :
      (TopCat.Presheaf.pushforward CommRingCat π'.base).map
            ((TopCat.Presheaf.pushforward CommRingCat η.base).map σ.c) ≫
          (TopCat.Presheaf.pushforward CommRingCat π'.base).map
            (eqToHom (congrArg (fun f : P ⟶ W' =>
              (TopCat.Presheaf.pushforward CommRingCat f.base).obj P.presheaf) hσ)) =
        (TopCat.Presheaf.pushforward CommRingCat π'.base).map ηinv ≫
          (TopCat.Presheaf.pushforward CommRingCat π'.base).map σ'.c ≫
            (TopCat.Presheaf.pushforward CommRingCat π'.base).map
              ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map φ.c) := by
    refine Eq.trans map_comp_left ?_
    refine Eq.trans sq_push0 ?_
    refine Eq.trans map_comp_right1 ?_
    exact congrArg _ map_comp_right2
  have cancel_φ :
      (TopCat.Presheaf.pushforward CommRingCat π'.base).map
            ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map φ.c) ≫
          (TopCat.Presheaf.pushforward CommRingCat π'.base).map
            ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map φinv) =
        𝟙 _ := by
    have h1 : φ.c ≫ inv φ.c = 𝟙 _ := IsIso.hom_inv_id _
    have h2 :=
      congrArg ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map) h1
    rw [Functor.map_comp] at h2
    have h2' :=
      h2.trans ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map_id _)
    have h3 :=
      congrArg ((TopCat.Presheaf.pushforward CommRingCat π'.base).map) h2'
    rw [Functor.map_comp] at h3
    exact h3.trans ((TopCat.Presheaf.pushforward CommRingCat π'.base).map_id _)
  have map_eq :
      eqToHom (congrArg (fun F => F.obj)
          (congrArg (fun f : P ⟶ Q =>
            (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) hh)) =
        (TopCat.Presheaf.pushforward CommRingCat π'.base).map
          (eqToHom (congrArg (fun f : P ⟶ W' =>
            (TopCat.Presheaf.pushforward CommRingCat f.base).obj P.presheaf) hσ)) := by
    rw [eqToHom_map (TopCat.Presheaf.pushforward CommRingCat π'.base)]
    congr 1
  -- Strip ⟨t⟩.hom wrappers (defeq to t) so push_σ/push_invφ match.
  change
    (TopCat.Presheaf.pushforward CommRingCat (η ≫ π').base).map σ.c ≫
        eqToHom (congrArg (fun F => F.obj)
          (congrArg (fun f : P ⟶ Q =>
            (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) hh)) ≫
          (TopCat.Presheaf.pushforward CommRingCat (σ' ≫ π').base).map φinv =
      (TopCat.Presheaf.pushforward CommRingCat π'.base).map ηinv ≫
        (TopCat.Presheaf.pushforward CommRingCat π'.base).map σ'.c
  rw [push_σ, push_invφ]
  have key :
      (TopCat.Presheaf.pushforward CommRingCat π'.base).map
            ((TopCat.Presheaf.pushforward CommRingCat η.base).map σ.c) ≫
          (TopCat.Presheaf.pushforward CommRingCat π'.base).map
            (eqToHom (congrArg (fun f : P ⟶ W' =>
              (TopCat.Presheaf.pushforward CommRingCat f.base).obj P.presheaf) hσ)) ≫
            (TopCat.Presheaf.pushforward CommRingCat π'.base).map
              ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map φinv) =
        (TopCat.Presheaf.pushforward CommRingCat π'.base).map ηinv ≫
          (TopCat.Presheaf.pushforward CommRingCat π'.base).map σ'.c := by
    have hcancel :=
      congrArg
        (fun u => u ≫
          (TopCat.Presheaf.pushforward CommRingCat π'.base).map
            ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map φinv))
        sq_push
    -- hcancel: (a ≫ e) ≫ φinv = (ηinv ≫ σ' ≫ φ) ≫ φinv
    -- Reassociate both sides (nth_rw: first hit may be the RHS).
    rw [Category.assoc] at hcancel
    rw [Category.assoc] at hcancel
    -- Now: a ≫ e ≫ φinv = ηinv ≫ σ' ≫ φ ≫ φinv
    rw [cancel_φ, Category.comp_id] at hcancel
    exact hcancel
  exact
    Eq.trans
      (congrArg
        (fun t =>
          (TopCat.Presheaf.pushforward CommRingCat π'.base).map
              ((TopCat.Presheaf.pushforward CommRingCat η.base).map σ.c) ≫
            t ≫
              (TopCat.Presheaf.pushforward CommRingCat π'.base).map
                ((TopCat.Presheaf.pushforward CommRingCat σ'.base).map φinv))
        map_eq)
      key

end HodgeAtoms

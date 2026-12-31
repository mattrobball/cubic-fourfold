module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The induced functor on fibres is full when `c` is a monomorphism and `j` is fibrewise fully
faithful. -/
theorem pullbackCommFunctor_full {C U S : Scheme.{u}} {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U) [Mono c]
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor) (b : Scheme.{u}ᵒᵖ)
    (hj : ((j.app ⟨b⟩).toFunctor).Full ∧ ((j.app ⟨b⟩).toFunctor).Faithful) :
    (pullbackCommFunctor c m a j e s b).Full := by
  have : ((j.app ⟨b⟩).toFunctor).Full := hj.1
  have : ((j.app ⟨b⟩).toFunctor).Faithful := hj.2
  refine ⟨?_⟩
  intro x y ψ
  let cStrong : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map c)
  have hxy : x.fst.down.as ≫ c = y.fst.down.as ≫ c :=
    Discrete.eq_of_hom ψ.fst
  have hfst : x.fst.down.as = y.fst.down.as := (cancel_mono c).mp hxy
  refine ⟨{ fst := eqToHom (ULift.ext (Discrete.ext hfst))
            snd := ψ.snd
            w := by
              let eApp : Pseudofunctor.StrongTrans.app (m ≫ j)
                    (⟨b⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ≅
                  Pseudofunctor.StrongTrans.app
                    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
                    (⟨b⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) :=
                ⟨e.hom.as.app ⟨b⟩, e.inv.as.app ⟨b⟩,
                  congrArg (fun k => k.as.app ⟨b⟩) e.hom_inv_id,
                  congrArg (fun k => k.as.app ⟨b⟩) e.inv_hom_id⟩
              let EI := Cat.Hom.toNatIso eApp
              have hψfst : (cStrong.app ⟨b⟩).toFunctor.map
                    (eqToHom (ULift.ext (Discrete.ext hfst))) = ψ.fst :=
                Subsingleton.elim
                  (α := ((cStrong.app ⟨b⟩).toFunctor.obj x.fst).down ⟶
                    ((cStrong.app ⟨b⟩).toFunctor.obj y.fst).down) _ _
              have hnat2 : ((m.app ⟨b⟩).toFunctor ⋙ (j.app ⟨b⟩).toFunctor).map
                    (eqToHom (ULift.ext (Discrete.ext hfst))) ≫ NatTrans.app EI.hom y.fst =
                  NatTrans.app EI.hom x.fst ≫ ((a.app ⟨b⟩).toFunctor).map ψ.fst := by
                have h2 : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a).app
                        ⟨b⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hfst))) =
                    ((a.app ⟨b⟩).toFunctor).map ψ.fst := by
                  exact congrArg ((a.app ⟨b⟩).toFunctor.map) hψfst
                exact (rfl : ((m.app ⟨b⟩).toFunctor ⋙ (j.app ⟨b⟩).toFunctor).map
                      (eqToHom (ULift.ext (Discrete.ext hfst))) ≫ NatTrans.app EI.hom y.fst =
                    ((m ≫ j).app ⟨b⟩).toFunctor.map
                        (eqToHom (ULift.ext (Discrete.ext hfst))) ≫
                      NatTrans.app EI.hom y.fst).trans
                  ((NatTrans.naturality EI.hom _).trans (by erw [h2]; rfl))
              have hconj : ((j.app ⟨b⟩).toFunctor).map
                    ((m.app ⟨b⟩).toFunctor.map
                      (eqToHom (ULift.ext (Discrete.ext hfst)))) =
                  (NatTrans.app EI.hom x.fst) ≫ (((a.app ⟨b⟩).toFunctor).map ψ.fst ≫
                    (NatTrans.app EI.inv y.fst)) := by
                have hh : (NatTrans.app EI.hom y.fst) ≫ (NatTrans.app EI.inv y.fst) = 𝟙 _ :=
                  Cat.Hom.hom_inv_id_toNatTrans_app eApp y.fst
                erw [show ((j.app ⟨b⟩).toFunctor).map
                      ((m.app ⟨b⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hfst)))) =
                    ((m.app ⟨b⟩).toFunctor ⋙ (j.app ⟨b⟩).toFunctor).map
                      (eqToHom (ULift.ext (Discrete.ext hfst))) from rfl,
                  ← Category.comp_id (((m.app ⟨b⟩).toFunctor ⋙
                      (j.app ⟨b⟩).toFunctor).map (eqToHom (ULift.ext (Discrete.ext hfst)))),
                  ← hh, ← Category.assoc, hnat2, Category.assoc]
                rfl
              have hψw := ψ.w
              have hJy : ((pullbackCommFunctor c m a j e s b).obj y).iso.hom =
                  NatTrans.app EI.inv y.fst ≫ ((j.app ⟨b⟩).toFunctor).map y.iso.hom := rfl
              have hJx : ((pullbackCommFunctor c m a j e s b).obj x).iso.hom =
                  NatTrans.app EI.inv x.fst ≫ ((j.app ⟨b⟩).toFunctor).map x.iso.hom := rfl
              have hhx : (NatTrans.app EI.hom x.fst) ≫ (NatTrans.app EI.inv x.fst) = 𝟙 _ :=
                Cat.Hom.hom_inv_id_toNatTrans_app eApp x.fst
              apply ((j.app ⟨b⟩).toFunctor).map_injective
              erw [Functor.map_comp, hconj]
              erw [Category.assoc, Category.assoc]
              erw [← hJy, hψw, hJx, ← Category.assoc, ← Category.assoc, hhx,
                Category.id_comp, Functor.map_comp]
              rfl }, ?_⟩
  apply Limits.CategoricalPullback.hom_ext
  · show (cStrong.app ⟨b⟩).toFunctor.map
        (eqToHom (ULift.ext (Discrete.ext hfst))) = ψ.fst
    exact Subsingleton.elim
      (α := ((cStrong.app ⟨b⟩).toFunctor.obj x.fst).down ⟶
        ((cStrong.app ⟨b⟩).toFunctor.obj y.fst).down) _ _
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The induced functor on fibres is faithful. -/
theorem pullbackCommFunctor_faithful {C U S : Scheme.{u}} {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor) (b : Scheme.{u}ᵒᵖ) :
    (pullbackCommFunctor c m a j e s b).Faithful := by
  refine ⟨?_⟩
  intro x y φ ψ h
  apply Limits.CategoricalPullback.hom_ext
  · exact Subsingleton.elim (α := x.fst.down ⟶ y.fst.down) _ _
  · exact congrArg (fun θ => θ.snd) h

set_option backward.isDefEq.respectTransparency false in
/-- Identification of the value of the induced functor on an object with a given triple. -/
theorem pullbackCommFunctor_objIso {C U S : Scheme.{u}} {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor) (b : Scheme.{u}ᵒᵖ)
    (x : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor)
    (f : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩)
    (θ : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map c)).app ⟨b⟩).toFunctor.obj x.fst ≅ f)
    (ψ : (a.app ⟨b⟩).toFunctor.obj f ≅ ((s ≫ j).app ⟨b⟩).toFunctor.obj x.snd)
    (hw : (e.hom.as.app ⟨b⟩).toNatTrans.app x.fst ≫
        ((a.app ⟨b⟩).toFunctor.map θ.hom ≫ ψ.hom) =
      (j.app ⟨b⟩).toFunctor.map x.iso.hom) :
    Nonempty ((pullbackCommFunctor c m a j e s b).obj x ≅
      { fst := f, snd := x.snd, iso := ψ }) := by
  have hinv : (e.inv.as.app ⟨b⟩).toNatTrans.app x.fst ≫
      (e.hom.as.app ⟨b⟩).toNatTrans.app x.fst = 𝟙 _ :=
    congrArg (fun k => (k.as.app ⟨b⟩).toNatTrans.app x.fst) e.inv_hom_id
  have key : ((pullbackCommFunctor c m a j e s b).obj x).iso.hom =
      (e.inv.as.app ⟨b⟩).toNatTrans.app x.fst ≫ (j.app ⟨b⟩).toFunctor.map x.iso.hom := rfl
  have main : (a.app ⟨b⟩).toFunctor.map θ.hom ≫ ψ.hom =
      ((pullbackCommFunctor c m a j e s b).obj x).iso.hom := by
    rw [key, ← hw]
    erw [← Category.assoc, hinv, Category.id_comp]
  refine ⟨Limits.CategoricalPullback.mkIso θ (Iso.refl _) ?_⟩
  refine main.trans ?_
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the chart pullback functor: the functor induced by a 2-commutative square on
categorical pullback fibres is natural in the test scheme. -/
private noncomputable def pullbackCommFunctor_naturality {C U S : Scheme.{u}}
  {G₁ G₂ : StackInGroupoids.{u}}
  (c : C ⟶ U)
  (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
  (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
  (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
  (e : m ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
  (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
  {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
  TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := (schemeStack C).toSchPseudofunctor)
      (H := G₁.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor) m s u ⋙
      pullbackCommFunctor c m a j e s b' ≅
    pullbackCommFunctor c m a j e s b ⋙
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := (schemeStack U).toSchPseudofunctor)
        (H := G₂.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor) a (s ≫ j) u := by
  let J (b : Scheme.{u}ᵒᵖ) := pullbackCommFunctor c m a j e s b
  let cStrong : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map c)
  let js : (schemeStack S).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor := s ≫ j
  have thinDiscrete : ∀ (Q : SchemePresheaf.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj b) (k l : x ⟶ y), k = l := by
    intro Q b x y k l
    let x' : ULift.{u + 1} (Discrete (Q.obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete (Q.obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  refine NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso
    ((Cat.Hom.toNatIso (cStrong.naturality u.toLoc)).app x.fst)
    (Iso.refl _)
    (by
      have hmap_iso : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
          (z : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := F) (H := G) (G := H) f g u).obj z).iso.hom =
            (f.naturality u.toLoc).hom.toNatTrans.app z.fst ≫
              (G.map u.toLoc).toFunctor.map z.iso.hom ≫
                (g.naturality u.toLoc).inv.toNatTrans.app z.snd := by
        intro F G H f g z
        rfl
      have he_nat := congrArg (fun t => t.toNatTrans.app x.fst)
        (e.inv.as.naturality u.toLoc)
      have hj_nat := (Cat.Hom.toNatIso (j.naturality u.toLoc)).hom.naturality x.iso.hom
      have hjs_inv : (js.naturality u.toLoc).inv.toNatTrans.app x.snd =
          (j.naturality u.toLoc).inv.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd) ≫
            (j.app ⟨b'⟩).toFunctor.map ((s.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
        change ((s ≫ j).naturality u.toLoc).inv.toNatTrans.app x.snd = _
        simp [Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
      have hjj : (j.naturality u.toLoc).hom.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd) ≫
          (j.naturality u.toLoc).inv.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd) = 𝟙 _ :=
        Cat.Hom.hom_inv_id_toNatTrans_app (j.naturality u.toLoc) _
      dsimp only [Functor.comp_obj, J, pullbackCommFunctor, Iso.refl_hom, Iso.trans_hom,
        Iso.symm_hom, Functor.mapIso_hom]
      erw [(js.app ⟨b'⟩).toFunctor.map_id, Category.comp_id,
        hmap_iso a js ((J b).obj x), hmap_iso m s x]
      dsimp only [J, pullbackCommFunctor, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      erw [(G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map_comp,
        (j.app ⟨b'⟩).toFunctor.map_comp, (j.app ⟨b'⟩).toFunctor.map_comp]
      have he_nat' :
          (a.app ⟨b'⟩).toFunctor.map ((cStrong.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
            (a.naturality u.toLoc).hom.toNatTrans.app ((cStrong.app ⟨b⟩).toFunctor.obj x.fst) ≫
            (G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((e.inv.as.app ⟨b⟩).toNatTrans.app x.fst) =
          (e.inv.as.app ⟨b'⟩).toNatTrans.app
              (((schemeStack C).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
            (j.app ⟨b'⟩).toFunctor.map ((m.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
            (j.naturality u.toLoc).hom.toNatTrans.app ((m.app ⟨b⟩).toFunctor.obj x.fst) := by
        have h := he_nat.symm
        simpa [cStrong, Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
          Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
          Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax, Category.assoc] using h
      calc
        (a.app ⟨b'⟩).toFunctor.map ((cStrong.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
            (a.naturality u.toLoc).hom.toNatTrans.app ((cStrong.app ⟨b⟩).toFunctor.obj x.fst) ≫
            ((G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((e.inv.as.app ⟨b⟩).toNatTrans.app x.fst) ≫
              (G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((j.app ⟨b⟩).toFunctor.map x.iso.hom)) ≫
            (js.naturality u.toLoc).inv.toNatTrans.app x.snd
          = ((e.inv.as.app ⟨b'⟩).toNatTrans.app
                (((schemeStack C).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
              (j.app ⟨b'⟩).toFunctor.map ((m.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
              (j.naturality u.toLoc).hom.toNatTrans.app ((m.app ⟨b⟩).toFunctor.obj x.fst)) ≫
            (G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((j.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
            (js.naturality u.toLoc).inv.toNatTrans.app x.snd := by
              have h := congrArg
                (fun k => k ≫
                  (G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((j.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
                  (js.naturality u.toLoc).inv.toNatTrans.app x.snd) he_nat'
              simpa only [Category.assoc] using h
        _ = (e.inv.as.app ⟨b'⟩).toNatTrans.app
                (((schemeStack C).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
              (j.app ⟨b'⟩).toFunctor.map ((m.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
              (j.app ⟨b'⟩).toFunctor.map
                ((G₁.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
              ((j.naturality u.toLoc).hom.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd) ≫
                (j.naturality u.toLoc).inv.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd)) ≫
              (j.app ⟨b'⟩).toFunctor.map ((s.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
                simp only [Category.assoc]
                rw [← Category.assoc ((j.naturality u.toLoc).hom.toNatTrans.app _)]
                erw [← hj_nat]
                rw [Category.assoc, hjs_inv]
                erw [← Category.assoc ((j.naturality u.toLoc).hom.toNatTrans.app _)]
                rfl
        _ = _ := by
                erw [hjj, Category.id_comp]
                rfl))
    (fun {x y} φ => by
      apply Limits.CategoricalPullback.hom_ext
      · exact thinDiscrete (yoneda.obj U) ⟨b'⟩ _ _ _ _
      · exact thinDiscrete (yoneda.obj S) ⟨b'⟩ _ _ _ _)

/-- If the induced functor on fibres is an equivalence, a representation of the fibre product along
`a` gives one along `m`, with matching points and the same dimensions. -/
theorem pullbackCommFunctor_exists_spaceRep {C U S : Scheme.{u}}
    {G₁ G₂ : StackInGroupoids.{u}} (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (hEquiv : ∀ b : Scheme.{u}ᵒᵖ, (pullbackCommFunctor c m a j e s b).IsEquivalence)
    (R : SpaceRep a (s ≫ j)) (b : Scheme.{u}ᵒᵖ) (z : b.unop ⟶ C)
    (y : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩)
    (φ : (m.app ⟨b⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) b).symm z) ≅
      (s.app ⟨b⟩).toFunctor.obj y) :
    ∃ (φ' : (a.app ⟨b⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm (z ≫ c)) ≅
        ((s ≫ j).app ⟨b⟩).toFunctor.obj y)
      (R' : SpaceRep m s) (ξ : R.space.obj b) (ξ' : R'.space.obj b),
      Nonempty ((R.equiv b).obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := R.space) b).symm ξ) ≅
        { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).symm (z ≫ c)
          snd := y, iso := φ' }) ∧
      Nonempty ((R'.equiv b).obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := R'.space) b).symm ξ') ≅
        { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) b).symm z
          snd := y, iso := φ }) ∧
      ∀ (hb : IsSpecOfField b.unop) (n : ℕ),
        HasSpaceDimensionAt R.space (Points.mk ⟨b.unop, hb, ξ⟩) n →
          HasSpaceDimensionAt R'.space (Points.mk ⟨b.unop, hb, ξ'⟩) n := by
  let E := fun b : Scheme.{u}ᵒᵖ =>
    letI := hEquiv b
    (pullbackCommFunctor c m a j e s b).asEquivalence
  let natInv := fun {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') =>
    (Functor.leftUnitor (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (s ≫ j) u ⋙
        (E b').inverse)).symm ≪≫
      Functor.isoWhiskerRight (E b).counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (E b).inverse
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (pullbackCommFunctor_naturality c m a j e s u).symm
            (E b').inverse ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (E b').unitIso.symm ≪≫
          Functor.rightUnitor _)
  let R' : SpaceRep m s :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ (E b).inverse
      isEquivalence := fun b => by
        have : (R.equiv b).IsEquivalence := R.isEquivalence b
        have : ((E b).inverse).IsEquivalence := (E b).isEquivalence_inverse
        infer_instance
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (E b').inverse ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (natInv u) ≪≫
          (Functor.associator _ _ _).symm }
  let t : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
    { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) b).symm z
      snd := y, iso := φ }
  have := R.isEquivalence b
  let α := (R.equiv b).objObjPreimageIso ((pullbackCommFunctor c m a j e s b).obj t)
  exact ⟨((pullbackCommFunctor c m a j e s b).obj t).iso, R',
    pt R.space ((R.equiv b).objPreimage ((pullbackCommFunctor c m a j e s b).obj t)),
    pt R.space ((R.equiv b).objPreimage ((pullbackCommFunctor c m a j e s b).obj t)),
    ⟨α⟩, ⟨(E b).inverse.mapIso α ≪≫ (E b).unitIso.symm.app t⟩, fun _ _ h => h⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste

/-!
# Germ formulas for the stalk ring maps of a square of ringed topoi

The stalk ring maps produced by the germ law on section pairs, written as formulas on the
underlying sheaves of sets, and the resulting compatibility of `α`, `ε`, `ε'` and `β`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The stalk of the counit of a geometric morphism, at the germ of the transpose of a ring map,
is the stalk of that ring map at the germ. -/
private theorem counitGerm_eq
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) {B : Sheaf J CommRingCat.{w}} {W' : Sheaf K CommRingCat.{w}}
    (p : K.Point.{w}) (q : J.Point.{w})
    (e : q.sheafFiber (A := Type w) ≅ f.L ⋙ p.sheafFiber (A := Type w))
    (c : (Sheaf.ringedInverseImage f).obj B ⟶ W')
    (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)) :
    (p.sheafFiber (A := Type w)).map
        (f.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj W'))
        (e.hom.app (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W'))
          (q.toPresheafFiber V y
            (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W')).obj
            (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv
              B W' c).hom.app (op V) r))) =
      (p.sheafFiber (A := Type w)).map ((sheafCompose K (forget CommRingCat.{w})).map c)
        (e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj B)
          (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r)) := by
  let X := (sheafCompose J (forget CommRingCat.{w})).obj B
  let Fsh := (sheafCompose K (forget CommRingCat.{w})).obj W'
  let m : f.L.obj X ⟶ Fsh := (sheafCompose K (forget CommRingCat.{w})).map c
  have hforget := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget f B W' c
  have h1 : (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv
        B W' c).hom.app (op V) r) = (f.adj.homEquiv X Fsh m).hom.app (op V) r :=
    congrArg (fun k => k.hom.app (op V) r) hforget
  have h2 : q.toPresheafFiber V y (f.R.obj Fsh).obj ((f.adj.homEquiv X Fsh m).hom.app (op V) r) =
      (q.sheafFiber (A := Type w)).map (f.adj.homEquiv X Fsh m)
        (q.toPresheafFiber V y X.obj r) :=
    (q.toPresheafFiber_naturality_apply (f.adj.homEquiv X Fsh m).hom V y r).symm
  have h3 : e.hom.app (f.R.obj Fsh) ((q.sheafFiber (A := Type w)).map
      (f.adj.homEquiv X Fsh m) (q.toPresheafFiber V y X.obj r)) =
      (p.sheafFiber (A := Type w)).map (f.L.map (f.adj.homEquiv X Fsh m))
        (e.hom.app X (q.toPresheafFiber V y X.obj r)) :=
    ConcreteCategory.congr_hom (e.hom.naturality (f.adj.homEquiv X Fsh m))
      (q.toPresheafFiber V y X.obj r)
  have h4 : f.L.map (f.adj.homEquiv X Fsh m) ≫ f.adj.counit.app Fsh = m :=
    (f.adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  rw [h1, h2, h3]
  have h8 : (p.sheafFiber (A := Type w)).map (f.adj.counit.app Fsh)
      ((p.sheafFiber (A := Type w)).map (f.L.map (f.adj.homEquiv X Fsh m))
        (e.hom.app X (q.toPresheafFiber V y X.obj r))) =
      (p.sheafFiber (A := Type w)).map (f.L.map (f.adj.homEquiv X Fsh m) ≫ f.adj.counit.app Fsh)
        (e.hom.app X (q.toPresheafFiber V y X.obj r)) := by
    rw [Functor.map_comp]
    rfl
  exact h8.trans (congrArg (fun k => (p.sheafFiber (A := Type w)).map k
    (e.hom.app X (q.toPresheafFiber V y X.obj r))) h4)

/-- A stalk ring map given by the germ law on sections is, on underlying sets, the stalk of the
ring map `c` after the identification of stalk functors. -/
theorem stalkRingMap_compIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) {B : Sheaf J CommRingCat.{w}} {W' : Sheaf K CommRingCat.{w}}
    (p : K.Point.{w}) (q : J.Point.{w})
    (e : q.sheafFiber (A := Type w) ≅ f.L ⋙ p.sheafFiber (A := Type w))
    (c : (Sheaf.ringedInverseImage f).obj B ⟶ W')
    (α : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj W'.obj)
    (hα : ∀ (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
      α ((q.toPresheafFiber V y B.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app W'.obj
          ((p.sheafFiber (A := Type w)).map
            (f.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj W'))
            (e.hom.app (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W'))
              (q.toPresheafFiber V y
                (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv
                  B W' c).hom.app (op V) r)))))
    (x : (q.sheafFiber (A := Type w)).obj ((sheafCompose J (forget CommRingCat.{w})).obj B)) :
    α ((q.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B.obj x) =
      (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app W'.obj
        ((p.sheafFiber (A := Type w)).map ((sheafCompose K (forget CommRingCat.{w})).map c)
          (e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj B) x)) := by
  obtain ⟨V, y, r, rfl⟩ := q.toPresheafFiber_jointly_surjective
    (P := ((sheafCompose J (forget CommRingCat.{w})).obj B).obj) x
  have h7 := ConcreteCategory.congr_hom
    (q.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) V y B.obj) r
  refine (congrArg α h7).trans ((hα V y r).trans ?_)
  exact congrArg _ (counitGerm_eq f p q e c V y r)

/-- The stalk equivalence with the inverse image ring sheaf, given by the germ law on sections,
is on underlying sets the identification of stalk functors. -/
theorem inverseImageStalkEquiv_compIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (B : Sheaf J CommRingCat.{w})
    (p : K.Point.{w}) (q : J.Point.{w})
    (e : q.sheafFiber (A := Type w) ≅ f.L ⋙ p.sheafFiber (A := Type w))
    (ε : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj ≃+*
        (p.presheafFiber (A := CommRingCat.{w})).obj ((Sheaf.ringedInverseImage f).obj B).obj)
    (hε : ∀ {W' : Sheaf K CommRingCat.{w}} (c : (Sheaf.ringedInverseImage f).obj B ⟶ W')
        (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
        ((p.presheafFiber (A := CommRingCat.{w})).map c.hom).hom
            (ε ((q.toPresheafFiber V y B.obj).hom r)) =
          (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app W'.obj
            ((p.sheafFiber (A := Type w)).map
              (f.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj W'))
              (e.hom.app (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W'))
                (q.toPresheafFiber V y
                  (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W')).obj
                  (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv
                    B W' c).hom.app (op V) r)))))
    (x : (q.sheafFiber (A := Type w)).obj ((sheafCompose J (forget CommRingCat.{w})).obj B)) :
    ε ((q.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B.obj x) =
      (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app
        ((Sheaf.ringedInverseImage f).obj B).obj
        (e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj B) x) := by
  obtain ⟨V, y, r, rfl⟩ := q.toPresheafFiber_jointly_surjective
    (P := ((sheafCompose J (forget CommRingCat.{w})).obj B).obj) x
  have h7 := ConcreteCategory.congr_hom
    (q.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) V y B.obj) r
  have h1 := (hε (𝟙 _) V y r).trans (congrArg _ (counitGerm_eq f p q e (𝟙 _) V y r))
  let c : (Sheaf.ringedInverseImage f).obj B ⟶ (Sheaf.ringedInverseImage f).obj B := 𝟙 _
  have h2 : ((p.presheafFiber (A := CommRingCat.{w})).map c.hom).hom
        (ε ((q.toPresheafFiber V y B.obj).hom r)) = ε ((q.toPresheafFiber V y B.obj).hom r) :=
    ConcreteCategory.congr_hom ((p.presheafFiber (A := CommRingCat.{w})).map_id _) _
  refine (congrArg ε h7).trans (h2.symm.trans (h1.trans (congrArg _ ?_)))
  rw [CategoryTheory.Functor.map_id]
  exact ConcreteCategory.congr_hom ((p.sheafFiber (A := Type w)).map_id _) _

/-- The two stalk ring maps around a square of ringed topoi commute once the two routes agree
on the underlying germ. -/
theorem alpha_eps_eq_eps_beta
    {C D C' D' : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (d : Sheaf.RingedToposMorphism R S) (gZ : Sheaf.RingedToposMorphism R' S')
    (q : Sheaf.RingedToposMorphism R R') (pr : Sheaf.RingedToposMorphism S S')
    (δ : Sheaf.RingedToposMorphism.Iso (d.comp pr) (q.comp gZ))
    (p : K'.Point.{w}) (pU : K.Point.{w}) (pV : J.Point.{w})
    (pV' : J'.Point.{w}) (pVq : J.Point.{w})
    (eU : pU.sheafFiber (A := Type w) ≅ pr.geometric.L ⋙ p.sheafFiber (A := Type w))
    (eD : pV.sheafFiber (A := Type w) ≅ d.geometric.L ⋙ pU.sheafFiber (A := Type w))
    (eG : pV'.sheafFiber (A := Type w) ≅ gZ.geometric.L ⋙ p.sheafFiber (A := Type w))
    (eQ : pVq.sheafFiber (A := Type w) ≅ q.geometric.L ⋙ pV'.sheafFiber (A := Type w))
    (α : (pU.presheafFiber (A := CommRingCat.{w})).obj ((Sheaf.ringedInverseImage d.geometric).obj R).obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj ((Sheaf.ringedInverseImage gZ.geometric).obj R').obj)
    (hα : ∀ x, α ((pU.presheafFiberCompIso (forget CommRingCat.{w})).hom.app _ x) =
      (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app _
        ((p.sheafFiber (A := Type w)).map ((sheafCompose K' (forget CommRingCat.{w})).map
          (Sheaf.RingedToposMorphism.squareBaseRingMap d gZ q pr δ).1)
          (eU.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage d.geometric).obj R)) x)))
    (ε : (pV.presheafFiber (A := CommRingCat.{w})).obj R.obj →+*
      (pU.presheafFiber (A := CommRingCat.{w})).obj ((Sheaf.ringedInverseImage d.geometric).obj R).obj)
    (hε : ∀ x, ε ((pV.presheafFiberCompIso (forget CommRingCat.{w})).hom.app _ x) =
      (pU.presheafFiberCompIso (forget CommRingCat.{w})).hom.app
        ((Sheaf.ringedInverseImage d.geometric).obj R).obj
        (eD.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) x))
    (ε' : (pV'.presheafFiber (A := CommRingCat.{w})).obj R'.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj ((Sheaf.ringedInverseImage gZ.geometric).obj R').obj)
    (hε' : ∀ x, ε' ((pV'.presheafFiberCompIso (forget CommRingCat.{w})).hom.app _ x) =
      (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app
        ((Sheaf.ringedInverseImage gZ.geometric).obj R').obj
        (eG.hom.app ((sheafCompose J' (forget CommRingCat.{w})).obj R') x))
    (β : (pVq.presheafFiber (A := CommRingCat.{w})).obj R.obj →+*
      (pV'.presheafFiber (A := CommRingCat.{w})).obj R'.obj)
    (hβ : ∀ x, β ((pVq.presheafFiberCompIso (forget CommRingCat.{w})).hom.app _ x) =
      (pV'.presheafFiberCompIso (forget CommRingCat.{w})).hom.app _
        ((pV'.sheafFiber (A := Type w)).map ((sheafCompose J' (forget CommRingCat.{w})).map
          q.structureMap) (eQ.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) x)))
    (x : (pV.sheafFiber (A := Type w)).obj ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (x' : (pVq.sheafFiber (A := Type w)).obj ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (hx : (p.sheafFiber (A := Type w)).map (δ.toGeometricIso.alpha.hom.app
          ((sheafCompose J (forget CommRingCat.{w})).obj R))
        (eU.hom.app (d.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R))
          (eD.hom.app _ x)) =
      eG.hom.app (q.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R))
        (eQ.hom.app _ x')) :
    α (ε ((pV.presheafFiberCompIso (forget CommRingCat.{w})).hom.app _ x)) =
      ε' (β ((pVq.presheafFiberCompIso (forget CommRingCat.{w})).hom.app _ x')) := by
  have a1 := (congrArg α (hε x)).trans (hα _)
  have b1 := (congrArg ε' (hβ x')).trans (hε' _)
  refine a1.trans (Eq.trans (congrArg _ ?_) b1.symm)
  rw [squareBaseRingMap_forget]
  have hn := ConcreteCategory.congr_hom (eG.hom.naturality
    ((sheafCompose J' (forget CommRingCat.{w})).map q.structureMap)) (eQ.hom.app _ x')
  refine Eq.trans ?_ hn.symm
  have hc := ConcreteCategory.congr_hom ((p.sheafFiber (A := Type w)).map_comp
    (δ.toGeometricIso.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (gZ.geometric.L.map ((sheafCompose J' (forget CommRingCat.{w})).map q.structureMap)))
    (eU.hom.app (d.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R))
          (eD.hom.app _ x))
  refine hc.trans ?_
  exact congrArg _ hx

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.stalk_ring_map_compIso

/-!
# The base square of stalk ring maps

For a square of morphisms of ringed topoi and matched points, the stalk ring maps commute on
every germ of the base ring sheaf that both routes around the square read off from one section.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w v

/-- In a square of morphisms of ringed topoi, let `α`, `β` be stalk ring maps given by the germ
laws, `ε`, `ε'` the stalk equivalences with the inverse image ring sheaves, and `m₁`, `m₂` two
families of germs of the base ring sheaf, each pair read off from one section whose two routes
around the square agree. Then `α (ε (m₁ r)) = ε' (β (m₂ r))`. -/
theorem alpha_eps_eq_eps_beta_of_matched_germs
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
    (hα : ∀ (V : D) (y : pU.fiber.obj V) (r : ((Sheaf.ringedInverseImage d.geometric).obj R).obj.obj (op V)),
      α ((pU.toPresheafFiber V y ((Sheaf.ringedInverseImage d.geometric).obj R).obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app ((Sheaf.ringedInverseImage gZ.geometric).obj R').obj
          ((p.sheafFiber (A := Type w)).map
            (pr.geometric.adj.counit.app ((sheafCompose K' (forget CommRingCat.{w})).obj ((Sheaf.ringedInverseImage gZ.geometric).obj R')))
            (eU.hom.app (pr.geometric.R.obj ((sheafCompose K' (forget CommRingCat.{w})).obj ((Sheaf.ringedInverseImage gZ.geometric).obj R')))
              (pU.toPresheafFiber V y
                (pr.geometric.R.obj ((sheafCompose K' (forget CommRingCat.{w})).obj ((Sheaf.ringedInverseImage gZ.geometric).obj R'))).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction pr.geometric).homEquiv
                  ((Sheaf.ringedInverseImage d.geometric).obj R) ((Sheaf.ringedInverseImage gZ.geometric).obj R') (Sheaf.RingedToposMorphism.squareBaseRingMap d gZ q pr δ).1).hom.app (op V) r)))))
    (ε : (pV.presheafFiber (A := CommRingCat.{w})).obj R.obj ≃+*
      (pU.presheafFiber (A := CommRingCat.{w})).obj ((Sheaf.ringedInverseImage d.geometric).obj R).obj)
    (hε : ∀ {W' : Sheaf K CommRingCat.{w}} (c : (Sheaf.ringedInverseImage d.geometric).obj R ⟶ W')
        (V : C) (y : pV.fiber.obj V) (r : R.obj.obj (op V)),
        ((pU.presheafFiber (A := CommRingCat.{w})).map c.hom).hom
            (ε ((pV.toPresheafFiber V y R.obj).hom r)) =
          (pU.presheafFiberCompIso (forget CommRingCat.{w})).hom.app W'.obj
            ((pU.sheafFiber (A := Type w)).map
              (d.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj W'))
              (eD.hom.app (d.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W'))
                (pV.toPresheafFiber V y
                  (d.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W')).obj
                  (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction d.geometric).homEquiv
                    R W' c).hom.app (op V) r)))))
    (ε' : (pV'.presheafFiber (A := CommRingCat.{w})).obj R'.obj ≃+*
      (p.presheafFiber (A := CommRingCat.{w})).obj ((Sheaf.ringedInverseImage gZ.geometric).obj R').obj)
    (hε' : ∀ {W' : Sheaf K' CommRingCat.{w}} (c : (Sheaf.ringedInverseImage gZ.geometric).obj R' ⟶ W')
        (V : C') (y : pV'.fiber.obj V) (r : R'.obj.obj (op V)),
        ((p.presheafFiber (A := CommRingCat.{w})).map c.hom).hom
            (ε' ((pV'.toPresheafFiber V y R'.obj).hom r)) =
          (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app W'.obj
            ((p.sheafFiber (A := Type w)).map
              (gZ.geometric.adj.counit.app ((sheafCompose K' (forget CommRingCat.{w})).obj W'))
              (eG.hom.app (gZ.geometric.R.obj ((sheafCompose K' (forget CommRingCat.{w})).obj W'))
                (pV'.toPresheafFiber V y
                  (gZ.geometric.R.obj ((sheafCompose K' (forget CommRingCat.{w})).obj W')).obj
                  (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gZ.geometric).homEquiv
                    R' W' c).hom.app (op V) r)))))
    (β : (pVq.presheafFiber (A := CommRingCat.{w})).obj R.obj →+*
      (pV'.presheafFiber (A := CommRingCat.{w})).obj R'.obj)
    (hβ : ∀ (V : C) (y : pVq.fiber.obj V) (r : R.obj.obj (op V)),
      β ((pVq.toPresheafFiber V y R.obj).hom r) =
        (pV'.presheafFiberCompIso (forget CommRingCat.{w})).hom.app R'.obj
          ((pV'.sheafFiber (A := Type w)).map
            (q.geometric.adj.counit.app ((sheafCompose J' (forget CommRingCat.{w})).obj R'))
            (eQ.hom.app (q.geometric.R.obj ((sheafCompose J' (forget CommRingCat.{w})).obj R'))
              (pVq.toPresheafFiber V y
                (q.geometric.R.obj ((sheafCompose J' (forget CommRingCat.{w})).obj R')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction q.geometric).homEquiv
                  R R' q.structureMap).hom.app (op V) r)))))
    {M : Type v} (m₁ : M → (pV.presheafFiber (A := CommRingCat.{w})).obj R.obj)
    (m₂ : M → (pVq.presheafFiber (A := CommRingCat.{w})).obj R.obj)
    (hm : ∀ r : M, ∃ (V : C) (y₁ : pV.fiber.obj V) (y₂ : pVq.fiber.obj V) (s : R.obj.obj (op V)),
      m₁ r = (pV.toPresheafFiber V y₁ R.obj).hom s ∧
      m₂ r = (pVq.toPresheafFiber V y₂ R.obj).hom s ∧
      (p.sheafFiber (A := Type w)).map (δ.toGeometricIso.alpha.hom.app
            ((sheafCompose J (forget CommRingCat.{w})).obj R))
          (eU.hom.app (d.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R))
            (eD.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)
              (pV.toPresheafFiber V y₁ ((sheafCompose J (forget CommRingCat.{w})).obj R).obj s))) =
        eG.hom.app (q.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R))
          (eQ.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)
            (pVq.toPresheafFiber V y₂ ((sheafCompose J (forget CommRingCat.{w})).obj R).obj s)))
    (r : M) :
    α (ε (m₁ r)) = ε' (β (m₂ r)) := by
  obtain ⟨V, y₁, y₂, s, h₁, h₂, hr⟩ := hm r
  have k₁ : m₁ r = (pV.presheafFiberCompIso (forget CommRingCat.{w})).hom.app R.obj
      (pV.toPresheafFiber V y₁ ((sheafCompose J (forget CommRingCat.{w})).obj R).obj s) :=
    h₁.trans (ConcreteCategory.congr_hom
      (pV.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) V y₁ R.obj) s).symm
  have k₂ : m₂ r = (pVq.presheafFiberCompIso (forget CommRingCat.{w})).hom.app R.obj
      (pVq.toPresheafFiber V y₂ ((sheafCompose J (forget CommRingCat.{w})).obj R).obj s) :=
    h₂.trans (ConcreteCategory.congr_hom
      (pVq.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) V y₂ R.obj) s).symm
  rw [k₁, k₂]
  exact alpha_eps_eq_eps_beta d gZ q pr δ p pU pV pV' pVq eU eD eG eQ
    α (stalkRingMap_compIso pr.geometric p pU eU
      (Sheaf.RingedToposMorphism.squareBaseRingMap d gZ q pr δ).1 α hα)
    ε.toRingHom (inverseImageStalkEquiv_compIso d.geometric R pU pV eD ε hε)
    ε'.toRingHom (inverseImageStalkEquiv_compIso gZ.geometric R' p pV' eG ε' hε')
    β (stalkRingMap_compIso q.geometric pV' pVq eQ q.structureMap β hβ)
    _ _ hr

end HodgeAtoms.Stack

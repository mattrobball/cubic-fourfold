module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.ringed_topos_cotangent_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.geometric_morphism_to_topos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkInverseImageModules
import StacksFrontier.Cotangent.SheavesOfRings.PointStalkCotangentComplex

/-!
# The stalk of an inverse-image ring sheaf

For a geometric morphism `f` and a matched pair of points `(p, q)` with `q⁻¹ ≅ f⁻¹ ⋙ p⁻¹`, the
stalk at `q` of a sheaf of commutative rings `B` is isomorphic to the stalk at `p` of its inverse
image `f⁻¹B`. Followed by the stalk map of any ring map `c : f⁻¹B ⟶ W'`, the isomorphism sends the
germ of a section `r` to the germ at `p` of the transpose of `c` evaluated on `r` (the formula of
`exists_alpha_beta_stalkRingMaps`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The stalk at `q` of a ring sheaf `B` is the stalk at `p` of its inverse image along a geometric
morphism, compatibly with the germ formula for the stalk maps of ring maps out of `f⁻¹B`. -/
theorem exists_inverseImageStalkEquiv
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    (f : GeometricMorphism J K) (B : Sheaf J CommRingCat.{w})
    (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ f.L ⋙ p.sheafFiber (A := Type w)) :
    ∃ ε : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj ≃+*
        (p.presheafFiber (A := CommRingCat.{w})).obj ((Sheaf.ringedInverseImage f).obj B).obj,
      ∀ {W' : Sheaf K CommRingCat.{w}} (c : (Sheaf.ringedInverseImage f).obj B ⟶ W')
        (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
        ((p.presheafFiber (A := CommRingCat.{w})).map c.hom).hom
            (ε ((q.toPresheafFiber V y B.obj).hom r)) =
          (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app W'.obj
            ((p.sheafFiber (A := Type w)).map
              (f.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj W'))
              (e_stalk.hom.app (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W'))
                (q.toPresheafFiber V y
                  (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W')).obj
                  (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv
                    B W' c).hom.app (op V) r)))) := by
  classical
  have : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  obtain ⟨eT, heT⟩ := ringTransportIso_exists_of_geometricMorphism f B
  have heTinv : ∀ (U : Dᵒᵖ) (x : ((Sheaf.ringedInverseImage f).obj B).obj.obj U),
      (eT.inv.hom.app U).hom x = x := by
    intro U x
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eT.inv_hom_id) U) x
    exact (heT U ((eT.inv.hom.app U).hom x)).symm.trans h1
  let toTopos := geometricMorphismToMorphismOfTopoi f
  let eT' : (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf toTopos
        (Stacks.SheafOfModules.Tensor.ringSheaf B)).obj ≅
      ((Sheaf.ringedInverseImage f).obj B).obj ⋙ forget₂ CommRingCat.{w} RingCat.{w} :=
    (sheafToPresheaf _ RingCat.{w}).mapIso eT.symm
  let ε : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj ≃+*
      (p.presheafFiber (A := CommRingCat.{w})).obj ((Sheaf.ringedInverseImage f).obj B).obj :=
    (Stacks.commRingPresheafFiberIso q B.obj).ringCatIsoToRingEquiv.symm.trans
      ((Stacks.Sheaves.StalkInverseImage.stalkRingEquiv toTopos
        (Stacks.SheafOfModules.Tensor.ringSheaf B) p q e_stalk).trans
        (((p.presheafFiber (A := RingCat.{w})).mapIso eT').ringCatIsoToRingEquiv.trans
          (Stacks.commRingPresheafFiberIso p
            ((Sheaf.ringedInverseImage f).obj B).obj).ringCatIsoToRingEquiv))
  refine ⟨ε, fun {W'} c V y r => ?_⟩
  obtain ⟨U, z, t, ht⟩ := p.toPresheafFiber_jointly_surjective
    (P := (f.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj B)).obj)
    (e_stalk.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj B)
      (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r))
  -- the germ formula for `ε`
  have hε : ε ((q.toPresheafFiber V y B.obj).hom r) =
      (p.toPresheafFiber U z ((Sheaf.ringedInverseImage f).obj B).obj).hom t := by
    have hA : (Stacks.commRingPresheafFiberIso q B.obj).ringCatIsoToRingEquiv.symm
        ((q.toPresheafFiber V y B.obj).hom r) =
        (q.toPresheafFiber V y (Stacks.SheafOfModules.Tensor.ringSheaf B).obj).hom r :=
      Stacks.CategoryTheory.Sheaf.commRingSheafFiberIso_inv_toPresheafFiber J q B V y r
    have hB := Stacks.Sheaves.StalkTransport.ringStalkComparison_germ q
      (Stacks.SheafOfModules.Tensor.ringSheaf B) V y r
    have hC : Stacks.Sheaves.StalkInverseImage.stalkRingEquiv toTopos
        (Stacks.SheafOfModules.Tensor.ringSheaf B) p q e_stalk
        ((q.toPresheafFiber V y (Stacks.SheafOfModules.Tensor.ringSheaf B).obj).hom r) =
        Stacks.Sheaves.StalkTransport.ringStalkComparison p
          (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf toTopos
            (Stacks.SheafOfModules.Tensor.ringSheaf B))
          (e_stalk.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj B)
            (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r)) := by
      refine (congrArg (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv toTopos
        (Stacks.SheafOfModules.Tensor.ringSheaf B) p q e_stalk) hB.symm).trans ?_
      refine (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv_apply _ _ _ _ _ _).trans ?_
      exact congrArg (fun u => Stacks.Sheaves.StalkTransport.ringStalkComparison p
        (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf toTopos
          (Stacks.SheafOfModules.Tensor.ringSheaf B)) (e_stalk.hom.app _ u))
        (Equiv.ofBijective_symm_apply_apply _
          (Stacks.Sheaves.StalkTransport.bijective_ringStalkComparison q
            (Stacks.SheafOfModules.Tensor.ringSheaf B)) _)
    have hD : Stacks.Sheaves.StalkTransport.ringStalkComparison p
        (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf toTopos
          (Stacks.SheafOfModules.Tensor.ringSheaf B))
        (e_stalk.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj B)
          (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r)) =
        (p.toPresheafFiber U z (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf toTopos
          (Stacks.SheafOfModules.Tensor.ringSheaf B)).obj).hom t := by
      rw [← ht]
      exact Stacks.Sheaves.StalkTransport.ringStalkComparison_germ p
        (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf toTopos
          (Stacks.SheafOfModules.Tensor.ringSheaf B)) U z t
    have hE : ((p.presheafFiber (A := RingCat.{w})).map eT'.hom).hom
        ((p.toPresheafFiber U z (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf toTopos
          (Stacks.SheafOfModules.Tensor.ringSheaf B)).obj).hom t) =
        (p.toPresheafFiber U z
          (((Sheaf.ringedInverseImage f).obj B).obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})).hom t := by
      have h := ConcreteCategory.congr_hom (p.toPresheafFiber_naturality eT'.hom U z) t
      refine h.trans ?_
      exact congrArg (p.toPresheafFiber U z
        (((Sheaf.ringedInverseImage f).obj B).obj ⋙ forget₂ CommRingCat.{w} RingCat.{w})).hom
        (heTinv (op U) t)
    have hF := ConcreteCategory.congr_hom
      (p.toPresheafFiber_presheafFiberCompIso_hom_app (forget₂ CommRingCat.{w} RingCat.{w}) U z
        ((Sheaf.ringedInverseImage f).obj B).obj) t
    change (Stacks.commRingPresheafFiberIso p ((Sheaf.ringedInverseImage f).obj B).obj).hom.hom
        (((p.presheafFiber (A := RingCat.{w})).map eT'.hom).hom
          (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv toTopos
            (Stacks.SheafOfModules.Tensor.ringSheaf B) p q e_stalk
            ((Stacks.commRingPresheafFiberIso q B.obj).ringCatIsoToRingEquiv.symm
              ((q.toPresheafFiber V y B.obj).hom r)))) = _
    rw [hA, hC, hD, hE]
    exact hF
  -- the counit formula, on underlying sheaves of types
  have hRHS : (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app W'.obj
        ((p.sheafFiber (A := Type w)).map
          (f.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj W'))
          (e_stalk.hom.app (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W'))
            (q.toPresheafFiber V y
              (f.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W')).obj
              (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv
                B W' c).hom.app (op V) r)))) =
      (p.toPresheafFiber U z W'.obj).hom (c.hom.app (op U) t) := by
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
    have h3 := ConcreteCategory.congr_hom (e_stalk.hom.naturality (f.adj.homEquiv X Fsh m))
      (q.toPresheafFiber V y X.obj r)
    have h4 : f.L.map (f.adj.homEquiv X Fsh m) ≫ f.adj.counit.app Fsh = m :=
      (f.adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    have h5 : (p.sheafFiber (A := Type w)).map (f.adj.counit.app Fsh)
        (e_stalk.hom.app (f.R.obj Fsh) ((q.sheafFiber (A := Type w)).map
          (f.adj.homEquiv X Fsh m) (q.toPresheafFiber V y X.obj r))) =
        (p.sheafFiber (A := Type w)).map m (e_stalk.hom.app X (q.toPresheafFiber V y X.obj r)) := by
      have h3' : e_stalk.hom.app (f.R.obj Fsh) ((q.sheafFiber (A := Type w)).map
          (f.adj.homEquiv X Fsh m) (q.toPresheafFiber V y X.obj r)) =
          (p.sheafFiber (A := Type w)).map (f.L.map (f.adj.homEquiv X Fsh m))
            (e_stalk.hom.app X (q.toPresheafFiber V y X.obj r)) := h3
      rw [h3']
      have h8 : (p.sheafFiber (A := Type w)).map (f.adj.counit.app Fsh)
          ((p.sheafFiber (A := Type w)).map (f.L.map (f.adj.homEquiv X Fsh m))
            (e_stalk.hom.app X (q.toPresheafFiber V y X.obj r))) =
          (p.sheafFiber (A := Type w)).map (f.L.map (f.adj.homEquiv X Fsh m) ≫ f.adj.counit.app Fsh)
            (e_stalk.hom.app X (q.toPresheafFiber V y X.obj r)) := by
        rw [Functor.map_comp]
        rfl
      exact h8.trans (congrArg (fun k => (p.sheafFiber (A := Type w)).map k
        (e_stalk.hom.app X (q.toPresheafFiber V y X.obj r))) h4)
    have h6 : (p.sheafFiber (A := Type w)).map m (e_stalk.hom.app X (q.toPresheafFiber V y X.obj r)) =
        p.toPresheafFiber U z Fsh.obj (m.hom.app (op U) t) := by
      rw [← ht]
      exact p.toPresheafFiber_naturality_apply m.hom U z t
    have h7 := ConcreteCategory.congr_hom
      (p.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) U z W'.obj)
      (c.hom.app (op U) t)
    rw [h1, h2, h5, h6]
    exact h7
  rw [hε, hRHS]
  exact ConcreteCategory.congr_hom (p.toPresheafFiber_naturality c.hom U z) t

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_paste_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] _root_.Child1

universe w

variable {C C₁ D E F : Type w}
  [SmallCategory C] [SmallCategory C₁] [SmallCategory D] [SmallCategory E] [SmallCategory F]
  {J0 : GrothendieckTopology C} {J1 : GrothendieckTopology C₁} {J2 : GrothendieckTopology D} {J3 : GrothendieckTopology E} {J4 : GrothendieckTopology F}
  {R : Sheaf J0 CommRingCat.{w}}
  {R₁ : Sheaf J1 CommRingCat.{w}}
  {A : Sheaf J2 CommRingCat.{w}}
  {M : Sheaf J3 CommRingCat.{w}}
  {B : Sheaf J4 CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf M))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option backward.isDefEq.respectTransparency false in
private theorem markedCubeCollapse
    (a : RingedToposMorphism R R₁) (b : RingedToposMorphism R₁ M)
    (d : RingedToposMorphism R A) (p : RingedToposMorphism A M)
    (j : RingedToposMorphism.Iso (a.comp b) (d.comp p)) :
    ringedToposPastedPullbackComp d p (a.comp b) j =
      ringedToposDerivedPullbackSquareIso a p d b j ≪≫
        ringedToposPastedPullbackComp a b (a.comp b) (RingedToposMorphism.Iso.refl _) := by
  have hd := ringedToposTotalLeftPullback_coherence.{w}.2.1 d
  have hp := ringedToposTotalLeftPullback_coherence.{w}.2.1 p
  letI := hd.choose
  letI := hp.choose
  letI := hd.choose_spec
  letI := hp.choose_spec
  have ha := ringedToposTotalLeftPullback_coherence.{w}.2.1 a
  have hb := ringedToposTotalLeftPullback_coherence.{w}.2.1 b
  have hab := ringedToposTotalLeftPullback_coherence.{w}.2.1 (a.comp b)
  have hdp := ringedToposTotalLeftPullback_coherence.{w}.2.1 (d.comp p)
  letI := ha.choose
  letI := hb.choose
  letI := hab.choose
  letI := hdp.choose
  letI := ha.choose_spec
  letI := hb.choose_spec
  letI := hab.choose_spec
  letI := hdp.choose_spec
  have ht := totalPullbackTwoMorphismComparison_trans.{w}
    (RingedToposMorphism.Iso.refl (a.comp b)) j
  have hr : (RingedToposMorphism.Iso.refl (a.comp b)).trans j = j := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    rw [RingedToposMorphism.Iso.trans_alpha]
    exact Iso.refl_trans _
  rw [hr] at ht
  suffices hs : (ringedToposPastedPullbackComp d p (a.comp b) j).symm =
      (ringedToposDerivedPullbackSquareIso a p d b j ≪≫
        ringedToposPastedPullbackComp a b (a.comp b) (RingedToposMorphism.Iso.refl _)).symm by
    exact congrArg Iso.symm hs
  apply Iso.ext
  simp only [Iso.symm_hom, Iso.trans_inv, ringedToposPastedPullbackComp_inv,
    ringedToposDerivedPullbackSquareIso, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
  simpa only [Iso.trans_hom, Category.assoc] using
    congrArg (fun i => i.hom ≫ (totalPullbackCompositionComparison.{w} d p).hom) ht

set_option backward.isDefEq.respectTransparency false in
private theorem markedCubeRefl (a : RingedToposMorphism R R₁) (b : RingedToposMorphism R₁ M) :
    ringedToposDerivedPullbackSquareIso a b a b (RingedToposMorphism.Iso.refl _) =
      Iso.refl _ := by
  have h := markedCubeCollapse a b a b (RingedToposMorphism.Iso.refl _)
  apply Iso.ext
  exact (cancel_mono (ringedToposPastedPullbackComp a b (a.comp b)
    (RingedToposMorphism.Iso.refl _)).hom).mp (by
      rw [Iso.refl_hom, Category.id_comp]
      exact congrArg Iso.hom h.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem markedCubeReverse
    (a : RingedToposMorphism R R₁) (b : RingedToposMorphism R₁ M)
    (d : RingedToposMorphism R A) (p : RingedToposMorphism A M)
    (j : RingedToposMorphism.Iso (a.comp b) (d.comp p)) :
    ringedToposDerivedPullbackSquareIso d b a p (ringedToposIsoSymm j) =
      (ringedToposDerivedPullbackSquareIso a p d b j).symm := by
  have ht := ringedToposDerivedPullbackSquareIso_trans a b d p a b j (ringedToposIsoSymm j)
  have hr : j.trans (ringedToposIsoSymm j) = RingedToposMorphism.Iso.refl _ := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    rw [RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha, Iso.self_symm_id]
    rfl
  rw [hr, markedCubeRefl] at ht
  simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl, Iso.refl_trans] using
    (congrArg (fun i => i ≪≫ (ringedToposDerivedPullbackSquareIso a p d b j).symm) ht.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem markedCubeEdge
    {G : Type w} [SmallCategory G] {K : GrothendieckTopology G}
    {N : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf N))]
    (a : RingedToposMorphism R R₁) (b : RingedToposMorphism R₁ M)
    (g : RingedToposMorphism M B)
    (d : RingedToposMorphism R A) (p : RingedToposMorphism A M)
    (m : RingedToposMorphism A N) (n : RingedToposMorphism N B)
    (e : RingedToposMorphism.Iso (a.comp b) (d.comp p))
    (j : RingedToposMorphism.Iso (m.comp n) (p.comp g)) :
    ∃ z : RingedToposMorphism.Iso (a.comp (b.comp g)) (d.comp (m.comp n)),
      (∀ X, z.toGeometricIso.alpha.hom.app X ≫
          j.toGeometricIso.alpha.hom.app (d.geometric.L.obj X) =
        g.geometric.L.map (e.toGeometricIso.alpha.hom.app X)) ∧
      ∀ X, (ringedToposDerivedPullbackSquareIso a (m.comp n) d (b.comp g) z).inv.app X =
        (ringedToposPastedPullbackComp b g (b.comp g) (RingedToposMorphism.Iso.refl _)).inv.app
          ((ringedToposTotalLeftPullback _ _ a).obj X) ≫
        (ringedToposTotalLeftPullback _ _ g).map
          ((ringedToposDerivedPullbackSquareIso a p d b e).inv.app X) ≫
        (ringedToposDerivedPullbackSquareIso m g p n j).hom.app
          ((ringedToposTotalLeftPullback _ _ d).obj X) ≫
        (ringedToposPastedPullbackComp m n (m.comp n) (RingedToposMorphism.Iso.refl _)).hom.app
          ((ringedToposTotalLeftPullback _ _ d).obj X) := by
  obtain ⟨x,hx,dx⟩ := derivedPullbackPasteFactorization a d p b g (b.comp g) e
    (RingedToposMorphism.Iso.refl _)
  obtain ⟨y,hy,dy⟩ := derivedPullbackPasteFactorization d d p p g (m.comp n)
    (RingedToposMorphism.Iso.refl _) j
  refine ⟨x.trans (ringedToposIsoSymm y), ?_, ?_⟩
  · intro X
    have hx' : x.toGeometricIso.alpha.hom.app X =
        g.geometric.L.map (e.toGeometricIso.alpha.hom.app X) := by
      rw [hx]
      change 𝟙 _ ≫ 𝟙 _ ≫ _ = _
      erw [Category.id_comp, Category.id_comp]
      rfl
    have hy' : y.toGeometricIso.alpha.hom.app X =
        j.toGeometricIso.alpha.hom.app (d.geometric.L.obj X) := by
      rw [hy]
      change _ ≫ 𝟙 _ ≫ g.geometric.L.map (𝟙 _) = _
      erw [g.geometric.L.map_id, Category.comp_id]
      rfl
    erw [← hy', RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
      Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
      y.toGeometricIso.alpha.inv_hom_id_app, Category.comp_id, hx']
  · intro X
    rw [ringedToposDerivedPullbackSquareIso_trans a (b.comp g) (d.comp p) g d (m.comp n),
      markedCubeReverse, dx, dy, markedCubeRefl, markedCubeCollapse m n p g j]
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_inv, Functor.isoWhiskerLeft_hom,
      Functor.associator_inv_app, Functor.associator_hom_app, Iso.refl_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.id_app,
      (ringedToposTotalLeftPullback _ _ g).map_id, Category.assoc, Category.id_comp]
    let H := ringedToposPastedPullbackComp d p (d.comp p) (RingedToposMorphism.Iso.refl _)
    erw [← Category.assoc ((ringedToposTotalLeftPullback _ _ g).map (H.hom.app X))
      ((ringedToposTotalLeftPullback _ _ g).map _) _, ← Functor.map_comp,
      Iso.hom_inv_id_app, (ringedToposTotalLeftPullback _ _ g).map_id, Category.id_comp, Category.id_comp]

private theorem markedCubeCancel {K : Type*} [Category* K]
    {A B C D E F A' C' E' : K}
    (a : A ≅ A') (b : C ≅ C') (c : E ≅ E')
    (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ D) (t : D ⟶ E)
    (p : F ≅ E) (q : A ≅ F)
    (x : A' ⟶ C') (y : C' ⟶ E') (z : E' ≅ A')
    (hx : x = a.inv ≫ u ≫ v ≫ b.hom)
    (hy : y = b.inv ≫ w ≫ t ≫ c.hom)
    (hz : z.hom = c.inv ≫ p.inv ≫ q.inv ≫ a.hom)
    (ht : x ≫ y = z.inv) :
    u ≫ v ≫ w ≫ t = q.hom ≫ p.hom := by
  rw [← cancel_epi a.inv, ← cancel_mono c.hom]
  have hi : z.inv = a.inv ≫ q.hom ≫ p.hom ≫ c.hom := by
    rw [← cancel_epi z.hom, z.hom_inv_id, hz]
    simp
  rw [hx, hy, hi] at ht
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using ht

section
universe u
set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.Stack.markedSliceDerivedCube"]
theorem markedSliceDerivedCube
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {C' D' : Type (u+1)} [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {U : C} {V : D} {U' : C'} {V' : D'}
    {R : Sheaf J CommRingCat.{u+1}} {T : Sheaf K CommRingCat.{u+1}}
    {R' : Sheaf J' CommRingCat.{u+1}} {T' : Sheaf K' CommRingCat.{u+1}}
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T.over V)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R'.over U')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T'.over V')))]
    (v : RingedToposMorphism R T) (v' : RingedToposMorphism R' T')
    (f : RingedToposMorphism R R') (φ : RingedToposMorphism T T')
    (s : RingedToposMorphism.Iso (f.comp v') (v.comp φ))
    (r : RingedToposMorphism R (R.over U)) (r' : RingedToposMorphism R' (R'.over U'))
    (l : RingedToposMorphism T (T.over V)) (l' : RingedToposMorphism T' (T'.over V'))
    (w : RingedToposMorphism (R.over U) (T.over V))
    (w' : RingedToposMorphism (R'.over U') (T'.over V'))
    (h : RingedToposMorphism (R.over U) (R'.over U'))
    (g : RingedToposMorphism (T.over V) (T'.over V'))
    (c : RingedToposMorphism.Iso (r.comp w) (v.comp l))
    (c' : RingedToposMorphism.Iso (r'.comp w') (v'.comp l'))
    (i : RingedToposMorphism.Iso (f.comp r') (r.comp h))
    (j : RingedToposMorphism.Iso (φ.comp l') (l.comp g))
    (e : RingedToposMorphism.Iso (w.comp g) (h.comp w'))
    (he : ∀ X, e.toGeometricIso.alpha.hom.app (r.geometric.L.obj X) ≫
      w'.geometric.L.map (i.toGeometricIso.alpha.inv.app X) ≫
      c'.toGeometricIso.alpha.hom.app (f.geometric.L.obj X) =
      g.geometric.L.map (c.toGeometricIso.alpha.hom.app X) ≫
      j.toGeometricIso.alpha.inv.app (v.geometric.L.obj X) ≫
      l'.geometric.L.map (s.toGeometricIso.alpha.inv.app X))
    (X : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf R))) :
    (ringedToposTotalLeftPullback _ _ g).map
      ((ringedToposDerivedPullbackSquareIso r l v w c).inv.app X) ≫
    (ringedToposDerivedPullbackSquareIso φ g l l' j).hom.app
      ((ringedToposTotalLeftPullback _ _ v).obj X) ≫
    (ringedToposTotalLeftPullback _ _ l').map
      ((ringedToposDerivedPullbackSquareIso f φ v v' s).hom.app X) =
    (ringedToposDerivedPullbackSquareIso w w' h g e).inv.app
      ((ringedToposTotalLeftPullback _ _ r).obj X) ≫
    (ringedToposTotalLeftPullback _ _ w').map
      ((ringedToposDerivedPullbackSquareIso f h r r' i).hom.app X) ≫
    (ringedToposDerivedPullbackSquareIso r' l' v' w' c').inv.app
      ((ringedToposTotalLeftPullback _ _ f).obj X) := by
  obtain ⟨x,hx,dx⟩ := markedCubeEdge r w g v l φ l' c j
  obtain ⟨y,hy,dy⟩ := markedCubeEdge v φ l' f v' r' w' (ringedToposIsoSymm s) c'
  obtain ⟨z,hz,dz⟩ := markedCubeEdge f r' w' r h w g i e
  have hc : x.trans y = ringedToposIsoSymm z := by
    apply RingedToposMorphism.Iso.eq_of_alpha_eq
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    rw [ringedToposIsoSymm_alpha, Iso.symm_hom, RingedToposMorphism.Iso.trans_alpha,
      Iso.trans_hom, NatTrans.comp_app]
    have h := he Y
    erw [← hx, Category.assoc, j.toGeometricIso.alpha.hom_inv_id_app_assoc] at h
    have h' := hy Y
    rw [ringedToposIsoSymm_alpha, Iso.symm_hom] at h'
    erw [← h', ← Category.assoc] at h
    erw [← cancel_mono (c'.toGeometricIso.alpha.hom.app (f.geometric.L.obj Y)), ← h,
      ← cancel_epi (z.toGeometricIso.alpha.hom.app Y), z.toGeometricIso.alpha.hom_inv_id_app_assoc,
      ← Category.assoc, ← Category.assoc, hz, ← Functor.map_comp,
      i.toGeometricIso.alpha.hom_inv_id_app, w'.geometric.L.map_id, Category.id_comp]
  have ht := ringedToposDerivedPullbackSquareIso_trans r (w.comp g) v (φ.comp l') f (r'.comp w') x y
  rw [hc, markedCubeReverse] at ht
  have dy' := dy X
  rw [markedCubeReverse, Iso.symm_inv] at dy'
  rw [← cancel_mono ((ringedToposDerivedPullbackSquareIso r' l' v' w' c').hom.app
      ((ringedToposTotalLeftPullback _ _ f).obj X))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  erw [Category.comp_id]
  exact markedCubeCancel
    ((ringedToposPastedPullbackComp w g _ (RingedToposMorphism.Iso.refl _)).app
      ((ringedToposTotalLeftPullback _ _ r).obj X))
    ((ringedToposPastedPullbackComp φ l' _ (RingedToposMorphism.Iso.refl _)).app
      ((ringedToposTotalLeftPullback _ _ v).obj X))
    ((ringedToposPastedPullbackComp r' w' _ (RingedToposMorphism.Iso.refl _)).app
      ((ringedToposTotalLeftPullback _ _ f).obj X))
    _ _ _ _
    ((ringedToposTotalLeftPullback _ _ w').mapIso
      ((ringedToposDerivedPullbackSquareIso f h r r' i).app X))
    ((ringedToposDerivedPullbackSquareIso w w' h g e).symm.app
      ((ringedToposTotalLeftPullback _ _ r).obj X))
    _ _ ((ringedToposDerivedPullbackSquareIso f (w.comp g) r (r'.comp w') z).symm.app X)
    (dx X) dy' (dz X) (congrArg (fun k => k.inv.app X) ht.symm)
end
end HodgeAtoms.Stack
